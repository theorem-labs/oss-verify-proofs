(* ZIB_P, arm group Stored + Type + Done (g-residue): the STORED copy loop's walks on the plain image (            the
   head +0x3ac (PULL), in()'s return +0x3bc, the left check +0x3c4 (ROOM), out()'s return +0x3e4, the copy size
   +0x3e8, memcpy's call +0x37c and return +0x380, the end +0x4f4 / +0xb48), the P twins of J6B/IbA_Stored's second
   half (       ).  In the loop s0 = length, then copy (memcpy's return reloads length from state + 92); s8 = copy
   until `li s8,24`; s2 / s5 = out / out_desc; no UBSan pointer checks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbA_Stored1p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Stored1bp () := KReplay.lz_vm "##~~I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!wCD1!wC>Z!vv/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI83and00C56Stdlib6ZArith6BinInt1Z2lt!uT@1!s`<3pow!u2_6MemRel4cellC:!snZ4D17b2DP5DPImg5psegs!u$=addK!{F;3nat!x:4!sE2!zi?N00!x[A;bv_unsigned!sPA5bv_eqK!{_;1C!s@76eq_ind!|=:x00I!|=[6CatSim6msteps!}-hmkst!xba3D6P6Segs6p7s6p_rom!xf=min!#5-;4bool00!{0_9!}<%Tac6reg_in!y\<4lis!y|?!sF%1K!t{A2C4!u`1:!s,%_dec;Z_lt_le_dec!uj26Specif7sum!uj&!~s=e!yz88!yz%_r!s`<5min_l!sE<8min_sp!ti4!ze&or00I!uR'9micromega:ZM!s1';!sw%!wg$!#8j3!vf30K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eK!~Q5!u|-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op205K!uOA!|5=!#@:&!t7J3!w#<8B!uM&C!zT@CZ!sT$Checker_sound!}zB1!sxA=!sx0C!z+<4fi!t9/5Lists7ListDef6Forall02I!#==^!#53$8sidecond!#6%`!st+c_denot!#6uh3mkEC!w6;3app!#8+iNoVals!ssi2F!#9ji3F0'K!xOo1K!#IX?5Instr;branch_!sX$2K!#FBh4e!~}%!sto!uDU5!vlp5!#6]E5!#62D!#7LF3!sJF7!#5iH1!#=775False00!#>[73!~,b!#L:-ed!#Jxe<cell_read_at!#?y;6modulo!#Dk=u!#@^<6of_n!t'>9mod_small!#7i5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#Cu8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#A&;3na!#A%8!|^27!#L4d3rdn!#?iC1!#X}:?!s<26BvBase=bytes_le_to_Z!#=pB1!#<ze9scs!#<{n=!tj%_o!{3$!#Q|73and!#3i9!#Y-$!#;ai7pins_ok!#GH<prod00I!#9gn0K!t<A1!#5{jvv!vDi8vb_go!#@gk8f!sup7rg!su$!#FBe6region00K!srm!#L]E3!}[f7flat_ok!#Fd<snd!t6f6sok!t5@fs!#3,i8!xF&!y=j;symex!#N9$C;!sxZ4D17b4J6BP=IbA_Stored1bp3FXG5icM_C!t{i4RVal!zCf9sym_state01!|-gsentry!#5f`!ti5!#P?f3run!y?j!uZ$!ti%!{M<6length!}ogregs_ok!}Rh_reg!#6Ujchang!#H6`!st-sr_pins!u\f5sr_i!#4yginv!w?i4s_pc!snf9mem!#BHd!vF+_log!#m;9x!#m;98eq_tra!woh6sr_ge!#8\i:!#jW$_sub!#h&@r!#8'xsto_P!t%x6sto_MR!t&}OR".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.

Definition sto_P : Z := (addr! (AddrP.f_inflateBack + 0x3ac)).    (* the left check *)
Definition sto_IR : Z := (addr! (AddrP.f_inflateBack + 0x3a4)).   (* in()'s return *)
Definition sto_MR : Z := (addr! (AddrP.f_inflateBack + 0x36c)).   (* memcpy's return *)
Definition sto_OR : Z := (addr! (AddrP.f_inflateBack + 0x3cc)).   (* out()'s return *)
Definition icP_C : cfg := CFG [] [] [] [sto_P] [].
Definition icM_C : cfg := CFG [] [] [] [AddrP.f_memcpy] [].
Definition icO_C : cfg := CFG [] [] [ELit AddrP.f_ib_out] [AddrP.f_ib_out] [].
Definition icL_C : cfg := CFG [] [] [] [pcb_leave] [].
Definition icF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

Lemma sto_c_go : forall (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_C) M s6p_rom) (mkst R' (zw sto_P) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R have H20 Hh. unfold sto_C, sto_P. symex_pc_lit.
  symex DPImg.psegs icP_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x394))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CGO" G end.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma sto_c_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x354 .. + 0x3e4): in()'s
     descriptor is loaded from 120(sp) at the call (`ld a0,120(sp)`; 1.3.1 kept it in s9), so sto_c_call takes
     the frame cell; s9 holds copy through the memcpy (sto_p_copy), and s8 stays state + 168 (no `s8 = 24`
     after the copy: the parts `x24 = 24` of sto_m_back / sto_m_end are gone) *)
  getr R 2 = zw FR -> getr R 21 = zw 0 -> cell DPImg.psegs M (FR + 120) 8 CP -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_C) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw sto_IR
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 C120 H22 HFR HFRa HCP.
  unfold sto_C, sto_IR. symex_pc_lit.
  symex DPImg.psegs isI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x394))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CCALL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

Lemma sto_ir_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_IR) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_IR. symex_pc_lit.
  symex DPImg.psegs icF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3a4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRF" G end.
  exists R'. split; [exact Hms| fr_done Hfr].
Qed.

Lemma sto_ir_go : forall (M : word -> option byte) (R : bvmap 5 word) (n : Z),
  getr R 10 = zw n -> 0 < n < 2 ^ 31 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_IR) M s6p_rom) (mkst R' (zw sto_P) M s6p_rom)
    /\ getr R' 21 = zw n /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R n H10 Hn. unfold sto_IR, sto_P. symex_pc_lit.
  symex DPImg.psegs icP_C 5%nat [false] (@nil (option expr)) [(10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [n] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3a4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRG" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** from the left check (left <> 0): copy = min(length, have, left) (+0x3e8 .. +0x3fc), up to
    memcpy(put, next, copy) (s0 = s8 = copy) *)
Lemma sto_p_copy : forall (M : word -> option byte) (R : bvmap 5 word) (FR len have left PP nx : Z),
  getr R 2 = zw FR -> getr R 8 = zw len -> getr R 21 = zw have -> getr R 20 = zw left -> getr R 26 = zw PP ->
  0 < FR < 2 ^ 63 -> 0 < len < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 ->
  0 < PP < 2 ^ 63 -> 0 < nx < 2 ^ 63 -> cell DPImg.psegs M (FR + 128) 8 nx ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_P) M s6p_rom) (mkst R' (zw AddrP.f_memcpy) M s6p_rom)
    /\ getr R' 10 = zw PP /\ getr R' 11 = zw nx /\ getr R' 12 = zw (Z.min (Z.min len have) left)
    /\ getr R' 1 = zw sto_MR /\ getr R' 8 = zw (Z.min (Z.min len have) left)
    /\ getr R' 25 = zw (Z.min (Z.min len have) left)
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Stored1bp ()) [] "#&`np%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;S19Q10Q11Q!sJ%S1:O1pB1000g002]Q!t4$3IS1;!t'$!s{&<O1S1=Q18O2S1>g003nS1?Q!s%1g004LS1@Q!t:$4fS1Af6g005mS1BQ1=g006PS1C!t#/Dg006nS1Eg007JS1FQ1=Q1DO2dO3O2g007mS1Gf5O1O3Q!t%$Q1Af7Q!sw$Q1C!u=$S1HQ1EQ!sc&H!sc$S1IO2Q!sa58!sa-!uY%!uR$J!t]%K!sn-K!tS&!sk69!sk-2Q!sc'L!sc-L!sc=:!sc1;!s+'!v0&M!x%'N!su-N!su3g0097S1Og009RS1Pg009nS1Qf:O2S1RQ1Pf:g00:LS1SQ1D!ue'!s%/!t>$!t9%TO1S1UO1O2S1VO2O2S1WQ1OQ!so&Q!sj,T!sK%X!sK%YQ!s%&WQ1Wg00:ig00<1S1ZfBg00=>S1[f@!u`'!zJ$\O1S1]!xI$=[S1^Q!s%7g00>:S1_!tl%`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1ff;O5g00>YS1gQ10f0O1Q10f1O1!u9$@Q10f2O1f1f0!wM&?g00?7S1hf3f2O2Q!s/$1O2O3S1i!{s%!sN%Q1hf2f1!sI%2f0O2!sh&0f3O1!sA$3!sV%S1jQ1i!sB&4O1!t$$3!|g+?af2!tO%f0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2S1kQ!uW5jpB1120!s+$1!s+$2S1lf0Q1!|2%7!wC'!z$+!z1/;!#3M,!s;+4!y-'!y4'm!s71!s;%nQ1EO3S1oQ1GQ1nO1S1pg00@ES1q!vX$nO2!vc+!tV$o!ve$!s1$pO2O3dO4i231HpB2123S1r!|1'!u,%n!{e'7!sr$dO3Q1pO3S1sg00@_S1t!sS$o!#3t$A;S1uQ1>!s%$Og00AUS1vQ1Zg00B^S1wp,2fxfEf1fFg00CeS1xO5Q!s>'0!u<$C!v,1;!vW:!s%+MO1S1y!v<5!vH1zO1S1{fFQ1xO5O3!zS'!~j$0!~j-JO1S1|!vu&}O2S1~Q1Gf@!#3D$!s[:;Q1<!t5$20!s`%21O2S22Q1Gf?!s`@yO1S23!s[&4O2S25Q1Gg00E6S26Q26fCfBO2fAO2O1S27!sq>3O1!sn&8O2!vh1;!vn4!yd729O1S2:O3S2;!t49H!t/&<O2S2=Q!t]@;!uS$O1S2>!s\&?O2S2@!s\&0Q1=O1S2AQ1@g00ESS2Bg00F3S2Cf0g00G@S2DQ2AQ28Q!s/&<!s/&1}!s8'1!s/'4!s/'?g00G`S2EQ2AO1S2FO3!s$%S2G!s,%HO2g00H@S2IO3S2J!u5,2f!w}$KQ1AfG!#49$!#3B$i241q!~6$4O2!s$/i252R'!~y$5O2i261b!s3$6Q1kQ!~`2z!u}&LQ1{Q!}U&z!}U22L!}U,{!}U&!}P&2M!}P1z!}P-z!}P&{O3S2NQ!}K%2L!sT$!}F,Q!}A$!||+FQ1ofGQ!}81f1!s9&!xH0!{i$A!{/1!{D%!{~2!z|$Q!zw%DfCO2fB!zw%O!sL%!yo/2=Q!s='!s7&@!s7%2AQ!w\+!wS%H!wS/!wN7!wH'!wC%g00H`S2PfBfA!x[$IGS2QQ1!s7-gS2RfA!tl$2Q!sB%!|w$Q2RfBfCO2!vW>GQ1ofH!vW2Q2L!s:&!vX5B!vX7A!vX=EfDO2S2SfC!v[%T!v[9T!v[3T!v[8I!v[Kf0Q1P!w}%Q2PQ!tN%S2U!v>%!s6&Q2RfCQ2SO2O2S2V!sB'6fFfEO2S2W!u2%XQ2RfDQ2WO2S2Y!vk>JQ1ofK!vk6K!vk:E!vk7D!vk=HfGO2S2ZfF!vk%[!vk9[!vk3[!vk8L!vkKS2\!vn$Q26fGfFO2S2]!v@%^g00JCS2_Q1?fH!~Z$!v<<LQ1ofM!v<6M!v<:G!v<7F!v<9f1fH!v2%`!v29`!v23`!v28N!v2Ki271z!s3$7S2aQ1tQ1?Q2Z!uy$Pf0fG!sQ&7S2bf0fHg00JaS2cfHfGg00K@!x;'dg00Kb!tj$P!s:%!t_$?Q2ZfH!#Hp$OQ2RfGfH!sA/GO3!zu%eQ26fIfHO2S2f!#MS+2Eg00L<S2gO1g00LhS2hQ!s3&MH!#F0$MfS2iQ1?f2O2f1g00NDQ1?O1O4S2jg00NbS2k!s8$g00O@S2lg00OdS2m!s;'POS2ng00PnS2oQ2og00QNS2pg00QnS2qQ!sQ&Q2nQ!sG$Q!sB$RRS2r!tR%S=S2s!u&$3O2S2tg00S`S2uQ!s<&!#O?%2S2vO4g00TGS2wO7g00TgS2xQ2oO1Q!t79Q!t2$Q!sz$UIS2yQ2vO4Q2wO7S2zO8g00V0!s_,pO2S2{g00VRf0f2Q1qQ2Bg00WDS2|O2S2}Q1@!s9&df0f2O2Q2|O3dg00XP!t{$Qf1O3O4S2~i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#Hr$;i2<4__x!yW%<S30!xE'Pf0f1!#4f$1f2O2S31!zh-;!s+$<S32f0fJfKf6O3i2=7__arith!t8$=i2>3z28!s3$>i2?3H!s3&?O3S33O6!zE%FO2Q!~4%I!~4AMQ1ofN!~46N!~4:H!~47G!~46f1!s;'!~&2!sA/!~-+!s;+!~25O!#<`O7S34g00XoS35g00YPS36g00Z^S37Q1ZfLg00[jS38fKg00]4S39!y|$DQ1?fJ!s-&I!s-&H!s-&G!s-&F!s-&EQ2E!|y%3!s$,g00]QS3:!s0$^^S3;g00_gS3<O4S3=O3S3>g00a1S3?Q2|g00b?g00c1S3@Q!#RV9!s%^fO1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\g00d?S3]Q1QO1O4S3^Q2DQ36Q!v%'eMS3_Q3@Q!sa%`!s1$!sg$aO4S3b!sU/Q3_Q3`Q3\O4S3c!s@%g00f?!s[$!tN$dQ1]Q1fQ!vx+!tV%eO1S3!v7$gO4S3hQ2EQ36O1O3S3iO3S3jO3S3kp-!}i$2EQ2gO1Q!#6x%Q!#6k$1O2S3lQ!#6X%Q2l!#5{9gMS3m!#5-8!#5E=g00h1S3n!#4>$O2S3oQ2uQ2t!#5P&3pg00hT!sh7f3O6S3qO7S3rQ!#6Z%g00i8!tTT!#6s$i\S3sQ3o!tI&O6O8Q2{Q2~!#5l$!#5`$!#5W$!#5O&@4__p!#5]$@!vd&1OQ1PQ1Qf0O2S3t!v^%u!#;P$f1Q1Q!|>$jC!~>+!#5f0@!#D9$HQ1XO2fHf=O3!#5`$g00j`!sm%g00k9S3vQ3=Q3\O2S3wQ!s4&!z0&2O3O1eQ!~a&!s@$^O4eS3xQ35!yo$>Q3bQ3jf4Q1P!sc'`O2S3y!s4'aO2S3zO2!sm1b!sm${!sm-cQ3i!#BN$3yQ3w!sW3cO4e!sT-!zB+g00lC!sM%1[fJQ1]O2Q1ffEfEf9!#7s%E!vo$!vX$Ff0O3!#5H$!zj7!z`/!xWAQ3s!yu,!xNA!tL,0!tL%112;f0fFO1!wZ+mSfE!#aU$g00n3S3|Q1Hg00nPS3}!#4D%~O2S40O2S41O2g00o0fEQ41g00oS!#Ae$Q1QfEO2S42Q1P!sC$O2S4!#B+%!s;'!#bc$!t/$Q1HO2S44O2S45O2S46O2g010>Q42Q43!s+$6g010g!s1$2Q1qp-0Q42O2O3g011M!#=:'!uU$i2A1x!uk$A!s9%!y|$12!tH$1f0O2O1i2B1y!sJ$B!sP%fEfE!#ST$fEO2Q41Q45g012PS47!t,'!s%/S!t9$!t4'!s19S!sS'q!tP%36S48!t^+3YS49Q1S!ta&4O2i2C1m!sc$C!s+$2Q1D!s%$!#U;$DO2Q40Q44Q!ta83|!taE!sJ$!ta+Q!t\'Q49Q3|!tW,!tR1H!s%$!tR%!wp$:Q3~!y/$14=g014bS4;!tV-}Q3}!tN:4;!so&3}f0O1!t8&AQ1fQ1HQ4:O<OBOBO<O6Q!{~B!#7`7Q!#7[93!#60CQ2ug015AS4<!tm$!#7j$DO2S4=Q11Q1UO1O3!#7n&4>O7!#7K&Q!#8wUQ3oQ2y!#8g,4?!toFQ!tj%4=Q17O3S4@!#8&&7!#8&B!uC$OQ3tQ1Pf0Q1VO2S4A!#LM&!#Gb$2S4B!|/$!#m6,6O!s>$C!#C/$!#8'+f0fFf;O2!#3?$O4O3O6O8Q1uQ2hQ1:O1S4DQ4D!#DS&9Q4DO1g015dQ1ZfMQ1GQ1[Q3vQ38fLQ!#CK-K!#CSL!#CK4Q3:O3Q3;Q3<O4S4EQ3dO2Q1]O2O1Q1fO4g016jQ4D!#lj,?g017Lf0O1Q3vQ4EQ3gO2O3O2i2D2bs!v^$D!#8U2hO4eg018I!#8W$O2O6S4FO6O6O6g018jS4G!sT+!#A3%^Q3kO3O4S4HeQ4Hg01:7S4!sh%!t%$MQ4EO3S4J!sX'h!s/'!#A]%Q!#B$+^!#A3,4KO3S4LO3O3S4Mf0O4Q!tL%MQ4EQ4MO4S4NeQ4Ng01;KS4!#J1'AfM!#e>&DQ1EO3O2S4PQ1GfLO!#h:2MQ2<O2S4QQ1GfK!tF%R!sH2!sr&K!sr+SQ1GfJ!sS%T!sS9L!sS+UQ1GfI!sS%V!sS9N!sS+W!#L<'S4Xg01;fS4YO2S4ZO2S4[O2S4\O2fFQ4OQ4RQ4\fE!s1$TQ4[fD!s1$VQ4ZfC!s1$XQ4YfBQ1EO4!s$'!tO,!v0$!zj&M!zj0L!zrM!zjD]!zj$!w=1!w3$!zT$]Q3`!sD4S!sD-a!sD4U!sD-\!sD4W!sD-@Q3eO1S4^!sL&4Y!#N\+S4_eQ4_eg01<BQ4]fMQ2Dg01=PS4`!|K%>0S4aO2S4bg01?>S4cQ1?Q4aQ1DQ3dO4Q2DQ4bQ!s=,HQ3`!s=6KQ3a!s=6LQ3\!s=6NQ4^O4Q2EQ4b!vw/S4dO3S4eeS4fQ4eQ4O!#5:+MO2S4gQ1PfM!#5Y%h!#5Y$!sH+LO2S4iQ1PfLQ1XO2S4jO2S4k!sK0KO2S4lQ1PfK!sK&mO2S4n!sK0JO2S4oQ1PfJ!sK&pO2S4q!sK0IO2S4rQ1PfI!t_&sO2S4t!sK0HO2S4u!#Gm%!sK$vO2S4w!wn$S4xO2S4yO2S4zO2S4{O2!{9$gQ4h!#Lx9!#<4E!#KH'Q4?!#9RB!s+$@S4|!t=&3uQ4B!#J$4S4}!#J'$N!u<$fNfC!#J'&!tv]!#>+9qQ4>O7S4~!u=,>!u=J50!#Lh'f1Q4AO2S51!#;]%V!#;K0!uN&5!#if$Q1QfN!uN1O4!wQ$kQ4{!s/$iQ4jQ4|Q!v$'M!#M,$MfB!v$~!#?=O1!$+A$!#@v'53!#@v,53!vbK4!vb/!#?X$XO2O!#HN$!s2$!vf75!vf+M!v41!vf&nQ4z!s/$lQ4m!vf+4jfLfA!sQ'Q54Q!so-LO2!sD/!so&qQ4y!s/$oQ4p!so,mfKf@!so:KO2!sD/!so&tQ4x!s/$rQ4s!xH/J!{J%Jf?!sv,0Q!y@-J!sD1!sv&wQ4Y!s/$uQ4v!tg,sfIf>!so:IO2!sD/O4!#:d/!#:f%!#3Q%g01?^S56Q38fN!#:h/M!#:pL!#:hB57Q3XO2S58!x^$Q58!v&$!#6g0Q56Q57Q3YO2S59!sO&9!y<+!sO5ZO2S5:!sO&:!sO>[O2S5;!sO&;!sO>eO2S5<!sO&<!tr>fO2S5=!sO&=!sO'!#;k-O2S5>eQ5>eg01@hQ57Q2DQ4`Q4;Q1?O2S5?Q4c!s4%Q3XQ1V!#:o$!s=0YQ1X!s=6Z!s=9[!s=9e!t&9f!s=&EQ5?O1S5@!x,/S5AO2S5BeS5CQ5BQ1EQ4YeQ4Yeg01B7Q38fO!yC0N!yKM!yCBQ5@O2S5DeS5EQ5DQ4Og01CFQ1ZfQQ38fP!tF0O!tNM!zcDFQ4cg01DTS5GQ2Bg01E`Q!#bW%!$2V15!$-X,5HO3S5IQ2IO4S5JO4S5K!}j&!yJ%1[fO!#K7$2!s8$[fOQ5HO2Q4CO2!#<~f!#PdDg01FlS5L!#8-%!#R$%]O2!#7}'!#7mH!#=e+!uQ+1!uQ&!#`v:P!#5M$PfE!#:oc!#=R,!ui@!u^25HO2O3Q2yQ!#R|+!udO51!w}&1!w}-!ud9Q1QfP!ud1!#6m$!vM'Q3vQ5FQ3dO2S5M!y+0Q5M!t-,O2eg01GOS5NQ5FQ5IO2eQ2Bp-0g01HZQ!z`$Q5JO3g01I7!|+%5Fg01JA!sC-S5OO4Q!sj&OO2n!$?=&20101eQ5KeQ1EO4g01J^!sk'Q!#4W$!sl$O2S5PQ5!|M$5PO1O3S5QO4S5ReS5SQ5Rg01KmS5Tp,2fxQ1Zg01M?S5UQ3!}9$2BQ2|!s/7EQ2B!su%V!#3w$W!}`$9Q4aO1g01NZQ3!y4$E!s;'!sT%XQ4dQ5AQ5QfQ!~:&P!~jM!~b5S5YQ3:!~c%Q1nQ1pfRQ1xg01OeS5ZQ3]Q1zO1S5[!v5$aQ3@Q1_O1!s4']Q29O1S5\!s7'd!sN-aO1S5]!s7-bO1S5^!s7-cO1S5_!s7-dO1S5`!s7-eO1S5a!s7'!s@-3AO1S5b!s7&4!s|+g!sR7EO1S5c!s7-FO1S5!tz-3GO1S5e!s7-HO1S5f!s7-IO1S5g!s7-JO1S5h!s7-KO1S5i!s7'!v1+a!sI-NO1S5j!s7-OO1S5k!s7-PO1S5l!u;3!uV,@Q3S!wF,@Q3T!s40U!s40V!s40W!yg%!yd$!xr0m!s5/!s$KS5nQ2Eg01Q4S5oO1Q1^Q3fO1S5pQ!#<\2X!#990!s%~!s%g\!$B_4!s$AS5q!sKE!s$AS5rO1S5s!#A=8CQ5qO1S5t!#AE7!s=8[!s=9eQ!t28f!s=81_!w~&5r!tr%u!sJ6^!~o%!sB8`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=83A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=%!#Io0!s$cS5v!t7$GQ5IQ2EQ5G!#=M$wQ2E!#?;%5GO2O1S5x!sF'Q2!#M/$!s%%a!#M5%yQ4;O2S5zQ4aO2S5{Q4cQ!s4$!s/$yQ4;!uC$a!uC$dQ1]O4Q1fO4Q3gO!#LF${!tJ%|O9S5}Q4MQ1qQ4`g01R@S5~Q2h!#jL$2S60!sz$!s9+Q!sU$O4S61O2Q1@Q60g01SOS62Q1ZQ!#@l%|Q5WQ5Xg01TVQ1n!#@#$g01UhQ1?Q5YO2Q5QO5S63Q!#k_&8Q61O3dQ2}Q1qQ18Q1pO2S64f4f3!$[E%L!$7B-g01VHS65Q38fR!#Lg/!#A3M!#LgB66g01WSS67Q5}O1S68!$^E$OQ2AQ1@Q2BQ!$RU$1X]S69g01YkQ4dg01[9O2S6:Q68!#FE$IO3S6;!#gv%!$7R$T!$^t%6<!$Qd&E1rpB112E!uV%\BS6=Q1ZfSQ66Q5}O4!$:/1RQ1pfSQ1xO5S6>!$Z-03vQ!u4$]LS6?!u4&@O2O1g01^TS6AQ66fSg01_aS6B!sG&CO3!$:i%!#TW$i2F1RpB012FO!$Mq0!w?%S!w?0R!wGM!w?DDQ!w20!vY2U!vY'E!#K4,E!tf$!vO$TQ6D!vO7SQ1pfT!vO&F!vO5DQ!vB%Q6AQ6DfTQ!v04!v'%!$>c=TQ1ofU!$>c5!s:%O3S6GQ1!$>f0O!}D$6H!s>,!$>i$N!s>%I!s>-5Q1GfRO!$>l;!sA+!s;&@!s;,!$>l4V!$>l4S6JO!$>o7f0!xh0U!xh0T!s-&S!xxE!xhDK!xh@W!xh'L!xh9VQ6K!xh7UQ1pfV!xh&M!xh5K!xh/KfV!xh5!ur,V!ur0U!uzM!urDNQ68f1!ur51A!$k&$Q1AfX!ux'O!ux9WQ6N!ux7VQ1pfW!ux&P!s=+1!ux'N!ux/NfW!ux3!{Z>XQ1ofY!{Z6Y!{Z+Q!{Z3S!{B%R!{Z3!zj$S6S!{Z3V!{Z=V!{Z7V!{Z:Z!{Z7T!{Z<!x`%X!x`0!#T>$?fV!xpE!x`DUQ68f3!x`86!x`'[!x`'V!x`9ZQ38fY!tq0X!tyM!tqDW!yd7YQ1pfZ!yd&X!s=+4!yd'W!yd/WfZ!yd5!uf47!uf'\!uf'Y!uf9[Q38fZ!uf0Y!unM!ufDZ!uf7ZQ1pf[!uf&[!s=+5!uf'Z!uf/Zf[!uf1!|J>\Q1of]!|J6]!|J+\!|J3W!|2%]!|J3!{Z$S6^!|J3Z!|J=Z!|J7Z!|J:^f1O2S6_!|M3`!|M<!xQ29!xQ$6_O3S6a!xK9^Q38f]!xK0\!s-&[!s-&Z!xc=!xKDb!xK7]Q1pf^!xK&c!s=+8!xK'b!xK/bf^!xK3!u2'_Q38f^!u20]!u:M!u2Dd!u27^Q1pf_!u2&e!s=+9!u2'd!u2/df_!u2/!zU>`Q1ofa!zU6a!zU+f!zU3[!z=%g!zU3!ye$S6h!zU3^!zU=^!zU7^!zU:b!#7y6i!#7y<!wr$aQ38f`!wr0_!s-&^!x&E!wrDj!wr7aQ1pfb!wr&k!s=+<!$5H+a!t_0`!tgM!t_Dl!xv/lfb!xv1!tu0bQ1pfc!tu&m!s=+=Q1{!s=&O3S6n!$EG+!sd$!sP1!uG'b!uG0a!uOM!uGDoQ5[!uG+ofcQ2EQ5o!yN%!uL7cQ1pfd!{81>Q1{!s:&!yV'ef0O1S6pQ6nQ1rQ1sQ2_!{I$p!s+$!sy0ef0ff!sx1@Q1{!s:&O!$Q%$6f1Q1of0O6S6q!sg2dQ1ofe!sh1?Q1{!s:&O3S6rQ2MQ2N!tT'{!tT5gQ1ofh!wu&s!s=+Bf0!s<&!tW-2L!tW%t!sj2fQ1ofg!tW1AQ2L!s:&O3S6ug01`jS6v!#39:hQ1ofi!sj10Q2L!s:&O3S6w!#392c!~y%x!#392b!s>%y!#392f!#39<f!#396f!#399j!#396z!#396fBQ4!u`'!v|/Q2L!v}+S6{!uO-AfBQ1}O!u>/|!sE221!sE%a!sE%}!sE34O2S6!v?$e!sH$70!sH38O2Q2:O3S71!sA3<O2S72!sc-3!sH3?O2S74!sH-5!vA01AfD!#Bj&i!vG676O2S77O2S78O2S79O2S7:O2S7;O2f0Q4OQ6|Q7;g01aDS7<!v4,!$E-$|!%<J,|!%>n$7=Q2AeS7>O2S7?!#3E+g!#3E/f!s-&e!s-&d!s-&c!s-&b!#3m+!#3EB7@g01abS7AQ5nQ7>!xa$1!wy&f>Q7>O1S7B!#\z&!x8%2S7CO6!vD&!tu$!xO&7D!}V'!{9$!s0$@Q18f0Q1GfdO1!}9'!sv,c!sv%EQ1AfC!yF$!}P$7Fi2G1ApB212G!vh$}Q7:Q!vc420!vc,20!vc&G!vc%HO2S7I!vc&7@Q!uZ&H!uZ,a!uZ%HO1S7J!tb,a!tb%K!uZ,I!zd,7L!uZ,b!uZ4c!uZ-7C!uK%21!uK'M!uF,70Q79!uF63!uF-3!uF&N!uF%OO2S7P!uF4O!uF,e!uF%OO1S7Q!uF,e!uF%R!uF,P!{[+!uC,f!uC4g!uC,S7S!sv,f!sv%T!uU&4O2S7Uf0O6!uU-1Q78!uU5!%7O+!{_'!s7%!u_&V!u_%WO2S7X!u_4W!u_&2:f>Q7WO1S7Y!tc&2!},$Z!uW,X!~t&[!uV&2:!uR/2:!wk,Z!u<&8!wk'\!u<-3Q77!u<0I!tp%]O2S7^!tp4]!wQ4]O1S7_Q!wB/^!wB:7SQ!vq+<O2S7`!vq25Q76!yH6>!yH->!vg&a!tu%bO2S7c!tu4b!tu4bO1S7d!tu0c!tuF?O2S7e!tu-2AQ2Jf<f1g01blf!%:>'8Q2GO3Q2HQ2}f0O5O2i2H2Hq!wK$H!s+$!$>|,!s$%i2I3Hms!t$$I!s+$3!s2/i2J4__rc!s4$J!si$Ii2K4Hinv!s4$K!$b7$n211100001012!$-Z%!sF$3i2L3Hfr!s3$L!sSEM2H!#g&$M!sRC!#;x%!sL&0!sL-12A000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!v,%Ri2S4Hsc0!s4$Si2T3Hs!v$%T!%+J$GO2S7fQ2cfIfGQ30Q32f0fHfJ!%JL$212=O3O6i2U2D!$_6$UQ2ZQ33O6!u4$Uf0O1Q2RfEQ2!{S$g!$me%HQ!%-y12RfGf0!$|8'7hf0fH!so$Q2RfFfH!%#='GQ34!$o+,!$wu'!$wO-I!$wO-7iQ3iO3S7jO3S7kQ!$q017jQ!$pS-!sT$f0Q2RQ3wQ3y!$^|17iO4eQ!$^m&Q!$^h67!$^h$7leQ7lQ!$^c$!$^V47iQ!$^5%7m!$^527mO4S7neQ7nQ!$U`$!$@l$!$?O$5SQ5RQ!$4x+Q!$4sAIQ!$4s+7o!tA%pQ!$4O0!$3c8Q5ZQ!$3V9!$3N4!$3F'!$3>'!$36'!$3-'!$2~+!se'!$2v>!sJ+!$2n&!$2f'!$2^'!$2V'!$2N'!$2F'!$2>=!$26'!$2-'!$1~+\Q!$0sY7q!#MJ&Q5pQ5vQ5wQ!#yr,5|O9S7rQ7mQ1qQ!#xW3!s@$O4S7s!#xW&Q!#xR1!wz%!#x2/7s!#x2%!#x#<Q65Q66Q67Q7rO1S7t!#vq7Q69Q6:Q7tO!#v]'7uQ!#vI&!#\C2SQ66Q7r!#T?'!#v'7Q6?!tA&v!#Pf'6fSQ6B!s=&wO!#rj6O2S7x!u74DQ!u/07uQ!#tZ?!tj/!#tF7!tb-DfTQ!tZ:!tU1G!s+$H!s+$!#sJ3PO!#M`;!sA+!s;&@!s;,!#r|F6K!ur5!#qd>!ur/!#qP7!ur-KfV!ur5!tF'NQ7t!#pL,7uQ!#p2?!tF/!#ov7!tF-NfW!tF3!w21Q!s+$R!s+$!#nz3T!w2=T!w27!s;%!#nT@6UQ7t!#mP,7uQ!#m6<6W!ud0!#kv7!ud-WfZ!ud5!t4+!#k\;6Z!t40!#jD7!t4-Zf[!t41!vp1\!s+$]!s+$!#iH3X!vp=X!vp7!s;%!#hw@7uQ!#hc<6b!uR0!#gK7!uR-bf^!uR3!#gK+6d!sr0!#f37!sr-df_!sr/!vD1f!s+$g!s+$!#e73\!vD=\!vD7!s;%!#diE6j!u80!#cQ46l!u8/lfb!u80!#_D-6qQ!#]z'6tQ6uQ!#\P-!#[x$!#[f$!#[T4d!uV=d!uV7!s;%!#[->!#Zg$!#ZN$!#Z5-6!#]D,7!tV$!#Yn-!#Yd$!sD&z!s>-4!s>-{Q!#Y-$|O2S7}O2S7~O2S80O2S81!#Y-,81!#LZ%!#XV'!#L/$7q!#WM2Q7BQ7CO6Q7DQ7F!#MG+6}Q80!sk'I!sk4!#U^0Q7JQ7KO6Q7LQ!#TV/yQ7~!sk'P!sk4!#T',cO1Q7QQ7E!#Sm1!un$!#MZ+d!#Sm3eO!#Sm+82!#Sm+dO1O2S83Q!#Sc6}!tb'X!tb4!#S-+Q7YQ7ZO6Q7[Q!#R6/zQ7|!sg'^!sg4]!uK2_!uK0^!uK:82Q83Q!#Ql3{!#Ql+!#QA17q!#QA/!t9$d!t90c!t9A!#Q0,f:!#PM2!s>$!#PF5!s+$!#P>%!s+$K!#O5GL!sLH!#P%cS8!u/%N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$TQ7fg01d=S85fIfGQ!%4w$!%Dq3j!$^4B2z!$^4+z!$]OG<S86!t='R!%Pp%!%Pg787f0fJfH!#Q,0!s0$!#Q#5i2V1si2W1ln200112V01021112W!s'$!s^$Vi2X2D!%Cw$X!#Q]&CfDO2Q2UQ!%_z$2XQ2YQ2\f0Q2^!#Q5'!#Qp-2bf0fGQ85fHfGQ2dQ2eQ!%X[$86Q!u+$KfJf6!u+'!s+$>!s+$?O3S88!%RT$G!%RT,H!#R=9!#R4-aO4S89Q!%Jw2a!#RN$8:!#RN$8;O3S8<!#RN/89Q8;f4Q2RQ3z!#R<489O4eS8=!sW-:!%DB+z!%DB48:!#RmC8<O3O4S8>eQ8>!#Rm;8:!s/'9Q4KO3S8?O3O3S8@!#R{28@O4S8AeQ8A!#R{\IQ!$`]%8B!#Rh~!#RhF!#QK'!#Rh=!sJ+!#Rh~!#Rh2a!#RhZ8C!#RhD8DQ8@!#Rh7!s@$O4S8E!#Rh:!wz%!#Rh/8E!#RhM8DO1S8F!#Rh>8FO!#Rh'8G!#Rh@8D!#RhD!tA%H!#Rh2!s=%IO!#Rh8!#Re5!u+08G!#Re@!tg/!#Re7!t_-DfTQ!tW:!#ReMQ!#Dq<Q!#Dq6!s;%!#ReI!ur4!#Re>!ur/!#Re7!ur-KfV!ur5!tF'NQ8F!#Re,8G!#Re@!tF/!#Re7!tF-NfW!tF3!#ReMU!w2=U!w27!s;%!#ReC8F!#Re,8G!#Re@!ud/!#Re7!ud-WfZ!ud5!t4+!#Re>!t4/!#Re7!t4-Zf[!t41!#ReMY!vp=Y!vp7!s;%!#Re@8G!#Re@!uR/!#Re7!uR-bf^!uR3!#Re/!sr/!#Re7!sr-df_!sr/!#ReM]!vD=]!vD7!s;%!#ReH!u8/!#Re7!u8-lfb!u80!#Reje!uV=e!uV7!s;%!#Re\dO1O3S8JQ!#Re7!sD&K!s>-4!s>-L!#Re$8MO2S8NO2S8OO2S8PO2S8Q!#Re-Q!#Re88C!#ReNP!#Re88C!#ReJ8JQ8O!#Re88C!#Re/d!#Re$83!#Re1!#Vs$!#O,'e!#Re3fO!#Re,RQ7R!#RV68N!#RV88C!#RVF8KQ8M!#RV88C!#RV/!u<$_!u<0^!u<:!tz&!#RV1!xO$!#RV88C!#RV/!t9$d!t90c!t9A!#RV~!#RV~!#RV=!tl$!#RSH2ZQ!&%J$!#zu,I!#Pn:88!#zo/!#ze'!#Os07h!#Os$8!#zS&G!#zSB!#O'/I!#O'/S!#O'%TO3S8U!#O'3TQ!#Nd/S!#zS/!%lY28S!#NdDU!#Nd$VeQ8V!#Nd<SQ!#NV&W!#NV3WO4S8XeQ8X!#NV^!#z@%8Y!#NVH7rQ8W!#vP:!ta%Z!#Jf;Y!#Jf4Z!#Jf87xQ!#YIO2Z!#Uj&!#U^&I!#Wd<!yt1!#WZ>!sL$X!sLCQ1{!~9+3Q1p!s3/!$Pq;CQ1Gg01d\O1fDQ1!&J01{!s:&!#;E-1Af0Q7=!$Ar$>!#;a0!sB%G!sB%=!sB7N!sB$!&8m%Af@O2f?O2O1S8[!sS5V!sS$g01f7!sr61IO2Q!s]7a!s>'!#OI0!$2l$7V!s/&1I!s8'=!s/'G!s/'N!s/'aQ!&FC+!s$$!#P'$!#>H&KQ1AfEf!&'uIei2Y3Cn!%q]$Yi2Z3H!s3&Zi2[3HPP!s3$[i2\2Hl!s2$\i2]2Hh!s2$]i2^2HL!s2$^i2_3HF!$2q$_i2`3H27!s3$`i2a3H19!s3$ai2b3H2!#6E$bi2c2H8!s2$ci2d2H!th%di2e2!tW&ei2f2!tV&fi2g4left!s4$gi2h4have!s4$hi2i3le!&TG$ii2j2!tZ&j!s+$Fi2k1M!s1$ko").
Qed.

(** left = 0 (ROOM): left = wsize, put = window, whave = wsize, up to out(out_desc, window, wsize) *)
Lemma sto_p_out : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP W ws have : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 20 = zw 0 -> getr R 18 = zw CP -> getr R 9 = zw AddrP.f_ib_out ->
  0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> (S + 88 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (S + 72) 4 ws -> cell DPImg.psegs M (S + 88) 8 W ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_P) M s6p_rom)
                (mkst R' (zw AddrP.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw sto_OR
    /\ getr R' 20 = zw ws /\ getr R' 26 = zw W
    /\ (forall q, reg_in q [1; 10; 11; 12; 20; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP W ws have H2 H26 H19 H21 H18 HFR HS HSa HCP HW Hws HSF Cws CW WS.
  unfold sto_P, sto_OR. symex_pc_lit.
  symex DPImg.psegs icO_C 20%nat [false] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (20, ELit 0); (18, EVar 38%nat); (9, ELit AddrP.f_ib_out)]
    [(32%nat, 2^63); (33%nat, 2^63); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 2^63)]
    NoRegions [FR; S; 0; 0; ws; W; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3ac))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-POUT" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** out() said stop: s0 = 0, ret = Z_BUF_ERROR (+0xf90, +0xf14), to inf_leave *)
Lemma sto_or_stop : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 1 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_OR) M s6p_rom) (mkst R' (zw pcb_leave) M s6p_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-5)
    /\ (forall q, reg_in q [8; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_OR, pcb_leave. symex_pc_lit.
  symex DPImg.psegs icL_C 10%nat [true] (@nil (option expr)) [(10, ELit 1)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3cc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STOP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** out() went on (a0 = 0): copy = min(length, have, wsize), up to memcpy(window, next, copy) *)
Lemma sto_or_copy : forall (M : word -> option byte) (R : bvmap 5 word) (FR len have ws W nx : Z),
  getr R 2 = zw FR -> getr R 8 = zw len -> getr R 10 = zw 0 -> getr R 21 = zw have -> getr R 20 = zw ws ->
  getr R 26 = zw W ->
  0 < FR < 2 ^ 63 -> 0 < len < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 < ws < 2 ^ 31 ->
  0 < W < 2 ^ 63 -> 0 < nx < 2 ^ 63 -> cell DPImg.psegs M (FR + 128) 8 nx ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_OR) M s6p_rom) (mkst R' (zw AddrP.f_memcpy) M s6p_rom)
    /\ getr R' 10 = zw W /\ getr R' 11 = zw nx /\ getr R' 12 = zw (Z.min (Z.min len have) ws)
    /\ getr R' 1 = zw sto_MR /\ getr R' 8 = zw (Z.min (Z.min len have) ws)
    /\ getr R' 25 = zw (Z.min (Z.min len have) ws)
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Stored1bp ()) [] "#&_np%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;S19Q10Q11Q!sJ%S1:O1pB1000g002]Q!t4$3IS1;!t'$!s{&<O1S1=Q18O2S1>g003nS1?Q!s%1g004LS1@Q!t:$4fS1Af6g005mS1BQ1=g006PS1C!t#/Dg006nS1Eg007JS1FQ1=Q1DO2dO3O2g007mS1Gf5O1O3Q!t%$Q1Af7Q!sw$Q1C!u=$S1HQ1EQ!sc&H!sc$S1IO2Q!sa58!sa-2Q!uO%JO1S1K!si-K!si&L!si$g009nS1M!so19!so-;Q1J!uF%N!sl-N!u<&Q1Gf6!sc1:!tT1!sc&O!sc-O!sc=;!sc1;!s+'!vq&P!xj'Q!su-Q!su3g0097S1Rg009RS1SQ1Mf;O2S1TQ1Sf;g00:LS1UQ1D!uX'!s%/!t9$!t4%VO1S1WO1O2S1XO2O2S1YQ1RQ!so&Q!sj,V!sK%Z!sK%[Q!s%&YQ1Yg00:ig00<1S1\fCg00=>S1]fA!u['!{-$^O1S1_!y,$=[S1`Q!s%7g00>:S1a!tl%bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hf<O5g00>YS1iQ10f0O1Q10f1O1!u9$@Q10f2O1f1f0!wH&?g00?7S1jf3f2O2Q!s/$1O2O3S1k!|W%!sN%Q1jf2f1!sI%2f0O2!sh&0f3O1!sA$3!sV%S1lQ1k!sB&4O1!t$$3!}K+?af2!tO%f0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2S1mQ!uW5lpB1120!s+$1!s+$2S1nf0Q1!|n%7!wC'!y{+!s2+;!s84!s+%4!y-'!y4'o!s71!s;%pQ1EO3S1qQ1GQ1pO1S1rg00@ES1s!vX$pO2!vc+!tV$q!ve$!s1$rO2O3dO4i231HpB2123S1t!|+'!u,%p!{`'7!sr$dO3Q1rO3S1ug00@_S1v!sS$q!#4X$A;S1wQ1>!s%$Rg00AUS1xQ1\g00B^S1yp,2fxfFf1fGg00CeS1zO5Q!s>'0!u<$C!v?4!vW2!vN/2Q1PO1S1{!v<5!vH1|O1S1}fGQ1zO5O3!zS'!~e$0!~e'K!vm&~O2S20Q1GfA!#37$!sS7!~&%<!t,$21!s`%22O2S23Q1Gf@!s`@{O1S24!s[&5O2S26!#5v$E6S27Q27fDfCO2fBO2O1S28!sq>3O!tK'9O2!v`1;!vf4!y\72:O1S2;O3S2<!t49H!t/&=O2S2>Q!t]@;!uS$O1S2?!s\&@O2S2A!s\&0Q1=O1S2BQ1@g00ESS2Cg00F3S2Df0g00G@S2EQ2BQ29Q!s/&=!s/&1~!s8'2!s/'5!s/'@g00G`S2FQ2BO1S2GO3!s$%S2H!s,%IO2g00H@S2JO3S2K!u5,2f1O2S2LQ1AfH!#41$!#3:$i241q!~-$4O2!s$/i252R'!~q$5O2i261b!s3$6Q1mQ!~X2|!u}&MQ1}Q!}M&|!}M22M!}M,}!}M&!}H&2N!}H1|!}H-|!}H&}O3S2OQ!}C%2M!sT$!}>,Q!}9$!|t+GQ1qfHQ!}01f1!s9&!xH/!{i%B!{/1!{D%!{~2!z|$Q!zw%EfDO2fC!zw%P!sL%!yo/2>Q!s='!s7&A!s7%2BQ!w\+!wS%I!wS/!wN7!wH'!wC%g00H`S2QfCfB!x[$IGS2RQ1S!s7,gS2SfB!tl$2Q!sB%!|w$Q2SfCfDO2!vW>HQ1qfI!vW2Q2M!s:&!vX5C!vX7B!vX=FfEO2S2TfD!v[%U!v[9U!v[3U!v[8J!v[Kf0Q1S!w}%Q2QQ!tN%S2V!v>%!s6&Q2SfDQ2TO2O2S2W!sB'7fGfFO2S2X!u2%YQ2SfEQ2XO2S2Z!vk>KQ1qfL!vk6L!vk:F!vk7E!vk=IfHO2S2[fG!vk%\!vk9\!vk3\!vk8M!vkKS2]!vn$Q27fHfGO2S2^!v@%_g00JCS2`Q1?fI!~Z$!v<<MQ1qfN!v<6N!v<:H!v<7G!v<9f1fI!v2%a!v29a!v23a!v28O!v2Ki271z!s3$7S2bQ1vQ1?Q2[!uy$Sf0fH!sQ&7S2cf0fIg00JaS2dfIfHg00K@!x;'eg00Kb!tj$S!s:%!t_$?Q2[fI!#Hc$RQ2SfHfI!sA/HO3!zu%fQ27fJfIO2S2g!#N/+2Fg00L<S2hO1g00LhS2iQ!s3&MH!#F$$MfS2jQ1?f2O2f1g00NDQ1?O1O4S2kg00NbS2l!s8$g00O@S2mg00OdS2n!s;'POS2og00PnS2pQ2pg00QNS2qg00QnS2rQ!sQ&Q2oQ!sG$Q!sB$RRS2s!tR%S=S2t!u&$3O2S2ug00S`S2vQ!s<&!#Os%2S2wO4g00TGS2xO7g00TgS2yQ2pO1Q!t79Q!t2$Q!sz$UIS2zQ2wO4Q2xO7S2{O8g00V0!s_,qO2S2|g00VRf0f2Q1sQ2Cg00WDS2}O2S2~Q1@!s9&df0f2O2Q2}O3dg00XP!t{$Mf1O3O4S30i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#Hj$;i2<4__x!yW%<S31!xE'Sf0f1!#4f$1f2O2S32!zh-;!s+$<S33f0fKfLf6O3i2=7__arith!t8$=i2>3z28!s3$>i2?3H!s3&?O3S34O6!zE%GO2Q!~4%J!~4ANQ1qfO!~46O!~4:I!~47H!~46f1!s;'!~&2!sA/!~-+!s;+!~25P!#<`O7S35g00XoS36g00YPS37g00Z^S38Q1\fMg00[jS39fLg00]4S3:!y|$EQ1?fK!s-&J!s-&I!s-&H!s-&G!s-&FQ2F!|y%3!s$,g00]QS3;!s0$^^S3<g00_gS3=O4S3>O3S3?g00a1S3@Q2Jg00b?g00d?S3AQ1MO1Q!s-&O4S3BQ2EQ37Q3@Q2}g00eMS3Cg00c1S3DQ!#R|9!s%XhO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^Q!uI%!s4%_O1S3`O4S3a!uz/Q3CQ!sP,!sK$bO1S3cO4S3d!sP%g00f?Q3DQ!t'%eQ1_Q1hQ!vO+!sX%fO1S3gO1S3hO4S3iQ2FQ37O1O3S3jO3S3kO3S3l!#G>&M!#7]&g00k9S3mQ3>!wp+2S3nQ3nO3eQ!yu&!sD$BO4eS3oQ36!u6$?Q3aQ3kf4Q1SQ!sg&^O2S3p!s4'`O2S3qO2!sm1a!sm$r!sm-dQ3j!#=b$!sb,cO2S3s!sb3dO4e!s_-!u\+g00lC!sM%1]fKQ1_O2Q1hfFfFf9!#3:%F!uo$@!{X$f0O3!|g%!#:5$Q2hO1Q!#:'%Q!#9v$!u~$tQ!#9c%!#7uEi\Q2u!#7r%Q2|Q30!#6g$!#6[$!#6R$!#6J$!tX,0!tX%112;f0fGO1!#5g$g00mSfF!#\x$g00n3S3uQ1Hg00nPS3v!{G&wO2S3xO2S3yO2g00o0fFQ3yg00oS!#=8$Q1MfFO2S3zQ1S!sC$O2S3{!#=W$!s;'!#^-$!t/$Q1HO2S3|O2S3}O2S3~O2g010>Q3zQ3{!s+$~g010g!s1$zQ1sp-0Q3zO2O3g011M!#8e'!uU$i2@1x!uk$@!s9%!z1$122Q1Sf1f0O2O1i2A1y!sJ$A!sP%fFfF!zg%fFO2Q3yQ3}g012PS40!t,'!s%/U!t9$!t4'!s19U!sS'!#=y$136S41!t^+3YS42Q1U!ta&4O2i2B1m!sc$B!s+$2Q1D!s%$!|N%DO2Q3xQ3|Q!ta83u!taE!sJ$!ta+Q!t\'Q42Q3u!tW,!tR1H!s%$!tR%HO2S43Q3w!y/$14=g014bS44!tV-vQ3v!tN:44!so&3vf0O1!t8&@Q1hQ1HQ43O<OBOBO<O6Q!|26!|$/m!#B09gMS45!|D9!|[>g00h1S4!tD$1MO2S47Q2v!|i,S48!}CCQ2vg015AS49!vp$!sr%DO2S4:Q11Q1WO1O3!sv+;O7Q!#C<&!u#VQ47Q2z!to/<!toFQ!tj&:Q17O3S4=!sd&O7O8!#3DER!|]$Mf0O2S4>Q1Sf0Q1XO2S4?!#Hl&!#D%$2S4@!|{$!#iM,6O!s>$A!#?N$!#C2+f0fGf;O2!#43$O4O3O6O8Q1wQ2iQ1:O1S4BQ4B!#@r&9Q4BO1g015dQ1\fNQ1GQ1]Q3mQ39fMQ!#?j-L!#?rL!#?j4Q3;O3Q3<Q3=O4S4CQ3eO2Q1_O2O1Q1hO4g016jQ4B!#i%,?g017Lf0O1Q3mQ4CQ3hO2O3O2i2C2bs!vh$C!#9U2iO4eg018I!#9W$O2O6S4DO6O6O6g018jS4E!sT+!#=]%BQ3lO3O4S4FeQ4Fg01:7S4G!sB$!t%$NQ4CO3S4H!sX'i!s/'!#=w%Q!#>R+B!#=M,4IO3S4JO3O3S4Kf0O4Q!tL%NQ4CQ4KO4S4LeQ4Lg01;KS4M!#E6%1AfN!#a]&DQ1EO3O2S4NQ1GfMO!#dY2NQ2=O2S4OQ1GfL!tF%P!sH21~O2S4Q!xL$!sh$S4R!sI3!t=%N!t=+SQ1GfK!sS%T!sS9O!sS+UQ1GfJ!sS%V!sS9Q!sS+W!#H~'S4Xg01;fS4YO2S4ZO2S4[O2S4\O2S4]O2fGQ4MQ4PQ4]fF!s1$RQ4\fE!s1$TQ4[fD!s1$VQ4ZfC!s1$XQ4YfBQ1EO4!s$,!ta,!ve$!{G&N!{G0M!{OM!{GD^!{G$!wr1!wh$!{1$^Q3^!sD4Q!sD-!#CL&!sI2S!sI-`!sD4U!sD-c!sD4W!sD-DQ3fO1S4_!sL&4Y!#K}-S4`eQ4`eg01<BQ4^fNQ2Eg01=PS4a!}M%>0S4bO2S4cg01?>S4dQ1?Q4bQ1DQ3eO4Q2EQ4cQ!s=,HQ3^!s=6K!#Jy+!sB4NQ3`!s=6OQ3c!s=6QQ4_O4Q2FQ4c!w`1S4eO3S4feS4gQ4fQ4M!#6Z+NO2S4hQ1SfN!#6y%i!#6y$!sH+MO2S4jQ1SfMQ1!z^$kO2S4l!sK0LO2S4mQ1SfL!sK&nO2S4o!sK0KO2S4pQ1SfK!sK&qO2S4r!sK0JO2S4sQ1SfJ!t_&tO2S4u!sK0IO2S4vQ1SfI!sK&wO2S4x!x6$S4yO2S4zO2S4{O2S4|O2!{~$hQ4ip-0Q!#>HV!#<B:48g00hT!sB7f3O6S4}O7S4~!#=1+<!#;`Bi2D4__p!#WX$DS50!u%&1RQ4>f1O2S51Q4@!#WE3DS5!#es%O!v2$fOfCO3!#;L$!ult}Q4;O7S53!uO,;!uOC!uG'4!uG+f1Q4?O2S55!#=s%XO2!uN76!#Mo$1MfO!uN1O4!xG$lQ4|!s/$jQ4kQ50Q!v$'N!y~$fNfB!v$~!#A]O1!$&n$!#C>'57!#C>,57!vbK8!vb/!#An$ZO2O!#KX$!s2$!vf79!vf+N!v41!vf&oQ4{!s/$mQ4n!vf+4kfMfA!sQ'Q58Q!so-MO2!sD/!so&rQ4z!s/$pQ4q!so,nfLf@!so:LO2!sD/!so&uQ4y!s/$sQ4t!xH/K!{J%Kf?!sv,4Q!y@-K!sD1!sv&xQ4Y!s/$vQ4w!tg,tfJf>!so:JO2!sD/O4!#<G6!#4G%g01?^S5:Q39fO!#<I/N!#<QL!#<IB5;Q3\O2S5<!x^$Q5<!v&$!#7]0Q5:Q5;Q3]O2S5=!sO&=!y<+!sO5_O2S5>!sO&>!sO>bO2S5?!sO&?!sO>fO2S5@!sO&@!tr>gO2S5A!sO&A!sO'!#=%15BeQ5Beg01@hQ5;Q2EQ4aQ44Q1?O2S5CQ4d!s4%Q3\Q1X!#;g$!s=0]Q1Z!s=6_!s=9b!s=9f!t&9g!s=&FQ5CO1S5D!#<n/5EO2S5FeS5GQ5FQ1EQ4YeQ4Yeg01B7Q39fP!yC0O!yKM!yCBQ5DO2S5HeS5IQ5HQ4Mg01CFQ1\fRQ39fQ!tF0P!tNM!zcDJQ4dg01DTS5KQ2Cg01E`Q!#a/%!$1'15!$,5,5LO3S5MQ2JO4S5NO4S5O!}j&!yJ%1]fP!#MM$2!s8$]fPQ5LO2Q4AO2!#8+\!#=8+!#S+Dg01FlS5P!#8-%!#TH%_O2!#7}'!#7mH!t|&51!uQ,1!uQ&!#7d4!#5M$Q!#5M$QfE!#:oc!#=R,!ui@!u^25LO2O3Q2zQ!#UD+!udP5!w}&1!w}-!ud9Q1MfQ!ud1!#6m$!vM'Q3mQ5JQ3eO2S5Q!y+0Q5Q!t-,O2eg01GOS5RQ5JQ5MO2eQ2Cp-0g01HZQ!z`$Q5NO3g01I7!|+%5Jg01JA!sC-S5SO4Q!sj&SO2n!$=j&20101eQ5OeQ1EO4g01J^!sk'Q!#4W$!sl$O2S5TQ5NQ2FQ5TO1O3S5UO4S5VeS5WQ5Vg01KmS5Xp,2f!$:h$1M?S5YQ3!}Q$2CQ2J!s/'}!s/-FQ2C!su%Z!#3w$[!}`$9Q4bO1g01NZQ3!y4$F!s;'!sT%\Q4eQ5EQ5UfR!~:&Q!~jM!~b5S5]Q3;!~c%Q1pQ1rfSQ1zg01OeS5!#O=$|O1S5_!v5$bQ3DQ1aO1!s4'AQ2:O1S5`!s7'e!sN-cO1S5a!s7-dO1S5b!s7-eO1S5c!s7-fO1S5d!s7-gO1S5!s{+^!s@,3EO1S5f!s7&4!tn+h!sR7IO1S5g!s7-JO1S5h!s7-KO1S5i!s7-LO1S5j!s7-MO1S5k!s7-NO1S5l!s7-OO1S5m!s7'!uM+`!sI-RO1S5n!s7-SO1S5o!s7-TO1S5p!u;3!uV,DQ3W!wF,DQ3X!s40Y!s40Z!s40[!yg%!yd$!xr0q!s5/!s$KS5rQ2Fg01Q4S5sO1Q1`Q3!wu$tQ!#<\2\!#990!s%~!s%g^!$A<4!s$AS5u!sKE!s$AS5vO1S5w!#A=8CQ5uO1S5x!#AE7!s=8b!s=9fQ!t28g!s=81a!w~&5v!tr%y!sJ6`!~o%!sB8b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=83E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=%!#Io0!s$cS5z!t7$KQ5MQ2FQ5!#h[$5{Q2F!#?;%5KO2O1S5|!sF'Q2!#M/$!s%%b!#M5%}Q44O2S5~Q4bO2S60Q4dQ!s4$!s/$}Q44!uC$b!uC$eQ1_O4Q1hO4Q3hO4Q2FQ60!tJ$61O9S62Q4KQ1sQ4ag01R@S63Q2i!#lb$2S6!sq$!s9,Q!sU$O4S65O2Q1@Q64g01SOS66Q1\Q!#@l%}Q5[Q5\g01TVQ1p!#@#$g01UhQ1?Q5]O2Q5UO5S67Q!#mu&8Q65O3dQ2~Q1sQ18Q1rO2S68f4f3!$Yr%L!$5w-g01VHS69Q39fS!#Lg/!#A3M!#LgB6:g01WSS6;Q62O1S6<!$\r$RQ2BQ1@Q2CQ!$Q2$1X]S6=g01YkQ4eg01[9O2S6>Q6<!#FE$JO3S6!$&B$!$6/&U!$]I%6!#a5%i2E1rpB112E!uV%\BS6AQ1\fTQ6:Q62O4!$8d1SQ1rfTQ1zO5S6B!$X[03mQ!u4$]LS6C!u4&DO2O1g01^TS6EQ6:fTg01_aS6F!sG&GO3!$9F%!#TW$i2F1RpB012FO!$LN0!w?%T!w?0S!wGM!w?DHQ!w20!vY2V!vY'I!#K4,E!tf$!vO$UQ6H!vO7TQ1rfU!vO&J!vO5HQ!vB%Q6EQ6HfUQ!v04!v'%!$=@=UQ1qfV!$=@5!s:%O3S6KQ!#o-'!$=C$P!}D%L!s>-3Q1GfO!s>%M!s>-6Q1GfSO!$=I;!sA+!s;&A!s;,!$=I4W!$=I4S6NO!$=L7f0!xh0V!xh0U!s-&T!xxE!xhDO!xh@X!xh'P!xh9WQ6O!xh7VQ1rfW!xh&Q!xh5O!xh/OfW!xh5!ur,W!ur0V!uzM!urDRQ6<f1!ur51A!$iW$Q1AfY!ux'S!ux9XQ6R!ux7WQ1rfX!ux&T!s=+1!ux'R!ux/RfX!ux3!{Z>YQ1qfZ!{Z6Z!{Z+U!{Z3!#S8$6V!{Z3!zj$S6W!{Z3W!{Z=W!{Z7W!{Z:[!{Z7X!{Z<!x`%Y!x`0X!s-&W!xpE!x`DYQ6<f3!x`86!x`'\!x`'Z!x`9[Q39fZ!tq0Y!tyM!tqD[!yd7ZQ1rf[!yd&!s=,4!yd'[!yd/[f[!yd5!uf47!uf']!uf']!uf9\Q39f[!uf0Z!unM!ufD^!uf7[Q1rf\!uf&_!s=+5!uf'^!uf/^f\!uf1!|J>]Q1qf^!|J6^!|J+`!|J3X!|2%a!|J3!{Z$S6b!|J3[!|J=[!|J7[!|J:_f1O2S6c!|M3d!|M<!xQ29!xQ$6cO3S6e!xK9_Q39f^!xK0]!s-&\!s-&[!xc=!xKDf!xK7^Q1rf_!xK&g!s=+8!xK'f!xK/ff_!xK3!u2'`Q39f_!u20^!u:M!u2Dh!u27_Q1rf`!u2&i!s=+9!u2'h!u2/hf`!u2/!zU>aQ1qfb!zU6b!zU+j!zU3\!z=%k!zU3!ye$S6l!zU3_!zU=_!zU7_!zU:c!#7y6m!#7y<!wr$bQ39fa!wr0`!s-&_!x&E!wrDn!wr7bQ1rfc!wr&o!s=+<!$7%+b!t_0a!tgM!t_Dp!xv/pfc!xv1!tu0cQ1rfd!tu&q!s=+=Q1}!s=&O3S6r!$HQ+!sd$!sP1!uG'c!uG0b!uOM!uGDsQ5_!uG+sfdQ2FQ5s!yN%!uL7dQ1rfe!{81>Q1}!s:&!yV'ef0O1S6tQ6rQ1tQ1uQ2`Q18Q1r!s+$!sy0ff0fg!sx1@Q1}!s:&O!$T?$6f1Q1qf0O6S6u!sg2eQ1qff!sh1?Q1}!s:&O3S6vQ2NQ2O!tT'}!tT5hQ1qfi!wu&w!s=+Bf0!s<&!tW-2M!tW%x!sj2gQ1qfh!tW1AQ2M!s:&O3S6yg01`jS6z!#39:iQ1qfj!sj10Q2M!s:&O3S6{!#392d!~y%|!#392c!s>%}!#392g!#39<g!#396g!#399k!#396~!#396fBQ4M!{I'!v|-Q2M!v}+S70!tG,1AfBQ1~O2!u>,71!sE222!sE%b!sE%2!sE35O2S7!v#$f!sH%4!sH39O2Q2;O3S75!sA3=O2S76!sc-7!sH3@O2S78!sH-9!vA01AfD!#Bj&j!vG67:O2S7;O2S7<O2S7!t?$>O2S7?O2f0Q4MQ71Q7?g01aDS7!v4-LQ2BeS7AO2S7B!#3'+h!#3'/g!s-&f!s-&e!s-&d!s-&c!#3S+!#3'B7Cg01abS7DQ5rQ7A!xG$1!w_&f>Q7AO1S7E!#\`&!wv%2S7FO6!v&&!tu$!x5'G!}<'!zw$!s0$@Q18f!{1$eO1!|w'!sv,d!sv%HQ1AfC!y+$!}6$7Ii2G1ApB212G!vN$2Q7>Q!vI/BQ1=Q21!%>=+21!%@_$7J!vc%KO2S7L!vc&7CQ!uZ&K!uZ,b!uZ%KO1S7M!tb,b!tb%N!uZ,L!zJ-!#3p'!ul$!uZ2d!uZ-7F!uK%22!uK'P!uF-4Q7=!uF64!uF-4!uF&Q!uF%RO2S7S!uF4R!uF,f!uF%RO1S7T!uF,f!uF%U!uF,S!{A+!uC,g!uC4h!uC,S7V!sv,g!sv%W!uU&!}B$Xf0O6!uU-5Q7<!uU5!%5j+!%C9&!s7%!u_&Y!u_%ZO2S7[!u_4Z!u_&2;f>Q7ZO1S7\!tc&2!|z$]!uW,[!~Z&^!uV&2;!uR/2;!wk,]!u<&9!wk'_!u<-7Q7;!u<0I!tp%`O2S7a!tp4`!wQ4`O1S7bQ!wB/a!wB:7VQ!vq+=O2S7c!vq29Q7:!yH6?!yH-?!vg&d!tu%eO2S7f!tu4e!tu4eO1S7g!tu0f!tuF@O2S7h!tu-2BQ2Kf<f1g01blf1Q!%8}+HO3Q2IQ2~f0O5O2i2H2Hq!wK$H!s+$!$>b,!s$%i2I3Hms!t$$I!s+$3!s2/i2J4__rc!s4$J!si$Ii2K4Hinv!s4$K!$e#$n211100001012!$-@%!sF$3i2L3Hfr!s3$L!sSEM2H!#fh$M!sRC!#;^%!sL&0!sL-12@000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!v,%Ri2S4Hsc!$3J$Si2T3Hs!v$%T!%&e$HO2S7iQ2dfJfHQ31Q33f0fIfK!%H_$212=O3O6i2U2D!$a2$UQ2[Q34O6!u4$Uf0O1Q2SfFQ2^O2S7j!$pa%IQ!%,<12SfHf0!$zS'7kf0fI!so$Q2SfGfI!$}X'HQ35!$r$,!$xh'!$uu-J!$uu&cO4S7lQ3jO3S7mO3S7nQ!$t717mQ!$sZ-!sT$f0Q2SQ3sQ3p!$`x17lO4eQ!$`i&Q!$`d67nO3O4S7oeQ7oQ!$`_$!$`R47lQ!$`1%7p!$`127pO4S7qeQ7qQ!$V<$!$@R$!$?5$5WQ5VQ!$4^+Q!$4YAJQ!$4Y+7r!tA%sQ!$450!$3I8Q5^Q!$3<9!$344!$3+'!$2|'!$2t'!$2l'!$2d+!sA+!$2\=!sJ+!$2T&!$2L'!$2D'!$2<'!$24'!$2+'!$1|=!$1t'!$1l'!$1d+cQ!$0YY7t!#M0&Q5tQ5zQ5{Q!#yX,61O9S7uQ7pQ1sQ!#x=3!s@$O4S7v!#x=&Q!#x81!wz%!#wp/7v!#wp%!#we<Q69Q6:Q6;Q7uO1S7w!#vW7Q6=Q6>Q7wO!#vC'7xQ6@!#\%8TQ6:Q7u!#S}'!#ui7Q6C!tA&y!#PL':fTQ6F!s=&zO!#rP6O2S7{!u74HQ!u/07xQ!#t@?!tj/!#t+7!tb-HfUQ!tZ:!tU1K!s+$L!s+$!#s03QO!#MF;!sA+!s;&A!s;,!#rbF6O!ur5!#qJ>!ur/!#q67!ur-OfW!ur5!tF'RQ7w!#p2,7xQ!#op?!tF/!#o\7!tF-RfX!tF3!w21U!s+$V!s+$!#n`3U!w2=U!w27!s;%!#n:@6YQ7w!#m6,7xQ!#lt<6[!ud0!#k\7!ud-[f[!ud5!t4+!#kB;6^!t40!#j&7!t4-^f\!t41!vp1`!s+$a!s+$!#i-3Y!vp=Y!vp7!s;%!#h]@7xQ!#hI<6f!uR0!#g17!uR-ff_!uR3!#g1+6h!sr0!#eq7!sr-hf`!sr/!vD1j!s+$k!s+$!#du3]!vD=]!vD7!s;%!#dOE6n!u80!#c746p!u8/pfc!u80!#_&-6uQ!#]`'6xQ6yQ!#\6-!#[^$!#[L$!#[:4e!uV=e!uV7!s;%!#Zl>!#ZM$!#Z4$!#Ys-!#Yi$!#]&$7!t\$!#YT-!#YJ$!sD&!tt-78!s>-~Q7:O2S80O2S81O2S82O2S83O2S84!#Xl,84!#LZ%!#XV'!#L/$7t!#WM2Q7EQ7FO6Q7GQ7I!#MG,2Q83!sk'L!sk4!#U^0Q7MQ7NO6Q7OQ!#TV/|Q82!sk'S!sk4!#T',dO1Q7TQ7H!#Sm1!un$!#MZ+e!#Sm3fO!#Sm+85!#Sm+eO!v=$6Q!#Sc581!tb'[!tb4!#S-+Q7\Q7]O6Q7^Q!#R6/}Q80!sg'a!sg4`!uK2b!uK0a!uK:85Q86Q!#Ql3~!#Ql+!#QA17t!#QA/!t9$g!t90f!t9A!#Q0,f:!#PM2!s>$!#PF5!s+$!#P>%!s+$K!#O5GL!sLH!#P%cS87!to$N!s+$O!s+$!zL%Q!s+$R!s+$S!s+$TQ7ig01d=S88fJfHQ1?Q1!%@%5k!$]rB2{!$]r+{!$]5G<S89!t='!%O3&!%O&78:f0fKfI!#Q,0!s0$!#Q#5i2V1si2W1ln200112V01021112W!s'$!s^$Vi2X2D!$x?$X!#Q]&DfEO2Q2VQ!%^=$2YQ2ZQ2]f0Q2_!#Q5'!#Qp-2cf0fHQ88fIfHQ2eQ2fQ!%Vv$89Q!u+$LfKf6!u+'!s+$>!s+$?O3S8;!%Po$H!%Po,I!#R=9!#R4-`O4S8<Q!%IE2`!#RN$8=!#RN$8>O3S8?!#RN/8<Q8>f4Q2SQ3q!#R<48<O4eS8@!sW-=!%GI+qQ!%G>38=!#RmC8?O3O4S8AeQ8A!#Rm;8=!s/'<Q4IO3S8BO3O3S8C!#R{28CO4S8DeQ8D!#R{\JQ!$`C%8E!#Rh~!#RhF!#QK'!#Rh=!sJ+!#Rh~!#Rh2`!#RhZ8F!#RhD8GQ8C!#Rh7!s@$O4S8H!#Rh:!wz%!#Rh/8H!#RhM8GO1S8I!#Rh>8IO!#Rh'8J!#Rh@8G!#RhD!tA%K!#Rh2!s=%LO!#Rh8!#Re5!u+08J!#Re@!tg/!#Re7!t_-HfUQ!tW:!#ReMR!#Dq<R!#Dq6!s;%!#ReI!ur4!#Re>!ur/!#Re7!ur-OfW!ur5!tF'RQ8I!#Re,8J!#Re@!tF/!#Re7!tF-RfX!tF3!#ReMV!w2=V!w27!s;%!#ReC8I!#Re,8J!#Re@!ud/!#Re7!ud-[f[!ud5!t4+!#Re>!t4/!#Re7!t4-^f\!t41!#ReMZ!vp=Z!vp7!s;%!#Re@8J!#Re@!uR/!#Re7!uR-ff_!uR3!#Re/!sr/!#Re7!sr-hf`!sr/!#ReM^!vD=^!vD7!s;%!#ReH!u8/!#Re7!u8-pfc!u80!#Rejf!uV=f!uV7!s;%!#Re\eO1O3S8MQ!#Re7!sD&N!s>-8!s>-O!#Re%PO2S8QO2S8RO2S8SO2S8T!#Re-T!#Re88F!#ReNS!#Re88F!#ReJ8MQ8R!#Re88F!#Re/e!#Re$86!#Re1!#Vs$!#O,'f!#Re3gO!#Re,UQ7U!#RV7Q!#RV88F!#RVF8NQ8P!#RV88F!#RV/!u<$b!u<0a!u<:!tz&!#RV1!xO$!#RV88F!#RV/!t9$g!t90f!t9A!#RV~!#RV~!#RV=!tl$!#RSH2[Q!&#e$!#zu,J!#Pn:8;!#zo/!#ze'!#Os07k!#Os$;!#zS&H!#zSB!#O'/J!#O'/V!#O'%WO3S8X!#O'3WQ!#Nd/V!#zS/!%o`28V!#NdDX!#Nd$YeQ8Y!#Nd<VQ!#NV&Z!#NV3ZO4S8[eQ8[!#NV^!#z@%8\!#NVH7uQ8Z!#vP:!ta%]!#Jf;\!#Jf4]!#Jf87{Q!#YIO2[!#Uj&!#U^&J!#Wd<!yt1!#WZ>!sL$X!sLCQ1}!~9+3Q1r!s3/!$PW;DQ1Gg01gSO1fEQ1!&HC1}!s:&!#;E-!&C\$!&Te$f?!#;a0!sB$7J!sB%>!sB7Q!sB$!&70%BfAO2f@O2O1S8^!sS5Y!sS$g01f7!sr61IO2Q!s]7d!s>'!#OI0!$2l$7Y!s/&1I!s/'L!sA'J!s/'Q!s/'dQ!&D^+!s$$!#P'$!#>H&LQ1AfFf!&&8Iei2Y3Cn!%tM$Yi2Z3H!s3&Zi2[2HW!s2$[i2\2Hl!s2$\i2]2Hh!s2$]i2^2HL!s2$^i2_3HF!$2p$_i2`3H27!s3$`i2a3H19!s3$ai2b3H2!#6D$bi2c3H1!s3%ci2d2H8!s2$di2e2H!tt%ei2f2!tc&fi2g1!tb%gi2h2w!%i;$hi2i4have!s4$ii2j3le!&Rc$ji2k2!td&k!s+$Fi2l1M!s1$lo").
Qed.

(** memcpy's return: next += copy, put += copy, have / left / length -= copy; on round (length <> 0) *)
Lemma sto_m_back : forall (M : word -> option byte) (R : bvmap 5 word) (FR S cp len have left PP nx : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw cp -> getr R 25 = zw cp -> getr R 21 = zw have ->
  getr R 20 = zw left -> getr R 26 = zw PP ->
  0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < cp <= len -> len < 65536 -> cp <= have < 2 ^ 31 -> cp <= left < 2 ^ 31 ->
  0 < PP -> PP + left < 2 ^ 63 -> 0 < nx -> nx + have < 2 ^ 63 -> cp < len ->
  (S + 112 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M (S + 108) 4 len ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_MR) M s6p_rom)
                (mkst R' (zw sto_C) (wbytes (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + cp)))
                                            (zw (S + 108)) (Z_to_le_bytes 4 (len - cp))) s6p_rom)
    /\ getr R' 21 = zw (have - cp) /\ getr R' 20 = zw (left - cp) /\ getr R' 8 = zw (len - cp)
    /\ getr R' 26 = zw (PP + cp)
    /\ (forall q, reg_in q [8; 10; 11; 20; 21; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S cp len have left PP nx H2 H26 H8 H24 H20 H19 H27 HFR HS HSa Hcp HL Hh Hl HPP HPl Hnx Hnh Hlt
    HSF Cnx Clen WN WS.
  unfold sto_MR, sto_C. symex_pc_lit.
  symex DPImg.psegs isC_C 30%nat [false] [RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 34%nat); (21, EVar 35%nat); (20, EVar 36%nat);
     (26, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63);
     (40%nat, 65536)]
    NoRegions [FR; S; cp; have; left; 0; PP; nx; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x36c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-MB" G end.
  exists R'. split; [rewrite ?szwrap32_small in Hms by lia; rewrite ?Z.add_opp_r in Hms; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].
Qed.

(** ... the last copy (length = copy): hold = bits = 0, mode = TYPE, to the dispatch *)
Lemma sto_m_end : forall (M : word -> option byte) (R : bvmap 5 word) (FR S cp have left PP nx : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw cp -> getr R 25 = zw cp -> getr R 21 = zw have ->
  getr R 20 = zw left -> getr R 26 = zw PP ->
  0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < cp < 65536 -> cp <= have < 2 ^ 31 -> cp <= left < 2 ^ 31 ->
  0 < PP -> PP + left < 2 ^ 63 -> 0 < nx -> nx + have < 2 ^ 63 ->
  (S + 112 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M (S + 108) 4 cp -> cell DPImg.psegs M (FR + 64) 8 TYPE ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_MR) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + cp)))
                                                       (zw (S + 108)) (Z_to_le_bytes 4 0))
                                               (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6p_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0 /\ getr R' 10 = zw TYPE /\ getr R' 26 = zw (PP + cp)
    /\ getr R' 21 = zw (have - cp) /\ getr R' 20 = zw (left - cp)
    /\ (forall q, reg_in q [8; 10; 11; 18; 20; 21; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S cp have left PP nx H2 H26 H8 H24 H20 H19 H27 HFR HS HSa Hcp Hh Hl HPP HPl Hnx Hnh
    HSF Cnx Clen C64 WN WS.
  unfold sto_MR, pcb_disp. symex_pc_lit. unfold TYPE in C64.
  symex DPImg.psegs isD_C 40%nat [true]
    [RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 34%nat); (21, EVar 35%nat); (20, EVar 36%nat);
     (26, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 65536); (35%nat, 2^31); (36%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63)]
    NoRegions [FR; S; cp; have; left; 0; PP; nx] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x36c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ME" G end.
  exists R'. split; [rewrite ?szwrap32_small in Hms by lia; rewrite ?Z.add_opp_r, ?Z.sub_diag in Hms; unfold TYPE; exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; rz| fr_done Hfr].
Qed.
End FXG.
