(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_slow_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 81 of its 250 lines of code are new or changed and 20 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Export Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_slow_kit () := KReplay.lz_vm "#$n;I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Frame5munch!s}j1U:Z_slow_kit6!s/$WI!t%v8!s/$ctx!v/l1U6Z_drep;relro_cleanC56Stdlib6ZArith6BinInt1Z2le!sB<3subC!yi@;bv_unsigned!u5kP!v<-4r_sp!v6l<Z_defl_iface<Z_SLOW_STACK!zl25Logic2eq00I!|>=Z00!vY<6modulo!||>Z!|W?1Z01I!x}r7dlay_ok!z#u:!t$$below!u'uio_sep!u'mZ6ZIface7zlength!x1=of_natC!#4w;!sf&!uhr3din!szsA!~h-_!#5|p!t0&5lo_Ss!s|tapart!s|s4dl_S!#:cF1!uFtdl_As!wBxw!tzxw!tzxp!tzxp!#:f<mul!u?xh!u?x!}Syb!tzxb!#<$73and!#;c=3add!t\s6dimg_S!#@v=t!t^=po!{Ot6dbel_S!s}s7!s}$NI!#@?8or!#=st5dl_NO!t>84True!t@vio_ni!u>xI!tzxo!s|s4lo_!#8us6blk_ok!tzww!s{wp!s{wh!s{w!#6Ys6io_imgK!#6Z;1!#4z24Znat5Nat2Z9is_nonneg!#5G;>pow_po!sND:pow!sJ'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&K!#Mi:1!#Uq;:comparison!#94=7!sL%eK!sm;4list01I!u$5:ZM!s1';!s|%!ws$!#OL-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<!#]&&2!utF6!tWE!tzF4!t8F3!xY<8B!sJ&!sH6!{J-CZ!sT$Checker_sou!y6?bool!#aV-!sF81!t@A=!t@0!sR6!{~&4find!~@=div_modC!#5V7no!#CP=div!sC<=mod_pos_boundK!#44F2K!#A-<!#P+j3Lib9LiaTuning9zify_done!y[E5!#4E?3!sD@!u4o!#eU$=disjoint_from!#7DA2!zF=prod!zF?!sF$!#TIs8RELRO_LO!t#zHI!#^YjZ<DeflateState=d!s3%_stat!#H[n!#e\-SINV!#AosDREP!s{tdou!#[vk!w/17ds_strm!x5k!#i]-3Box!#?k35Peano2l!xCn!uH1:cs_out_rev!~kn4Step8rw_cells!#3lnImage5usegs!#jX?3!{jw:!s/$frame!#68s3stk!s{t5wmo!#QPk3Lib3Mem7mem_in!yFpExec3evt!w|w=!s/$post_gen!u+n6M!|Q$2MS!u,w5slowR!#vy@7Z_to_bv!{Sx!#ur%EP!#Y#j6Common8PropExec7seg_romC:!u4u3KIT!#|E$!#pYn!we0c_lo!#62r@!#62&_read_atI!~qnCells4cell00K!s~y5!#C9;3nat!#N\=!sE$1!tdz!#DWk!#=F-5r_s1!t$}0!t$w4r_s9!t#{8!t#{7!t#{6!t#{5!t#{4!t#{3!t#{2!t#{1!t#{!}0{ra!#8|m3Mem2wa!#]dC!#U9oCells7cell_atI!#7q?0!tFt5csizeC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov!#<@$bytes!tjt6c!s~%!#[o68eq_ind_r!tDj!#A|26v_addi!#DW@9bv_!$<P$K!$CeC1!sqAD!#EJ%_obligation_!sYB:bv_extract!#Ns=N01!xLK6BvBase@le!x?%_to_wor!#b+<9add_assoc!wj86!wj%!}Vr3le8!syr8load_u64!u=<sym!tBn4Step=wa_of_!#K2&!{K;trans!tJsD!$DH&!tM'_add!z+A6!sK'!yb95!~x$7Prelude4sext!}Pz9b_add!t/n3Lib8StepFast<sf_!x|$goal!t/w;sf_evt_step!#60n!#X=$mkR!#<Vygp!t#ztpK!yj@5Instr5instr06!sRHmsize04K!zjItree02!sSO1!#;vY:fetch_word!#rkA2!t0Z8is_ecallI!vrM0!~2BDecodeC:d!s-$_any!{~w?sf_install!}7$K!uwY>machine_result01!v#A3Sem4core00K!sOJ1!#5YH9bvmap_setI!#B;Y!u@'!#n=p!#4;3pair_eq1!t-w8sf_congT!u3~r_eq2!#;gr@!#;^&lit_self!#|@<add_0_rC!yUD5alu64!#4oGaluop!#K+k!#<028alu_addi!#6wM8!#>\En!#?%Enot!vHE2w!zLo!#gw%6ret_pc!ujN4!#=6s;stk_releas!#oRoCells:!#ci$!#O6$!$$-3;ZifyClasses;rew_iff_rev!sQB5mkrel!#Et8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!$4gH!y{o4!|g$evt!$,7%!vN62ex!$<P3!s@,!$#Ew5SKret".
(* kr_t_Z_slow_kit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_SLOW_HEAD : Z := 0x23058.
Definition Z_SLOW_AVAIL : Z := 0x23038.
Definition Z_SLOW_LTAIL : Z := 0x23638.
Definition Z_SLOW_TAIL : Z := 0x23674.
Definition Z_SLOW_EPI : Z := 0x238b8.
Definition Z_SLOW_TRAP : Z := 0x238f4.

Definition slow_post_gen (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (code : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz code) a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
              (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned (r_sp r))
    /\ DREP m' L dF /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).

Definition slow_frame (fj : list byte) (r : sregs) : list cell :=
  [CB 8 fj; C8 (wz 4097); C8 (wz 4294967295); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition slow_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
   (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Definition slowR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (18446744073709551615 - (dl_As L + 2504))) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (18446744073709551615 - (dl_As L + 212)))
      (wz 18446744073709551615) (wz 261) (wz 31) (wz 3) (wz 32) (wz (dl_As L + 2504)) x28 x29 x30 x31.

Record slow_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkSctx {
  sc_lo : lo <= bv_unsigned (r_sp r) - Z_SLOW_STACK;
  sc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  sc_lay : dlay_ok L;
  sc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  sc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  sc_relro : relro_clean me;
  sc_din : din me L inp }.

Lemma dout_munch : forall W m m' L rest0 c, dout m L rest0 c -> Box (length (cs_out_rev c) <= length rest0)%nat ->
  munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_NO L) (Z.of_nat (length rest0)) -> dout m' L rest0 c.
Proof.
  intros W m m' L rest0 c D [R] MU WM DJ. unfold dout in *. eapply u8arr_transport; [exact D| exact MU| exact WM|].
  rewrite (outv_length rest0 c R). exact DJ.
Qed.

Definition SINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -128) (slow_frame fj r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Definition SK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition SKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz code) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_SLOW_EPI) fc None m' (seg_rom usegs)).

Definition Z_SLOW_HASH : Z := 0x23080.
Definition KH (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  SK L flush rest0 lo r fj F fc me Q Z_SLOW_HASH X.

Definition Z_SLOW_DECIDE : Z := 0x231d0.
Definition KD (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_match_length X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_SLOW_DECIDE) fc None m' (seg_rom usegs)).

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma slow_relro : forall m, munch (slow_W L rest0 lo r) me m -> relro_clean m.
Proof using CTX inp.
  ltac2:(KReplay.run1z (kr_t_Z_slow_kit ()) [] "#$8<p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15!s2%6O1S17O1g002;Q10Q11Q14!sB%8O1pB1000g002]g0044p,1Lp,5rest0p,2lop,1rO4S19p,2mef0O3p,3CTXg005OS1:!sW%3inp!s]4!sX$O6Q!sKEg006nS1;f3O1f0g008JS1<!sJ$g008fS1=g009CQ17g009m!tc$1O2S1>g00;FO2O2g00<iS1?g00=CS1@g00=aS1AQ!sJ$>AS1BQ15O1S1CO2S1Dg00>_S1EO3g00?=p,1L!vD$@W!t|%2loQ1>!sD$B2p,1Lg00CLQ1@!u?%O2S1Fg00Ddg00EDQ18!uQ'O2S1GO1S1H!sk$O4S1IQ1;!v+%1g00Ed!s2$!v3,!t3$G8Q!w''@f1f?g00HZp,1Lf4!uS$J0S1Jg00KFS1K!t|%Q1B!xu2L[S1LQ1LQ!x{%S1M!y&%!s3%Ng00M@S1O!se8!s]$!s+/L!s2'3!sk,!s$3S1PO4g00NV!ty$5O2Q1JQ!to,Ng00OlS1Q!tA:!s%56!t37R!s,%S!t:$QB!t:$6!t:7RXS1T!x:+SnS1U!tB'!v0&V!s6$RO1S1WO2S1X!sz$T!sl$f7!sz7UaS1Y!s7'!sU%W7!sU$8!sU7XMS1Z!s7'!u$%YcS1[Q1<!uu7L!u{7!wD+!x-$S1\O1S1]O1!s$;S1^!z'%2S1_Q!t:$g00Z>S1`Q!x],PO2S1a!sO+b!sO%Q1`Q!wf,SO2S1c!sJ+d!sJ-T!uz,2S1e!sJ+f!sJ-Y!sJ0g!sJ+h!sJ-Z!t:0i!sJ+jQ1[g00Z[S1k!sI'[g00\2S1l!s`$>Q1N!{s$\NS1mQ!x:&]O1S1nO2S1!sm$p!s\&!sj$!}~,S1qg00^B!s<3rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1z!s}%_ZS1{!u@'B!x9CL!s;4L!|]6S1|!xC9}Q1=!t41L!s%4!sa:~Q1}O2S20O2S21!w&&!u-$>!s@&2O2S23!w^$!uG$21!{/+!sP&`!{@/O2S24!sa$O2S25!s^1O!s^0a!sM+6!sM1Q!sM0c!sM+7!sM1T!sM0e!sM+8!sM1Y!sM0g!sM+9!sM1Z!sM0i!sM+:!sM/g00`4S2;!uv2!s7'Q1HO2S2<!sc+=g00aJS2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2Ff8Q1_Q!y\$Q1bQ1yQ2Ff0!s1&1[Q1dQ1x!s:&!s1$1[Q1fQ1w!s:&!s1$1[Q1hQ1v!s:&!s1$1[Q1jQ1u!s:&!s1$1[Q!|Q,t!s@&!s7-1[Q1pQ1s!s@&!s1$1[Q1qQ1r!s:&qQ1rf[Q1Ig00afp,1LQ1FQ!#:r%f0O!xo%lQ1Eg00c<!vV0EQ1!#=%&dR!sa31!sa-Q!w7/[!sb'!w1$G!w^$!#>B$O2!st&ehp,1Lf`!s3$g=S2H!#540!t#,!zP,S2I!s=$?Q1@Q1A!sW-CO2Q1EO3S2J!s_'aQ!#3]+2Q1\!|\$2S2KO2S2L!yD&1aQ1S!ua&^!t8-O2S2MO2S2!|:$O!vg%2IQ2OQ1[Q2JQ2N!s:&!s1$1[Q2LQ2M!s:&LQ2Mg00h!{c$fmO2Q2H!#7>0!uT-!|W+S2P!uT1Q!uT5Q!s_'cQ!u?%R!u?'c!u?0Q!u?/SO2S2TO2S2U!to&PQ2U!u'$QQ2T!s:&!s1$1[Q2RQ2S!s:&RQ2Sg00ii!u?$z!u?&!#93-!u?-!~I+S2V!u?1T!u?5W!s_'e!u?&X!u?'e!u?0T!u?/YO2S2ZO2S2[!to&VQ2[!u'$WQ2Z!s:&!s1$1[Q2XQ2Y!s:&XQ2Yg00k>p,1Lp+01H!uB&Y!uB9!#4>'S2\!uB1Y!uB5]!s_'g!uB&^!uB'g!uB0Y!uB/_O2S2`O2S2a!tr&\Q2a!u-$]Q2`!s:&!s1$1[Q2^Q2_!s:&^Q2_g00lS!uB'U!uB&Z!yw9!#63'S2b!uB1Z!uB5c!s_'i!uB&d!uB'i!uB0Z!uB/eO2S2fO2S2g!tr&bQ2g!u-$cQ2f!s:&!s1$1[Q2dQ2e!s:&dQ2eg00m!~k$!#3a,p+01`O5!#7z&<!tJ/!#3o+O2g00o?S2hQ23Q2Eg00oZQ1GO1S2iQ2Gg010?!~b$nO2S2j!v0'VO2S2k!#4R&nO2!s?'oO2!#M\$S2l!s/'m!sN'!s\$nQ2>g010g!s}%f1O3pB0000i202HapB0120S2oQ!sP$!sa'oO2S2p!sx%pB1!sI$qg011KQ1>!wE$S2r!sS'>O!#6y'C!s1,DO2S2s!si+!ti$tf2g012<S2ug012VS2vg013!t}+O2Q2keS2wO1Q2lp-0Q1@g013]S2xg014=S2yO1g014iS2zQ!s3&5IS2{Q1@f!yI$|g015gS2}Q1@!sE$6ES2~g016iS30!s;'7TS31g0183S32Q32g018SS33g0193S34Q!sQ&Q31Q!sG$Q!sB%WS35!tc%:BS36!zW$^O2g01:eS37g01;LS38!s>$3O2S39O4g01;oS3:O7S3;g01<OS3<Q32!tW$=1S3=!t<7Q!tS9Q!tN'=US3>Q1@Q!tT&}O2S3?g01>8!s<-~O2Q3?O3O3Q37Q39O4Q!tW%@g01>[!t07f3O6O7O8g01??!sG,!uD$Ag01?af0f2Q!x1$@SS3Bg01A3S3!xj$?Q!s6%Sf0f2O2Q3CO3dg01B!}z%Ef1O3O4S3Di214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!zn$4i254__p!s4%5!y>%!|{%f0O2S3E!#B:'!y&$3Ff2!|7'!{4$4!s+$5f0Q22!}u+]O3i267__arith!tE$6i277__sat19!s7$7i28!s7&7!s7$8i29!s7&8!s7$!sN+:4cstr!s4$:Q2hQ25Q2DQ!~E$Q2jQ2mQ2oQ2qQ2rQ2tg01B^!|i+3Gg01C?!#5O&CQ1EO3O1!s6'>Q1`Q1UQ1Cg01CX!s]'O2!}'$O3!||&3Hg01D5!sE%Q2uQ!|{$D\!#3D+CO2eO3S3IQ1[Q2s!s=$D!sr&S3Jg01EBS3Kg01E!tk-LeS3MQ3Lf0Q2>Q2nf6f0f1O2i2;1!#3V$;S3NQ2nQ2p!w-$;S3Of7Q2wO1S3PQ2lQ1@Q2x!}u$Q!}}&Q2|Q!}i&Q2~!{_9!|5UQ!|0&9!{u'NO2O3S3Q!{s$!s9%SO2S3R!{~&Q3;O7Q!}T&!t@<@!tCB!t,%?!sz&O7O8Q3AQ3D!{R%!{F%!{=%!{5%!tV$!#O?%f0!tt$!#96$3EO2Q1{Q3F!sC&!#L{$!#J$%!{7/f0!#MF'p+01JO!t/%6!zL%!zX%i2<2z!{?%<Q25ei2=2H!t]%=i2>2H0!s2$>i2?1H!s1$?!{J%!{?/!{7-6Q2C!{7;Q3GQ3HQ3IQ3JQ!yE-3NQ3OQ!xt~!xtGP!xt%S!wm$!xiqS!xibP!xi?P!xi<!#I~%fp!xf7!x`'6e!xZ%!xT%!xOF7Q2B!xO~!xOwRO3S3T!xGvT!xGRS3U!xJ3S!xJ?S!xJ8S3Vf0!#M4'fc!xM?7!xMS8Q2A!xM~!xMug01G=Q!#@k+VO2!s1'WO2O3O3S3W!xjvW!xjTX!xj3X!xj?X!xj:Yf0!#P_'fV!xj?8!xjS9Q2@!xj_3XQ!tm%!#P2%fI!tm?9!tmS:Q2?!tm`UQ!|H%!#O]%f<!tm?:!tmS=Q2>!|Hb!|K5g01G`!s>${Q1@f2O2f1g01H>!zV$O4!#67~Q!#Ky%!#ni%2O3S3Z!|XvZ!|XRi2@4__x2!s4$@!vV&!|f,f1!|e=f2!|d8!s+$@f0Q1H!#TG'f;O3!y4==!y4O3KO4!s$1i2A2Io!sE$Ai2B2Ib!uC$Bi2C3_H!#L1$Cf1f0O2n201100001012!s/$00!sF$?i2D3_H!s3%D!sSEE2_H!s2$E!sR?2!sR$F2Ih!sR$F!tY11!t+:!tRI!tLKG2Ip!sR$G!tL~!tL<H2Iw!sR$H!tL10!tL~!tL,I2Is!sR$I!tL~!tL<J3IO!zU%Ji2K3IOi!s3$Ki2L2I!sL%Li2M3BN!tm%Mi2N2BS!s2$N!t,+0!tS9i2O3Bhi!s3$O!sSEP5BSimg!s5$P!{EEQ2B!|S%Q!sRER2B!{E%R!sRES2B!zK%S!sRET2B!yQ%T!sREU2B!xW%U!sREV4B!v$'V!sT=i2W3LSb!wl$Wi2X3LS!#O?$Xi2Y3LS!#Y;$Yi2Z3LSw!s3$Zi2[3LSs!s3$[g01H\S3[g01J;S3\g01J[!#6^$O2S3]g01K;S3^!s9%!#zR'4Q3\Q3]Q!s?'!#wK+24!sC6!#oU'a!sC6!#mD'c!sC6!#kH'e!sC6!#iI'g!sC6!#gJ'i!sC5!#vQ'2<O4Q2xQ3]O1O3!s$1Q1}Q20O3eQ3[Q19g01K[S3_Q1=g01M4Q3_O2O3eO6i2\3DIN!wr$\i2]5RELRO!s5$]i2^2I!s2%^i2_3BEL!s3$_i2`3LAY!s3$`i2a4SP16!s4$ai2b4LOs!zA%bf6f5f4f3f2!xu$7i2c5sc_loi2d7sc_sp16i2e6sc_layi2f6sc_beli2g5sc_ioi2h8sc_relroi2i6sc_dinn6!yX%!y_&17112c12d12e12f12g12h12ii2j1!yA%ji2k2MU!tc$ki2l1m!s1$lo").
Qed.

Lemma slow_din : forall m, munch (slow_W L rest0 lo r) me m -> din m L inp.
Proof using CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. unfold din in *.
  destruct DIN as [E|DIN]; [left; exact E| right].
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold slow_W. cbn [disjoint_from]. rewrite zb8_length.
  din_W_sep IO BEL.
Qed.

Lemma slow_epi : forall (dF : deflate_state) (code : Z), SKret L flush rest0 lo r fj F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof using CTX.
  ltac2:(KReplay.run1z (kr_t_Z_slow_kit ()) [] "#,~&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g01NMg00=CS10g0000S11g000SS12g0011S13Q!s%1g001VS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Og002;S1<Q11Q12Q16!t1%=O1pB1!tj$>g01P3p,1Lp,5flushp,5rest0p,2lop,1rp,2fjp,2mefAf0O9g00YcS1?g01QLS1@f1p,1LfBO3Q!s;$RaS1A!s;%!sr'g01T6S1BfBO1O4!sM%UTS1Cg01VnS1Dg00EDS1EQ10g01WHS1FQ!sU&1O2Q1EQ1=!ss'O2S1GO2O1!sn%XiS1Hg01ZBS1If1g00Z>S1Jg009CS1KQ1:g009mS1Lp,1rO1O2S1Mg01[YS1N!wG$!v|$OO1S1PO2S1Qg01\7!ul&1rO2S1R!u'']VS1SQ1If1!v=$Q1Q!s@&02]S1Tg0044!uo/!vc+O4S1U!vc%1!vG'^kS1VQ1I!s=+g01`BS1W!t/$O2!s$/g01aYS1XQ1Ig01bmS1Y!wb%1Fp,2fc!wI$CfBp,3inp!tM22meO:g01dOS1Zg01edS1[!xb11rfAf@f?f>g01g>S1\Q1:fBO2f=f<f;f:f9f8f7f6f5f4f3OCp,1FQ!sL$g01gdO2S1]!tX$g01<OS1^Q1;O1S1_f2g01iCS1`Q1IO1O7O3f0Q1@f!z4$fD!v+$Q1Af!vW0Q1BfE!yC&Q1CQ1D!xs$0Q!y/%E!y/'!xw'Q1HQ1If4Q1QQ!wu&Q!wp%4!wp0Q1TQ!wO'4!tI&!wJ,!s8$!wE$4!wE1!tq&5!tq3F!tq=F!tq:5!tq55!tq<5!tq45!tq+5!to1XQ1IQ!y+7GfF!y+=Q1ZQ!xz6EfDfCfB!xO%fFO2!y4'!x}1!xu'!xh%Q1_f6Q!xV2Af7!vS3H!vS=I!vS:8!vS58!vS<8!vS48!vS+8!xD4!tR4J!tR:9!tR59!tR<9!tR49!tR+9!w}HKfJ!w}TIfHfGf!}N&fJO2!x7'!x,1!w}5:!w}3!v44L!v4:<!v45<!v4<<!v44<!v4+<!w^2!t+$=!t+5=!t+<=!t+4=!t++=!w8FOfN!w8TMf!wp$!w8&NO2!wJ'!w@1!w85>!w83!uf$?!uf5@!uf<@!uf4@!uf+@!vj0!so$A!so<A!so4A!so+A!vUDSfR!vUTQfPfOfN!vU&RO2!vg'!v]1!vU5B!vU3!uQ$C!uQ<D!uQ4D!uQ+D!v@-!sX,E!sX4E!sX+E!v%BWfV!v%TUfTfSfR!v%&VO2!v;'!v11!v%5F!v%3!u:,G!u:4H!u:+H!uj+!sD,I!sD+I!uV@[fZ!uVTYfXfWfV!uV&ZO2!uh'!u^1!uV5J!uV3!t~,K!t~+LO2g01jbfMf5O2g00EdS1afM!tU%3inpO3g01lC!s7,!#F_6mep,3CTXO7g008JS1b!sD$g008fS1cQ1Mg00;FO!#Bh$m]S1dQ1IfOQ1Qg01J;S1eg01o>S1fg020Vg021nS1gQ!s%7g022MO1!s$1S1hp,2fjO2Q1eQ!sm$2lS1i!#BB&0>AS1jg00L[S1k!#J`0OO1S1lO1S1mO1S1nO1S1o!#7V$O1!su%Q!sp'Q1jQ1k!s%~!#L6&pO1S1qO1S1r!ub3!s$IS1s!u82g024DS1tp!#I?$1S1u!sB/5^S1v!sB,w!sB/78S1x!sB,y!sB/8QS1z!sB,{!sB/9jS1|!sB,}!sB/;CS1~!sB+20!sB/<\S21!sB,2!sB/>5S23!sB,4!sB/?NS25!sB,6!sB/@gS27!sB,8!sB/B@S29!sB,:!sB/CYS2;!sB,<!sB/E2S2=!sB,>g013]S2?Q1fO1O3!s$AS2@Q!{J:!s%~!s%~!s%~!s%LhO!{~C2A!s95B!s95C!s95D!s95E!s95F!s95G!s95H!s95I!s95J!s95K!s95L!s95MQ2>Q1hg02FKS2NQ1JQ1QQ1j!#5M,q!sR'OO1S2PO2S2QO1S2Rf?g012<S2SQ1<!{0$g02G]S2TQ1fQ2>O2S2UO2g00<iS2V!sK-H?S2WQ2@Q2MO2Q2UO3eS2XQ2Sg02IXS2Yg02J7S2ZQ2>O1S2[O2Q2SQ1;Q!tq'g00DdS2\Q2MO1S2]O2S2^O1S2_O2O<Q!t<$g014iS2`Q1=O1S2aO1S2bg02KNS2c!#9N$2RQ1hO4Q2TQ2ag02LSS2d!tC$O2S2eO3Q!#9x$PQ1Q!t~$LQ2<Q1hQ!vI93Q1p!vL'fO1S2gO1S2hO2S2iO1S2jf@Q!vL,Q!vG&<O2S2kO2Q!vB,Q!v=&LO2Q2k!v=$lQ2SQ2YQ2ZQ2<O1S2m!v34Q2\Q2LO1S2nO2S2oO1S2p!v-'2bQ!ul%PQ2j!ul-Q2d!sw$O2S2q!ug+Q!ug'KQ2:!ug=k!s+'!#:+$2rO1S2sO1S2t!s7%uO1S2vO2S2wO1S2xfA!uw6:O2S2y!uw8KO2Q2y!uw$z!uw-:O1S2{!uw9KO1S2|O2S2}O1S2~!uw4QQ2x!uw3:!uw$30!uw+R!uw'JQ28!x`?!uj$31O1S32O1S33O1S34O1S35O2S36O1S37fB!um68O2S38!um8JO2Q38O3eS39!um-8O1S3:!um9JO1S3;O2S3<O1S3=!um4RQ37!um38!um%>!um+S!um'IQ26!xf@!xi%!xf%3?O1S3@O1S3A!s7%BO1S3CO2S3DO1S3EfC!uw66O2S3F!uw8IO2Q3F!uw$G!uw-!vl$H!uw9IO1S3IO2S3!v%$K!uw4SQ3E!uw36!uw%L!uw+T!uw'HQ24!xf?!uj%MO1S3NO1S3OO1S3PO1S3QO2S3RO1S3SfD!um64O2S3T!um8HO2Q3T!um$U!um-!ye$V!um9HO1S3WO2S3XO1S3Y!um4TQ3S!um34!um%Z!um+U!um'GQ22!xf@5O1S3[O1S3\!xY%]O1S3^O2S3_O1S3`fE!uj62O2S3a!uj8GO2Q3a!uj$b!uj-!|[$c!uj9GO1S3dO2S3eO1S3f!uj4UQ3`!uj32!uj%g!uj+V!uj'FQ20!uj49O1S3hO2S3iO1S3jfF!uM60O2S3!#7a8FO2Q3k!uM$!#7a-0O1S3!#7a9FO1S3nO2S3oO1S3!#7a4VQ3!#7a30!uM%!#7a+W!uM'EQ1}!uM32fO1S3rO2S3sO1S3tfG!uM51}O2S3u!uM8EO2Q3u!uM$v!uM,1}O1S3w!uM9EO1S3xO2S3yO1S3z!uM4WQ3t!uM21}!uM%{!uM+X!uM'DQ1{!uM3!#6t$|O2S3!tX$~fH!uM6{O2S40!uM8DO2Q40O3eS41!uM-{O1S42!uM9DO1S43O2S44O1S45!uM4XQ3~!uM3{!uM$46!uM+Y!uM'CQ1y!uM4OO1S47O2S48O1S49fI!uM6yO2S4:!uM8CO2Q4:!uM$;!uM-yO1S4<!uM9CO1S4=O2S4>O1S4?!uM4YQ49!uM3y!uM%@!uM+Z!uM'BQ1w!|j4!uC$AO2S4BO1S4CfJ!uM6wO2S4D!uM8BO2Q4D!uM$E!uM-wO1S4F!uM9!t7$GO2S4HO1S4I!uM4ZQ4C!uM3w!uM%J!uM+[!uM'AQ1u!wt42O1S4KO2S4LO1S4MfK!uM6uO2S4N!uM8AO2Q4N!uM$O!uM-uO1S4P!uM9AO1S4QO2S4RO1S4S!uM4[Q4M!uM3u!uM%TO3g02MkS4UQ1;g02NIS4!#\0%Q1!s{$Wg02OgS4XQ12Q31O1S4Yg02POS4ZQ4YQ2Pg02Q2S4[!s4%O2O3S4\O2S4]O2!t|$Vg01J[S4^!ud$;O1S4_Q1;O2S4`g01K;S4aQ!s9$Q1<Q2!s2$!u1%]f0!u0+!tn$QeS4bQ1:g02RNS4c!s1&lS4df0O1O4S4eO2S4fQ1_i201xi212bsn10112000021012100Q4WO4Q!tF+!t-$Q!#TO'2S4g!sH$S4hO3i221bpB0122S4iQ!vJ$!vB'!wM$4]O2O2Q4ig02SlS4jQ1MQ1PQ2PO3!xS$0!sO$MQ1N!#~Y$2S4kQ2Q!wD$TOS4lQ10Q4kQ10Q2VQ4`Q!v/;^!#`l%0O2S4m!v:%!uc$!uX<!u6$31z!u6$3Q4U!y/$e!s+$!t99f0!sy@S4n!s|&41o!s|$4!v1&!v]'!xc%!t&0!v~$!u+%o!sl&p!sl$!vu%Q2S!sU$h!{{%!s1$!sE$eQ!x]$Q!xX$Q4dg02TkS4q!wq,1O1O4g02V>S4r!s=/6!yZ'!wq&4kO2S4s!vR%!~&%]!~&'!#Rb%Q4sfMQ2X!}0&1hO2S4t!|[$Y!~I$[O3eg02WVS4u!uM$_Q4sg02X2S4vQ4kQ2^g02YPS4w!x@&!s:$!}m$0!tP$Q4u!xT$^!sC$u!y1-J!yH$!y`%2^Q!y[,]O3O4O4O6!s-$<O6Q2Qf0O6i251HpB2125!zL-K!ub$WO2S4x!zW&g02YnS4y!zi+6g02[SS4z!sR%g02\8S4{Q4Y!s7$\O3O3S4|g02\cS4}Q4WQ4Y!s>%6!xH2g02^DS4~Q1If\Q4|!vE$aQ4e!xG$1S50O5!x_%51!x@&!sg%!s5$Q4`e!{k$_eS52!#j':nfm!$&L>2aES53fl!u@%bZS54!xs%g02d3S5!#`t%fkfjf!#fd+M@S56p,1L!}E$57!s?%!#jo&O2S58!|z&mO2S59fhfgfffefdfcfb!w7'c!#fd~!#fd$kQ1sO1!s$cS5!y5$!ui'!#Tr6!#O;&3[O1S5;!sj42S5<O2O2S5=!z-,!sw9!s%2kQ3@O1S5>O1S5?!t#5O2S5@!sz@kQ!#VM$!tW'AO2S5B!wL,5:Q5A!so%C!s<&5:O2S5D!#kS0!uZ%8!sq/E!sH-!#8J$5F!s[14!sQ'G!#3Q&!tM$H!t7'<O2S5Ifaf`f_f^OO!$1$+!#S96!tT+!s>56!v71S5!#`c'S5K!u&/L!#qr']!#qr&Q4ZQ12!#B7$5M!zU-!wR4!s53k!sA62O!tU/N!tf1O1S5O!s95PQ4[Q5MQ5!#>B$5Qg02eLS5Rg02f8S5Sg01A3S5T!ty&3?O1S5U!ty$4O1!sd$!s4$!t'$!si$VQ4Z!s;&1!#Vi'5W!sQ-N!sQ%Q4\O5S5X!sP$5O1S5YQ1Zg02fdS5ZQ1;Q!s+@g02gQ!#@%$5[!#:K%^O2Q5[!#?b&fdO2S5\!s8/iO2S5]!sm'!s]&Q5E!s^&S5^!sQ'Q!#4@&O2S5_!tM1!s^+@!s^+`!t/&hO2S5a!sO4I!sO+bO4O4Q4g!uM7!u='b!sT+c!sg'8O2S5d!s~4G!sP+e!uZ+kO2S5f!u$:C!sW+g!sU&fO2S5h!tQ3`!sN+iO4!u%$1_!wV=!s\'c!s\+j!t?'7O2S5k!tV4F!sP+l!w8,5!w8,m!u6:B!s^+n!tB&gO2S5o!tX3a!sN+p!u4$!se%4WO2S5q!u9>Q5=!s`+r!s9'9O2!sM4H!sM+s!w@+jO2S5t!s~:D!sW+u!sU&eO2S5v!u03_!sN+w!w@%O4!#4K7kQ!#3f0x!#3f4O7S5y!#L;&1Q5MO1S5zO1S5{Q2TQ5zQ5QO2S5|!#CI$5{g02h>S5}Q1IQ5LO2Q5|O3dQ2Sg01@SS5~g02i@S60O2S61!sZ$!s9$`S62Q5QO1Q60!sW%Q1<Q4^g02j`S63Q1!sX$4O1S65Q2TQ64Q4aQ!s?$Q5XQ5YO4O2S66!tW%65g02kLS67!s{&6O3dg02l=S68Q1I!uV'f]!#@L%50!#FG-g02maS69!tO%niS6:Q1>O2S6;!tD$:Q1>g02oRS6<g030;S6=Q5U!wL$Vf0!{M=!s+%wQ5v!#3Z$5tQ5^O4Q!~~,`Q5]Q!~B%S6>!x@&mO2S6?!sk1jQ5dQ!}k-lO2S6@!sD'gQ5oQ!zx%S6A!}3D!#5:%S6BQ5kQ!|`$!|O,nQ5aQ5cO4S6CO4S6DQ!{g3!{N'!#Aq$nO2O2Q!{<$!#3L+uQ5hQ!~i%S6EO4S6FO4O5!zW$!#Ei$5L!#<I&YO2S6GO3!zN'O5f^O4O2pB0120Q69g030kS6HQ5yO2g0322S6I!#K;%!#El$!xF,O5S6JQ4gQ4WQ4Wf0O7g033RS6K!u$$;Q69Q6HQ1Z!uI06>Q4gQ6AO4S6L!v[,6DQ4oQ6E!|b+!|C-^!$/w,2i261t!t~$6!tG%g034oS6M!tt&!ta2O5O;!#Mf%4V!s=$XQ4YQ!#Ss%hQ!#Sn%hO2O3S6NO2S6O!#Sn&!#PH?!#SQ&!#P=@!#Ro1!$$\&2S6P!#I=$6Q!#Ns&S6R!#Rj56O!xb$6R!#L0,h!#Re57!s|%SQ2iO3Q!#R`$6S!#R`D_Q!#RVG!tu+!#RQ'q!#RQ,n!sF,!#Qs';!#Qs3p!sL,!#QX&6Q!#QX'6Q!sE$!#QX2Q4q!vU,1O1O4Q4r!s8/6!#Ty0Q6SO2S6T!#QN-^!#QN&!#yb&6TfNQ2lQ!#QC/m!tK$!#Q>$pQ6TQ4vQ6SQ2oQ!#Q4$6S!s5&!#Q4$6S!#Q4+oQ6S!#Q46!}f%2o!x&-n!#Q44if0O6!#Q/24x!xi'!#Pw$!s3$6!~/&4WQ!#Pm'6NO3O3S6UQ!#Ph'!s9$!#Ph2!}u+6U!}u'!z@&V!w?&!wN&VQ6Q!#PW$Q!#PR<ofn!$;W=!~1&!~=$6F!~/>Q4ZQ!#H+>!#H51!#H+:gO1O1S6W!#Ga%6XO!#Gt26Y!s95Z!#H/%6Z!~[%[Q5RQ5SQ!#Gx$!#GM%6!#Gp-!sl$!sR$\!sI&!#Gc-!tE$2O3Q6NO5S6]Q5Y!#5S+!#5B-!#5e/BQ6P!#8f'6CO4Q5q!#5^-!#Lg5!v4-5JO1S6^O1S6_O1S6`O1S6a!u\+2S6b!#6E6S6cQ2SQ!#?R'6[O2S6d!#?R&Q!#?M%xO2Q6dO3dQ!#?8&Q62Q6[!#?3-!#>s4!up$!#>s$e!#>s&Q67!s^&e!su$!#>i/^!zR+!#3=/69Q!#>T,Q6<Q!#>J'6\!#>JDiQ5h!#>J%f!#>J5t!#>J'f!#Ii26B!#>@'!#>Z+g!#=B+g!s^%h!#>9B!#?q$S6i!#>98]Q5jO4S6j!xb%!sd0!#>60o!#>6+!#?o+u!#?o-kO4!#>32xQ!#>$1_!#>$/Q6HQ6cO2Q!#=v1!wS,O5S6lQ6P!#<;+Q!#=q:!v&;6i!{D0!ue$mQ4oQ!u#%!t}$!z`-_!#>#-!#=z-Q!#=u+!t`1!#=u@v!#=u&v!}l%nO2S6o!#=uF_!#=uW9!#=u+p!#6[%q!#=u+r!#=u6!xI%6r!#8q,v!#=u43!#|Y$6sQ2w!#=u+s!#=uD`!#=uIq!#=u130!#=u0q!#=u29!#=u6q!#=u2q!#=u+q!sE$!#=u79!#=u39!#=u3_!#=u&sO2S6t!#=u-_!#=u&!$5p&6tfOQ2z!#=u0{!#=u,~Q6tQ4vQ6sQ2}!#=u&s!s5&!#=u%s!#=u+}Q6s!#=u6|!#=u$}!x&-|!#=u4w!#=u:o!#=u-o!#=u:n!#=u$u!#=u,n!#=u<^Q6u!#=u1v!w?&!wN&vQ6q!#=uCpfo!#=uD!~R-6mQ5q!~3$S6w!~6>!#>-B!#=t1!#>-:u!#=]-xO!#=p3y!s95z!#>'&z!~i%{!#>'53[!#>'/y!#>'&|!#>'6x!#>'&nO5S6}!#>'/!v3&!#9O66p!#9O'!#9>$Q1_Q!vR+!#VG4!#=c0~!#6%6S70!#=c0{O2S71!#=c16bO2Q71!#=c3{!#=cA}!#=c&72!#=c/{O1Q72!#=c4_!z@+!#3'/!#=c>|!#=cDpQ5o!#=c$6@!#=c5f!#=c&73!w:4i!#T}1nO2S74!sJ'g!#<v'75O!#_2D!#?9%S76!#:w-!sE&nQ5tQ6B!tW%7!#=jApO2O2S78!#=m%!#?N'u!#?N'79O4S7:O4S7;!#=s16b!#=s2`!#=s370!#=s4!wc,O5S7<Q6p!#=sE!s+%!vx8!{4'74Q!v]%S7=!v`,77Q4oQ7:!#>%+!z~,`!#>%D!tn2!#>%?35!#>%%35!}j$7>O2S7?!#>%F`!#>%W!$W6&2S7@!#6g$7A!#>%'7B!#>%57?O2O2Q7B!#8}+35!#Tx5!$D0$7CQ36!#>%'7C!#>%Da!#>%H!tu+!#>%'>!#>%/!sF+!#>%'7!#>%5!uc,!#>%%7A!#>%'7A!sE$!#>%77!#>%37!#>%3`!vU&7CO2S7D!#>%-`!#>%&!$Iz&7DfPQ39!#>%/3:!#>%+3=Q7DQ4vQ7CQ3<!#>%%7C!s5&!#>%$7C!#>%'3<Q7C!#>%53;!x&$3<!x&-;!#>%336!#>%9!xi&!#>%$!s3$!#>%67>O3O3S7E!#>%+!s9$!#>%9_Q7E!#>%07F!w?&!wN&FQ7A!#>%Cqfp!#>%C!~3%7;!}}>!#TxE!#=a-!#=p934O1S7GO1S7!$Y]%S7!$YS47!$YS47K!#=v%7K!~^%L!#=v6\!#=v-!sl$!sR$M!#=v5!tE$2O3Q7>O5S7N!#=v/!#5;1!#nt:7@!#8{%OQ!#86,79O4!#U4>kQ6`O1S7P!uU+2S7Q!#676S7R!#>7/7LO2S7S!#>72~O2Q7S!#>727L!#>7@!ui$!#>7$T!#>7-!s^$7T!#>74`!zN+!#39/!#>7=7M!#>7DcQ5a!#>7%?Q5^O4S7U!#>:/6@Q!#w_876!#:='!#>7$oO2S7V!sJ'g!#=C-!|L$X!#>:B!#?h$S7Y!#>:8fQ6!#kL$7Z!#>:Aq!#>:$[!y&%!#?s+u!#?s+\!y;%!#>40~!#>42a!#>44R!#>44!w`,O5S7]Q7@!#>4E!v,/7ZQ4o!v{1OQ!u5-7\O4S7^!{<+!zm-a!#=~E!t`1!#=~@C!#=~&C!}r%_O2S7`!#=~Fa!#=~W!#{>+7a!#6d%b!#=~+c!#=~6`!#=~$c!#8z,C!#U%5O!s|%dQ3D!#=~+d!#=~Db!#=~Ib!#=~2L!#=~0b!#=~25!#=~6b!#=~2b!#=~+b!sE$!#=~75!#=~35!#=~3a!#=~&dO2S7e!#=~-a!#=~&!$^3&7efQQ3G!#=~0H!#=~,KQ7eQ4vQ7dQ3J!#=~&d!s5&!#=~%d!#=~+JQ7d!#=~6I!#=~$J!x&-I!#=~4D!#=~:`!#=~-`!#=~:_!#=~$f!#=~,_!#=~<`Q7f!#=~1g!w?&!wN&gQ7b!#=~Crfq!#=~D!~R15qQ7^O4S7h!~6>!#U%E!#>7F!$q~,S7iO!#=v3j!s95k!#>1&k!~i%l!#>155;!#>1/j!#>1&m!#>16i!#>1&_O5S7n!#U%5!v9&!#9x-!#8l&7!#:E$S7o!#:107W!#Pc$!vc+!#U:4!#>%0p!#6:6S7q!#>%0lO2S7r!#>%17QO2Q7r!#>%3l!#>%An!#>%'s!#>%/lO1Q7s!#>%4a!zQ+!#3</!#>%>m!#>%DjQ5]!#>%$74!#>%%t!#>%0?!#>%:Y!#>%1pO2S7u!sJ'g!#=2-v!#U:D!x8'w!#=~&S7x!#>%/6@Q76!su%y!#>%27O!#>%/r!#l%+!#?b+u!#?b-zO4S7{!#>%17Q!#>%2b!#>%4q!#>%4!w`,O5S7|Q7a!#U7K!u5&!w9-7o!w917vO4S7}!#3&,yQ4oQ7z!#>7+!z{,b!#>7E!tn1!#>7@Q!#>7&Q!}x%~O2S80!#>7Fb!#>7W!%-#&2S81!#6u$82!#>7'83!#>7580!xZ$83!#93,Q!#>753!s|%4Q3R!#>7'84!#>7Dc!#>7H!tu+!#>7'Z!#>7/!sF+!#>7'3!#>75!uc,!#>7%82!#>7'82!sE$!#>773!#>733!#>73!$Nm&84O2S85!#>7-b!#>7&!$rK&85fRQ3U!#>70V!#>7,YQ85Q4vQ84Q3X!#>7%84!s5&!#>7$84!#>7+XQ84!#>76W!#>7$X!x&-W!#>74R!#>79!xi&!#>7$!s3$!#>77~O3O3S86!#>7,~!#>7<aQ86!#>7087!w?&!wN&7Q82!#>7Csfr!#>7D!~3$7{!}}>!$'1Hk!#=~BPO1O1S8!$OY%S89!#=n38:!s95;!#>%%8;!~[$8<!#U46N!#>%-!sl$!sR$=!#>%5!tE$2O3Q7~O5S8>!#U40}!#8o2!#8M/!#8u&81!#8u$8?!#8^+Q5q!#5e-!#U45!#U7$_O1S8@O1S8!%4A+2S8B!#6<6S8C!#>9/8<O2S8D!#>92pO2Q8D!#>928<!#>9@!uq$O!}>$E!#>9-!s^$8E!#>94b!zS+!#3>/!#>9=8=!#>9C6BQ5t!#>9%V!#lM17oQ74!#lM&8F!#>93w!#>9&S8G!#><%qO2S8H!sM'g!we,O4S8I!#><B!#?j$S8J!#><'8K!#><0?Q7Y!x\'!tZ0!#>90s!#>9,!#?r'u!#?r,8LO!#U927p!#>62c!#>638C!#>64!w],O5S8MQ81!#>6E!v&5!u`/8?!u`,S8NQ4oQ!u#%!t}$!zj-c!#>$D!t`2!#>$@^!#>$&^!}w%OO2S8P!#>$Fc!#>$W1!#>$+Q!#6f%R!#>$+S!#>$6P!#>$$S!#8|,^!#>$42f!s|%TQ3_!#>$+T!#>$Dd!#>$IR!#>$2g!#>$0R!#>$21!#>$6R!#>$2R!#>$+R!sE$!#>$71!#>$31!#>$3c!#>$&TO2S8U!#>$-c!#>$&!%-^&8UfSQ3b!#>$0c!#>$,fQ8UQ4vQ8TQ3e!#>$&T!s5&!#>$%T!#>$+eQ8T!#>$6d!#>$$e!x&-d!#>$4_!#>$:P!#>$-P!#>$98O!#>$$V!#>$+!s9$!#>$9bQ8V!#>$1W!w?&!wN&WQ8R!#>$Ctfs!#>$C!~R/8NQ5q!~3$S8X!~6>!$'<H!#>9C]!#=h-!$B-48Z!s95[!#>6&[!~i%\!$BA6kQ3MO1!#>;/Z!#>;&]!#>;6!$Bd%Q8OO5S8^!#U>5!#9^-8GQ!#9C+!#8t&8Q!#8t%_!#9T-Q1_Q!vh+!#U>4!#>'0`!#6?6S8a!#>'0\O2S8b!#>'18BO2Q8b!#>'3\!#>'A^!#>''c!#>'/\O1Q8c!#>'4c!zV+!#3A/!#>'>]!#>'DiQ5f!#>'%u!#>'5V!#>''d!#>'28J!#>'+e!#>'%rO2S8!$Ws'g!#:R+!#U>D!#?Y$S8g!#l>48?Q74Q7w!tW%h!#>$At!#>$'S8i!yD-u!#V$,8jO4S8k!#>-18B!#>-2d!#>-4a!#>-4!w`,O5S8lQ8Q!#U>K!vu/8eQ!vZ+8_!vZ/S8m!#3/,hQ4oQ8j!#><+!z{,d!#><E!tn1!#><@!$YI&3!$YI$8nO2S8!$BRGd!#><V!%\w'2S8!$BR%8!$BR+8!$BR68!$<g$8!$BR,3!$YI69!s|%sQ3!$YI+8!$BREe!#><I!$BR3!$YI08!$BR2!ua'Q!#></!$BR28!$BR+8q!sE$!#><6!%`N+!#><&!s8-!#><&d!#><&sO2S8!$BR/d!#><&!%C0&8tfTQ3!$YI03!$YI,3pQ8tQ4vQ8sQ3!$YI&8s!s5&!#><%!$BR+3oQ8!$BR63!$YI$3!$YI,3!$YI43!$YI:8!$BR-8!$BR:8!$BR$8!$BR,8!$BR=cQ8!$BR18v!w?&!wN&vQ8!$BRDuft!#><D!~3$8k!}}>!$'OH!#>':m!#=N$w!#=a4!$BE48y!#=t&y!~I%z!#U+6A!#=o/!$Al%S8{!#=o6w!#=o&nO5S8|!#=o/!#4~1!#7w'!#7W/!#8i&8p!#8i%}!#=u-!$':>!#T|$~!uU+2S90!#5z6S91!#=w0zO2S92!#=w2`O2Q92!#=w3z!#=wA|!#=w&93!#=w/zO1Q93!#=w4d!z9+!~|0!#=w>{!#=wC76Q6!$-x%94!v{$!#=z3uQ5bO4S95!#l:48g!#l:1sO2S96!#:C+!#=-+97O4S98!#=}B!#?S$S99!#=}8VQ8J!su%:!#=}Au!#=}+9;!#<#+5u!#<#-!#=w2`!#=w2e!#=w391!#=w4!w`,O5S9<Q8!$BHF!v&/9:!$':+!t|/8}!#U,,9=!{<+!zm-e!#=iD!t`2!#=i@r!#=i&r!}r$9>O2S9!$B:Ge!#=iW!%s~&2S9!$B:%9!$B:+9!$B:69!$<O$9!$B:-r!#l%5]!s|%CQ3s!#=i'9!$B:Ef!#=iH9!$B:3{!#=i/9!$B:2!ua'!vh-p!sL,!#=i&9!$B:+9A!sE$!#=i7|!#=i3|!#=i3e!vU&9CO2S9!$B:/e!#=i&!%WL&9DfUQ3v!#=i0w!#=i,zQ9DQ4vQ9CQ3y!#=i%9C!s5&!#=i$9!$B:,yQ9!$B:7x!#=i$y!x&-x!#=i4s!#=i99!$B:-9!$B::9!$B:$9!$B:,9!$B:=dQ9!$B:19F!w?&!wN&FQ9!$B:Dvfu!#=iC!~R25qQ9=O4S9G!~6>!$':H!#=z9!$p5$S9!%tv49!$BI49J!#=z%9J!~Z%K!$''6>!#=z-9!$Ap%S9L!#=z5!tE$2O3Q9>O5S9M!$'';!v0&4!#=t,[Q9!#:6&N!#:0$!#9w&97!#P<$!vT+!#Tk5!#=r/O!#6'6S9P!#=r/9KO2S9Q!#=r190O2Q9Q!#=r29K!#=r@!ua$!#=r$R!#=r-!s^$9R!#=r4e!zB+!#3,/!#=r=9L!#=rDYQ6?!vb&SQ8f!#=r48H!#=r%T!#=r499!#=r1tO2S9U!#:8&_!#<{-V!#TnC!#?K'W!#=o8uQ8gO4S9XO4S9Y!#=rAv!#ks+!#?S+}!#?S-ZO4S9[!#=u190!#=u2f!#=u4P!#=u4!wc,O5S9\Q9@!#TnK!vo0!wJ$!{4+!w9&9VO4S9]!~v-YQ4oQ9Z!#>'+!z~,f!#>'E!tn1!#>'@|!#>'&|!}{%^O2S9_!#>'Ff!#>'Wz!#>'+`!#6i%a!#>'+b!#>'6_!#>'$b!#9#,|!#>'5P!s|%cQ3}!#>'+c!#>'Dg!#>'Ia!#>'146!#>'0a!#>'2z!#>'6a!#>'2a!#>'+a!sE$!#>'7z!#>'3z!#>'3f!#>'&cO2S9d!#>'-f!#>'&!%l&&9dfVQ41!#>'/42!#>'+45Q9dQ4vQ9cQ44!#>'&c!s5&!#>'%c!#>''44!s@$!#>'343!#=D$4!x&,43!#>'4}!#>':_!#>'-_!#>':^!#>'$e!#>',^!#>'<eQ9e!#>'1f!w?&!wN&fQ9a!#>'Cwfv!#>'D!~3$9[!}}>!$'-H!#=o-!#=r,!$Y+$S9g!#=_4!&5u3S9i!#=r&i!~I%j!#=r24K!#=O,h!#=m&k!#=m6g!#=m&^O5S9l!#=m/!#4y-!#5T/!#8G$!#8^&9`!#8^%m!#8X$9X!#}9$!#5N,!#Ti5!#@e'^O1S9nO1S9oO1S9p!u`+2S9q!#6,6S9r!#>,0jO2S9s!#>,2OO2Q9s!#>,3j!#>,Al!#>,'t!#>,/jO1Q9t!#>,4f!zD+!#3//!#>,>k!#>,DwQ74!#kr$96!#9^'!sB&oQ8!$pF'9u!#>&3W!#>&1uO2S9!%LA&8_!#=6+!#<N%x!#>,B!#?^&y!#>,78HQ99O4S9z!$&wCw!#>&,!#?c'}!#?c-{!#Tv39O!#>#2g!#>#4r!#>#4!w],O5S9|Q9`!#TvF!v&:!uq%!{F+zO4S9}Q4oQ!u#%!~r%!zj,g!#=qE!t`1!#=q?47!#=q%47!~#%~O2S:!$AyGg!#=qW!&JV&2S:!$Ay%:!$Ay+:!$Ay6:!$<6$:!$Ay,47!#=q5B!s|%4Q48!#=q':!$AyEh!#=qH:!$Ay24@!#=q/:!$Ay2!ua'!vh-p!sL,!#=q&:2!#=q':2!sE$!#=q7x!#=q3x!#=q3g!vU&:4O2S:!$Ay/gQ!&$N1:5fWQ4;!#=q0<!#=q,?Q:5Q4vQ:4Q4>!#=q%:4!s5&!#=q$:!$Ay+4>!s@$!#=q4=!#=2$>!x&-=!#=q348!#=q9:!$Ay-:!$Ay:9!$Ay$:!$Ay,9!$Ay=fQ:!$Ay1:7!w?&!wN&7Q:!$AyDxfw!#=qD!~R-9}Q5q!~3$S:8!~6>!$&wH!#>&9!$Az$S:!$Ax4:!$Ax4:!$Ax&:!$Ax$:<!$&h9!sU$!#=n+:!$A}&:!$A}6:!$A}&9~O5S:>!#T{5!#9O;!#8e&:!$A}%:?O4Q9vQ!#9E$Q1_Q!vY+!#T{4!#=t/:@!#606S:A!#=t/:<O2S:B!#=t2qO2Q:B!#=t2:!$AmA:!$Am':C!#=t-!s^$:C!#=t4g!zG+!#32/!#=t=:!$AmD8JQ7V!#=t%U!#=t496!#=t&:D!wK4y!#=t1vO2S:E!t#'_!#<}':FO!$&hD!#?J%S:G!#:~-!sr&?Q8fQ9W!tW%H!#=qAxO2O2S:I!#=t%!#?U'}!#?U':JO4S:KO4S:L!#=z2q!#=z2h!#=z3:A!#=z4!wc,O5S:MQ:1!#T{K!vx;!{4$:EQ!v]%S:N!v`,:HQ4oQ:K!#>0'!z~-h!#>0D!tn2!#>0@A!#>0&A!}{%OO2S:!$B%Gh!#>0Wv!#>0+!$B%%:!$B%+:!$B%6:!$<>$:!$B%,4A!#>05!&F^$:TQ4B!#>0+!$B%Ei!#>0I!$B%24J!#>00!$B%2!ua'Q!#>0/!$B%2:!$B%+:R!sE$!#>07v!#>03v!#>03h!#>0&TO2S:!$B%/hQ!&=11:UfXQ4E!#>00F!#>0,IQ:UQ4vQ:TQ4H!#>0&T!s5&!#>0%!$B%+4H!s@$!#>04G!#=I$H!x&-G!#>04B!#>0:!$B%-:!$B%::!$B%$:!$B%,:!$B%=gQ:!$B%1:W!w?&!wN&WQ:!$B%Dyfx!#>0C!~3%:L!}}>!$&kH!#=w91lO1S:XO1S:!$Ad4:!$Ad4:!$Ad&:!$Ad$:!$Ad62t!#=u/!$A_&:!$A_6:!$A_&:OO5S:!$A_0!#5%1!#7}4:I!#8o+:!$Ae%:_!#7|$:JO!$&nA9oO1S:`!uU+2S:a!#5}6S:b!#=}0\O2S:c!#=}1:@O2Q:c!#=}3!$AgA:!$Ag':d!#=}/\O1Q:d!#=}4h!z<+!#3#/!#=}>!$AgD8gQ7u!#=}%vQ9NO4S:e!#>$0U!$p#9:G!#:''!#=}$wO2S:!$>0,!#=1,gO4S:!%]&B!#?V%S:i!#>$796Q9y!su%j!#>$Ay!#>$$k!#>$$!#?a+}!#?a+lO!$&n4:@!#=z2i!#=z4b!#=z4!w`,O5S:mQ:!$AgF!v,/:j!%/&5:kQ!{9$:EQ:lO4S:n!#=l+!zm,i!#=lE!t`1!#=l@K!#=l&!%:J$:oO2S:p!#=lFi!#=lWt!#=l+q!#6R%r!#=l+s!#=l6p!#=l$s!#8h,K!$Xo5!&K~$:tQ4L!#=l+t!#=lDj!#=lIr!#=l2T!#=l0r!#=l2t!#=l6r!#=l2r!#=l+r!sE$!#=l7t!#=l3t!#=l3!'#C&:tO2S:u!#=l-iQ!&QP1:ufYQ4O!#=l0P!#=l,SQ:uQ4vQ:tQ4R!#=l&t!s5&!#=l%t!#=l+R!s@$!#=l4Q!#=,$!%y$,4Q!#=l4L!#=l:p!#=l-p!#=l:o!#=l$v!#=l,o!#=l<hQ:v!#=l1w!w?&!wN&wQ:r!#=lCzfy!#=lD!~R15qQ:nO4S:x!~6>!$&nH!#kz:G!#=T$!%\c4:z!s95{!#=z&{!~Z%|!#Tv82sO!#Tv0z!#>#&}!#>#6!%]A%Q:oO5S:~!$&s;!#9n5!#8h&:q!#8h$;0!#:#&:g!#Tv%x!#Tv;!#=w/;1!#606S;2!#=w0|O2S;3!#=w2aO2Q;3!#=w3|!#=wA~!#=w&;4!#=w/|O1Q;4!#=w4i!zG+!#32/!#=w>}!#=wC99Q8H!#=w$:E!#=w$;5!w/1v!#=w:i!#=w1xO2S;!$Ad,!#=$+;7!#TvD!#?M$S;8!#=t8UQ:G!sr%9!#=tAz!#8N$_O4Q!#?U+}!#?U,;:O4S;!%]-2:a!#=t2j!#=t3;2!#=t4!w],O5S;<Q:q!#TpK!s+%!w65!{-,;7O4S;!%Nq,;9Q4oQ;!%]-+!zx-j!#>&D!tn2!#>&?1j!'9\$;>!#>2%;>!}}$;?O2S;@!#>2'1;f0Q!'Y`'!#=2&;A!#=25;@!wb$;A!#8-+;>!#=20g00>_S;BO2S;C!s]'>O2S;!%EA+;!$A,&1;Q4m!tJ33S;E!tJ$0Q1MQ!s2&;!sL+Q;!&~t$!s8,!}4%!sI/!sx,!$?[&1MO2g036OS;F!sE,1O6Q;Cg0380S;GQ1M!s8%!%BB:!uu&!#:>$!s3$6g038Qg0399S;H!#:E/;?O3O3S;Ig039e!#:G%!s;$6!t}&;I!u$-;!#9u@{fz!#9uC!y~%;;!yp>!#9d9k!#9g03!s%7kQ1nO1O1S;!%XQ4;!'2~4;L!#9d%;L!z4%Mg03;EQ;H!#9;5!sf$2O3!sA7!%Xy%Q;?O4S;!%X[0!|h2!#3L%!'ak+;O!|y/!#P;5!#P>$n!u202S;P!}J7!#9A/;MO2S;!$=62;1O2Q;!$=63;M!#9A@;!%X>';!$=6/!s^$;!$=6$!$7~K!s+%9WQ8!$jH%:f!#f^4:E!#4S,!#4{/8!#8c1yO2S;S!sD&8_!#7o+O4S;T!#8cA!#:9%S;U!#8c8vQ:!%$]$;V!#M85!#8c-{!#8c+!#:A+}!#:A-W!#6Q+!x,,k!#6Q5!},-f0O5!#6>+!&Ib'!#6D-;B!#6<&B!{-%X!tX$!#69&g03<1S;YQ1:f0g03<VS;ZQ1:g03=;O2S;[O3g03=`!&h^,S;\!#J4'!#5>%KQ1:!&n2-;]!#5x+!t'$Q4mQ!t#$!{+-4!|$$2S;^O3Q!sz+!#{b&!&kI1!so'f0Q!sV1!&sP&;\!#6F';\!sE$!#6:&;]O2Q;F!&jp01JQ;]!v3$Q;GQ;]!s;$!#<x$!vf,!#5b'X!#5b$_Q4}!sE-Y!s?%6!u_0;_Q;[O3S;`Q;\!#5nC|f{!#5nD!ze-;VQ;OQ!yC%S;a!yF<!#6#3!#6&,:!&=:1S;b!#5B&b!y:%cg03?9!#4|%!yX%!#H,%l!#5?/1!&^-2!xB&3!v7$S;d!#5D%!tw'\!{?7!#4F0cO2S;e!#4F2PO2Q;e!#4F3c!#4FAd!#4F'f!#4F/cO1Q;f!#4FWyQ96!#4F$;!$2t5:f!#4F:U!#4F1zO2S;!$t:'_!#3R+!#F$C!#5n%S;h!#4C7:EQ;8!sm$;O!sa0!#4@1|!#4@,!#5v'}!#5v-!#4=$f!$SK+l!#4<6`Q;\f0O5g03?eQ1Ifk!{%$!#Tp$fWf[Q10!~k$?g014=S;iO1Q2`Q;iO1g01G`!'v~$5IS;jQ10f2O2f1g01H>Q10!&uh$15gS;k!s5$g016Eg016iS;l!s8'7TS;mg0183S;nQ;ng018SS;og0193S;pQ!sQ&Q;mQ!sG$Q!sB%WS;q!tL%;LS;r!tw$!yD$sg01:eS;tg01>8!ya$!sD%!&f8%2S;ug01=US;v!sg%:BS;w!sO$>O2S;xQ!s4%1jQ1mO1S;yO2O3O3!uD$;oS;zO7Q1^Q;nO1Q!to9Q!tj$Q;sQ;tQ!t5$Q;u!s}'PO2S;{O3O4Q;zO7O8g01??!sm,oO2S;|g01?af0f!#PT$~Q5!%nL%5~g01ASf!w3$Q5TO3dg01B?!t2$Bf1O3O4S;}i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!y/$:i2;4__x!y=%;!xr&1bf0Q1cf1Q1JQ;>Q!v5$2O2Q1b!s:$f2!uQ$O2!'~i$pB112:!s+$;f0Q1M!yp$fMO3i2<7__arith!tK$<O8!'em%!z<'!','%g03ABQ2@!#AP$O4g03B^!#If&M!sM+!'Ry;!'^s5;~O1S<0O2S<1O3S<2!su,;DO3g03CI!{Z'V!wV%10f0!#O/%!s9,!yO$3Cn!s9%f1f0O3O1i2=1y!sR$=!sX&1MQ1M!#]Z%1MO2Q<1Q;Dg03DL!vu'!s%/J!t</!s1:J!tn'S!tS%E2!t^+EUQ1J!t[$2O4O2i2>1m!s]$>i2?1n!s1$!'mH$Q!tb'QO2Q<0Q;>g03F9Q2Y!t\,2\!v{$!tT82Y!sg&2\f0O1!#RI';~Q;!$6:&;>O2O<OBO<!sO$?Q!#3D-Q!#37$1O2Q!~|&!|YCg03F^!|['!s+%sQ;{O3Q;x!|[+Q;|Q;}!{[%!{O%!{F%!{>%Q!xE'f!vf%Jf!}E%!#QT%!zq%!zk$O1!zY&4Q<!#A_&<!xg%!zh$n!{4%0O4!t$$3f1Q1Mf0O6!sF&m!{0&M!zt$GE!#?%9p+01@f~!#?+=!#:sC:iQ9!&f:%;g!#:s4;S!#:s9!#:1'!#;Y%S<3!#;+1|O2S<!%wJ&8_Q:fQ;U!#;+G9U!sy&5!#;+7;6Q;h!#;+E~O2S<6!#;/&!tc%{O2S<7!sr'}!#;x+!#HP+!#@7+n!#_u,<8g03H^S<9!t/$;g03I8S<:!s4%Q!s/~!s/8>!s%$?Q2V!#@IG!vy+!u|%!v8$;!w'&<!s;%p+01EO2S<=!x|%!s;+JO2S<>!y15!sG+IO2S<?!y>C!sU+CO2S<!$cJ%<A!yK1p+01L!&sa'8_!s<,GO2S<B!su6AO2S<C!su&D!yvH!sb+DO2S<E!uf%!z$7!sO+HO2S<F!sh6BO2S<G!tL&H!zSEp+01NO2S<I!zV0p+01KO2S<J!tK'}!s?,FO2S<K!tK6@O2S<L!tK&M!{+;}!#H=,1ZQ53!#Mu,!#Za&!&}p&!&yg'!+'A$!&[^+!&E&'<I!+6\0!&-3+!%o9'!%X/'!%A3+!%&C'!$kX'!$TZ'!$=m'!#~w'!#h/%f4f3f2f1!',`%!uH-0!#Eb,3!'|=&eQ4^!#9p$O2S<NQ4a!s4%!#6H+Q1eQ!s?-g00KFS<O!'0t&JQ!s2+2hO2!sV4!'1G,!'2O=!#oW&!'2?7!tQ6OlS<P!tQ-Pp!'3O;o!#?m'<Q!s,%R!sz9RXS<S!sz-!s2&g00SnQ5WQ1jQ!sh$2S<T!sh9UaS<U!sh-!s2'!sV;XMS<V!sV-!s2'!tp;`4S<W!sV-!s2'2\Q1G!vI&2?Q<N!'rs4S<Xp,2mef0O3S<Y!+#@1!s;$Z!s;$WQ1If!x{$[!+,k+!x}-S<\!s>$@f0!#<:&O!ye&a!s9&,3inpO3S<]Q1A!s:'!#<T$Q1B!sX%1O!+<j1i2@2m'pB012@O2i2A2t6!s4$AO2i2B2t5!s4$BO2i2C2t!#>@$CO2i2D2t!#W~$DO2i2E2a7!s4$EO2i2F2a!sl%FO2i2G2a!sl%GO2i2H2a!sl%HO2i2I2a!sl%IO2i2J2a!#B;$JO2i2K2a!#Hr$KO2i2L2t!sB%LO2i2M2t!sB%MO2i2N2t!#C3$Nf|Q!#;;&!#;,~!#;,u}O2S<^!#5v%_Q!#88&<?!#:k4<F!#:^9<H!#:@'!#7C+_Q<KQ!#6p&!#9c8<A!#9H7<BQ!#:C$!#8uDMO2S<`!#8u&<>!sk'}Q<=Q<<!#8=:|!#8=Vp+01K!#8@:`!#8@~!#8@Y!~W%!~H%!~>%!~+5N!sQ&!}s<N!}s5!}m'!}g'!}a'!}['!}U'!}O'!}I'!}C'!}='!}7'!}1'!}''!|}'!|w%f{!|i~!|i9!|`[<!$Qb%<aQ!#CC%Q<F!|V6B!|V;D!|V,!{1+_!{1/!|V:H!|V9!}6'!|VELO2S<b!|V+!&[8&8}Q<EQ<_!|V;{!|V[Jp+01I!|Y9b!|Y~!|Y~1M!|YCM!|Y~!|Y@fz!|Q~!|Q0!|H\7!|H&cQ!#JH%Q<B!|H6K!|H;M!|H,!z{+_!z{/!|H:D!|H9!}$'!|HEKO2S<d!|H+!#Ln&8}Q<@Q<a!|H;z!|H[Ip+01Hp+01G!|K7d!|K~!|K~1L!|KCL!|K~!|K8fy!|C~!|:_;g!|:&eQ!#U&%Q<K!|:6=!|:;<!|:,!zm+_!zm/!|::M!|:9!|r'!|:EJO2S<f!|:+!#WP&8}Q<GQ<c!|:;y!|:[!|5%p+01F!|:7fp+01E!|=~!|=}K!|=CK!|=~!|=0fx!|5y!|+\S!|+&gQ!#[=%Q<=!|+6!$/G:<_!|+,!z_+_!z_/!|+:<!|+9!|d'!|+EIO2S<h!|++!#]c&8}Q<CQ<e!|+;x!|+[!|#%!{j$!|+7hp+01Dp+01C!|/~!|/{J!|/CJ!|/~!|/$fw!|#p!{v\!#n9&iQ!#iD%Q<E!{v6@!{v;a!{v,!zQ+_!zQ/!{v:_!{v9!|V'!{vEHO2S<j!{v+=!sk'}Q<LQ<g!{v;w!{v[!{q%!{\$!{v7j!{q$p+0!yV%A!{y~!{yyI!{yCI!{y{fv!{qg!{h[:!$2-%<kQ!#^#%Q<@!{h6G!{h;c!{h,!zC+_!zC/!{h:a!{h9!|H'!{hEGO2S<l!{h+!$i>,<;Q<i!{h;v!{h[E!#8A+!{h7l!{c,p!#|C$!{h~!{hwH!{hCH!{hsfu!{`^!{W\!#fB$S<m!#]$&Q<G!{W6C!{W;e!{W,!%1,,!z2-!{W:c!{W9!|7'!{WEFO2S<n!{W+!'Ov&8}Q<^Q<k!{W;u!{W[D!#7z+!{W7n!{R0}f|!{T~!{TuG!{TCG!{Tkft!{LU!{C[!$0W%S<o!#[{&Q<C!{C6L!{C;g!{C,!yv+_!yv/!{C:e!{C9!{{'!{CEEO2S<p!{C+G!sk'}Q<4Q<m!{C;t!{C[!#@:,!{C7p!{>/{fz!{@~!{@sF!{@CF!{@cfs!{8L!{/R<5!#Z_&Q<L!zv6;!zv;!$kT+!yQ,_!yQ/!zv:g!zv9!{V'!zvEDO2S<q!zv+C!zv-7Q<o!zv;s!zv[!#?H,!zv7q!zq-yfx!zs~!zsqE!zsCE!zs[fr!zkC!zbS3!#Y=&Q<;!zb6^!zb;k!zb,C!zb-!y=,!zb:!%1h8!{B+!zbECO2S<r!zb+L!zb,;gQ<5!zb;r!zb[!#>S&!z_7r!z]/fw!z_~v!z_pD!z_CD!z_Sfq!zW:!zNR;h!#Wm&Q<^!zN64!zN;m!zN,!y%+_!y%/!zN:k!zN9!{-'!zNEBO2S<s!zN+;!zN-SQ<3!zN;q!zN[@f~f}!zK7s!zI/fv!zK~uft!zKnC!zKCC!zKKfp!zC1!z:SU!#V?&Q<4!z:67!z:;o!z:,;!z:-!xm,!z::m!$NN8!zr'!z:EAO2S<t!z:+^!z:-!$O;&!z:7p!z:W!#<z$!z77t!z5/fu!z7~tfsfr!z7lB!z7CB!z7Cfo!z/$!y~S8!#Tf&Q<7!$Uz5g!y~;5!y~,^!y~-!xY,!y~:o!y~9!z^'!y~E@O2S<u!y~+!$W+'}!$W+-!y~5o!y~X}f|f{!y~7u!y|/ft!y~~sfrfqfp!y~jA!y~CA!y~;fng00o?S<v!yr&<8!vgN|f{fz!vg76!ve/fs!vg~!ve$fo!vg5!$[R/w!v?%1TQ!$KS&nO3S<x!s;$!$KS+!s;$y!s;$WQ1IfnO2S<z!s6$!$a<,!$KS%{!wL&n!wL'@O3S<|!s<$a!s<&!$KV'}Q1A!s:'!w`0@O1O4S<~O2S=0O2S=1O2S=2O2S=3O2S=4O2Q2S!w`$wO2Q<vQ<xQ=4fV!s1$yQ=3fR!s1$zQ=2fQ!s1${Q=1f0!s1$|Q=0fj!s1$}Q<~fPff!|Z'!s$G!$cJUQ<8O;eO4i2O3STKpB212O!%4N$i2P2FR!s2$POBi2Q3sfE!s5$QOB!s-~!s-6!,Q:=mfl!$ev@!,Q:5kfjfi!%cA&flO2!+eK-!+_H&f]!,Q:%!+^F,\!~M/ei2R3RD3!tq$Ri2S3RD4!s3$Si2T3RD5!s3$Ti2U3RD!%8C$Ui2V3RD!$is$Vi2W3RD!$iz$Wi2X3RD9!s3$Xi2Y4RD10!s4$Yi2Z4RD1!$ik$Zi2[4RD12!s4$[i2\4RD1!tT%\i2]4RD1!tU%]i2^4RD1!tV%^i2_4LOs!$sh$_i2`3DIN!s3$`!v~>^f]!v~T\f[fZfY!v~&]O2!,UJ$!,U@2!,U:4M!v~2a2MIpB012ai2b2WM!s2$b!$pQ$n20010000!%Sb%000!$SX$5i2c2MU!s2$c!sRC!s+$O!sLHP!sL+1!tF;d2_H!s2$d!sREe4DOUT!s4$e!sTEf2DR!s2$f!sRC!#8x$i2g3y3!$Vo$gi2h3y3!sF%hi2i3y!$q%%ii2j3y28!s3$ji2k3y1!$Xc$ki2l3y1!$Xb$li2m3y1!t%%mi2n3y1!$X`$ni2o3y1!$X_$oi2p3y1!#:J$pi2q3y1!tP%qi2r2y!t$%ri2s2y!t#%si2t2y!s~%ti2u2y!sV%ug03IR!yn1!z<01!,y}&!zi+2me!z~81f0!z~=f0f1O<ei2v4cod!+sT$vi2w2dF!s2$wo").
Qed.
End KIT.


Lemma av8_write_le1 : forall m A a n i (w : word) v,
  u8arr usegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr usegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof. intros m A a n i w v ARR Hi Hn E. rewrite (le1_Z8 w v E). apply (av8_write m A a n i _ v ARR Hi Hn eq_refl). Qed.

Ltac pb_store ARR a n A idx v RNG :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok usegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(RNG)) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac ct_store_fc ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok usegs _ A (avct fc dl n) (2 * idx) (wa (A + 2 * (2 * idx))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_fc m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength (arr_set fc idx v) dl n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set fc idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok usegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.


Ltac ld8ro TAB a n A idx v Ev RNG :=
  let RD := fresh "RD" in
  pose proof (u8ro_read usegs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) TAB (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD;
  let RV := fresh "R" v in
  assert (RV : 0 <= arr_get a idx < 256) by RNG;
  remember (arr_get a idx) as v eqn:Ev;
  zs; cbv beta; rewrite (bv8_small v) by lia; clear RD.

From Stdlib Require Import ZArith Lia.
Lemma slk_land63 : forall x, 0 <= x < 9223372036854775808 -> Z.land x 9223372036854775808 = 0.
Proof.
  intros x H. change (Z.land x (2^63) = 0). apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec n 63) as [->|Hne].
  - assert (Hl : Z.log2 x < 63).
    { destruct (Z.eq_dec x 0) as [->|Hx]. { cbn. lia. } apply Z.log2_lt_pow2; lia. }
    rewrite (Z.bits_above_log2 x 63 ) by lia. reflexivity.
  - rewrite Z.pow2_bits_false by (intro e; apply Hne; symmetry; exact e). apply Bool.andb_false_r.
Qed.
Lemma slk_xor63 : forall x, 0 <= x < 9223372036854775808 -> Z.lxor x (9223372036854775808) = x + 9223372036854775808.
Proof.
  intros x H. rewrite Z.lxor_lor by (apply slk_land63; lia).
  pose proof (Z.add_lor_land x (9223372036854775808)) as E. rewrite (slk_land63 x H) in E. lia.
Qed.
Lemma slk_xor63_hi : forall y, 0 <= y < 9223372036854775808 -> Z.lxor (y + 9223372036854775808) (9223372036854775808) = y.
Proof.
  intros y H. rewrite <- (slk_xor63 y H). rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.
Lemma slk_ltb_f : forall a b, b <= a -> Z.ltb a b = false.
Proof. intros a b H. destruct (Z.ltb_spec0 a b); [lia | reflexivity]. Qed.
Lemma slk_ltb_t : forall a b, a < b -> Z.ltb a b = true.
Proof. intros a b H. destruct (Z.ltb_spec0 a b); [reflexivity | lia]. Qed.
Lemma slk_mod64 : forall a, 0 <= a < 18446744073709551616 -> a mod 18446744073709551616 = a.
Proof. intros a H. apply Z.mod_small. lia. Qed.
Lemma slk_modneg : forall a, -18446744073709551616 <= a < 0 -> a mod 18446744073709551616 = a + 18446744073709551616.
Proof.
  intros a H. rewrite <- (Z.mod_add a 1 (18446744073709551616)) by lia. rewrite slk_mod64 by lia. lia.
Qed.

Lemma slk_sgp : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hs Hb.
  rewrite (slk_xor63 bs) by lia. rewrite (slk_xor63 (ss - bs)) by lia. rewrite (slk_xor63 ss) by lia.
  destruct (Z.eq_dec bs 0) as [->|Hb0].
  - rewrite !slk_ltb_f by lia. reflexivity.
  - rewrite !slk_ltb_t by lia. reflexivity.
Qed.

Lemma sub_guard : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hs Hb.
  destruct (Z.le_gt_cases 0 bs) as [Hp|Hn].
  - rewrite (slk_mod64 bs) by lia. rewrite (slk_mod64 (ss - bs)) by lia.
    apply slk_sgp; lia.
  - rewrite (slk_modneg bs) by lia.
    assert (E : (ss - (bs + 18446744073709551616)) mod 18446744073709551616 = ss - bs).
    { replace (ss - (bs + 18446744073709551616)) with ((ss - bs) + (-1) * 18446744073709551616) by ring.
      rewrite Z.mod_add by lia. apply slk_mod64; lia. }
    rewrite E.
    assert (F : Z.lxor (bs + 18446744073709551616) 9223372036854775808 = bs + 9223372036854775808).
    { replace (bs + 18446744073709551616) with ((bs + 9223372036854775808) + 9223372036854775808) by lia.
      apply slk_xor63_hi; lia. }
    rewrite F.
    rewrite (slk_xor63 (ss - bs)) by lia. rewrite (slk_xor63 ss) by lia.
    rewrite !slk_ltb_f by lia. reflexivity.
Qed.

Lemma sub_guard_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hs Hb.
  rewrite (slk_xor63 bs) by lia. rewrite (slk_xor63 (ss - bs)) by lia. rewrite (slk_xor63 ss) by lia.
  destruct (Z.eq_dec bs 0) as [->|Hb0].
  - rewrite !slk_ltb_f by lia. reflexivity.
  - rewrite !slk_ltb_t by lia. reflexivity.
Qed.
