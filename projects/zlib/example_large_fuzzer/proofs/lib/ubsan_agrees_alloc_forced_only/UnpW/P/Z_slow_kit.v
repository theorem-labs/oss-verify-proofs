(* [comment removed for export] *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_slow_kit () := KReplay.lz_vm "#$j<I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C:!vXq4UnpW1P:Z_slow_kit4SINV!tW25Logic3and!tP|6Z_drep4DREP!t1~rep4doutC!z@~ate7ds_strmI!wu~!wu%3Box!{H/!wv%Peano2le00C!yi<length!v#~tate:cs_out_rev!yj82e!u45!tr,4list00!trs3Lib4Step8rw_cells!z0x3Lib5Image5psegsC56Stdlib6ZArith6BinInt1Z3addC!#44?;bv_unsigned!~a~!~a'r_sp!#5J=Z03!tS~!tS&:!s/$frame!xnw5Frame3stk!t+}5munch!vI~!vI&6!s/$W!u?~wmono!t-w3Mem7mem_inv!~ExExec3evt!wL~!wL&=!s/$post_gen!uCw6MState2MS!{x~mkR!#4:@7Z_to_bv!#46~!#46'gp!t5~!t5,tp!#?Z~ep5dl_As!#6Q?!#DPG1!#6v~!#6v%Z_SLOW_EPIK!#EeB2!zFs6Common8PropExec7seg_romC;!um~!um$3KIT8!s3$din!x{~rep3!t0}!uG-5sc_lo!#?Z;2le!#?v<sub!toz<Z_defl_iface<!z%&STACKC!#DM68eq_ind_r!z#~!z#$6v_addi!#5P@9bv_!#Bb$K!#PBC1!sqAD!#6C%_obligation_1!#GH9q!#GH>prod!#QW-!sF81C4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!t3<3nat!#4n-!sE71!#3SC!vPB:bv_extract!#T=?!ubL6BvBase@le!uU%_to_wor!#H-~!#H-+ra!}4<9add_assoc!{y86!{y%!#>@wCells6c!x\%!t/|4cell!y#4!{T,1!#E?z3le8!t&{8load_u64!#Qc{@!#Qc&!}I%atK!#S=@2I!x0~ell00!y9~!y9$5!#;l~!#;l%r_s11!t6~!t6/0!#Ti~!#Ti+9!t5~!t5-8!t5~!t5-7!t5~!t5-6!t5~!t5-5!t5~!t5-4!t5~!t5-3!t5~!t5-2!t5~!t5-1!t5~!t5-0!#7^A1!#=q|7cell_atI!#C1?0!tO}5csize!#@f;sym!#=6z2w!#BP<6of_nat!#=P{=wa_of_!#Y-&!#LW:trans!tS|D!#gf&!tV'_!#hDC6!sK'!#Gw85Riscv7Prelude4sext!#Ne~Exec9b_add!t8w3Lib8StepFast<sf_load_goal!t8~st;sf_evt_stepK!w-@5Instr5instr06!sRHmsize04!#3v<bool01K!xNItree02!sSO!#Q,Z:fetch_wordI!u2A0!uRB2!tPZ8is_ecallI!wZM0!|6BDecodeC:d!s-$_any!yp~st?sf_install!{2$K!v$Y>machine_result01!v0A3Sem4core00K!sOJ1!#3fH9bvmap_setI!#WsY!u@'!$+D%!~6~!~6%pair_eq1!t7~st8sf_congT!uE~!uE02!#i<?1!#R]|!#:U&lit_self!#=e;7add_0_rC!z?D5alu64!#6JGaluop!uUu!#;#28alu_addi!#8[M8!#=\En!#>%Enot!vQE2w!xQx!#u1%6ret_pc!usN!#Yfw!#ua$;stk_releaseI4!z'&9micromega:ZM!s1';!z@%!tL$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKin!#=0=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!slF!#j0<!v`%1!wG<8B!um&!sH6!zT-CZ!sT$Checker_sound!sXA=!sX0C!z+<4f!#hP~s:!#cm$!#P9$!tR4;ZifyClasses;rew_iff_rev!sQB5mkrel!#N;8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!zrI!#<dxExec8evt_done!#kt9x!$#y{!$BL'l_S!t1~!$&{&w!t2~!t2'p!#|`<mul!tO~!tO'h!t2~!t2'b!t2~!t2&NO!zL83and!$/H~!$/H&5SKret!$&8=!sB=3pow!$5tAbv_wrap!sLA8bv_s!sM%!v#7if!#GD<6modul!$<{s1Z6ZIface6wrap32!#Hl<div_mod!u09no!v[>div!sC<=mod_pos_bound!sMAneg!sM25!#7I$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#AF;:comparison00!v5=!sL%!$0c<>p!$>\$_nonneg!$+Z74True!t3>:pow!sf&K!#>G?!#FO/3!#9{C5Psatz06!sOK!#Aw>3P!#]&$!spI2!u>N2!s{K5!sOK7!tLN1!sRN!v>D2!sGC!wz7!#H,27!#EzD!sIF5!t8F!voE3Op2!sqH9!{_85Fals!{`?4of_N!#5J{:!#5J$!#5,$!#7^>!#Wk'!$T;'!#C?u3Mem4sx32!$99A!tU-_in_range!$6BDmodulu!$W3=o!#F47!yL26!#VC}<!uL+li!#9D<4lxor!tTw7ZBridge<zb_lxor_ones!#?|~!#?|$8dist_reg".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_SLOW_HEAD : Z := 0x19904.
Definition Z_SLOW_LTAIL : Z := 0x198e0.
Definition Z_SLOW_TAIL : Z := 0x19e18.
Definition Z_SLOW_EPI : Z := 0x1a068.

Record sregs : Type := mkSR {
  r_ra : word; r_sp : word; r_gp : word; r_tp : word;
  r_s0 : word; r_s1 : word; r_s2 : word; r_s3 : word; r_s4 : word; r_s5 : word;
  r_s6 : word; r_s7 : word; r_s8 : word; r_s9 : word; r_s10 : word; r_s11 : word }.

Definition slow_post_gen (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (code : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz code) a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
              (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned (r_sp r))
    /\ DREP m' L dF /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).

(* 1.4 (zl14-cmp): deflate_slow keeps flush in s1 (mv s1,a1), not in a frame slot; 4097 moves to sp+8 and
   0xffffffff to sp+16; sp+0 is never written (j0: the carve's 8 junk bytes, existential in SINV). *)
Definition slow_frame (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz 4097); C8 (wz 4294967295); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition slow_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
   (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Definition slowR (L : dlay) (r : sregs) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 65535) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) x25 (wz 3) (wz (dl_As L + 2504)) x28 x29 x30 x31.

Record slow_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkSctx {
  sc_lo : lo <= bv_unsigned (r_sp r) - Z_SLOW_STACK;
  sc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  sc_lay : dlay_ok L;
  sc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  sc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  sc_relro : relro_clean me;
  sc_din : din me L inp }.

Inductive Box (P : Prop) : Prop := box : P -> Box P.
Lemma unbox : forall P : Prop, Box P -> P.
Proof. intros P [H]. exact H. Qed.

Lemma dout_munch : forall W m m' L rest0 c, dout m L rest0 c -> Box (length (cs_out_rev c) <= length rest0)%nat ->
  munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_NO L) (Z.of_nat (length rest0)) -> dout m' L rest0 c.
Proof.
  intros W m m' L rest0 c D [R] MU WM DJ. unfold dout in *. eapply u8arr_transport; [exact D| exact MU| exact WM|].
  rewrite (outv_length rest0 c R). exact DJ.
Qed.

Definition SINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -128) (slow_frame j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition SK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition SKx (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) y25 (wz 3) (wz (dl_As L + 2504)) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition SKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) y25 (wz 3) (wz (dl_As L + 2504)) y28 y29 y30 y31)
                     F (wz Z_SLOW_EPI) fc None m' (seg_rom psegs)).

Definition Z_SLOW_HASH : Z := 0x19950.
Definition KH (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' -> le4 w13 = le4 (wz (ds_match_start X)) ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 (wz (ds_match_length X)) w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_HASH) fc None m' (seg_rom psegs)).

Definition Z_SLOW_DECIDE : Z := 0x19a34.
Definition KD (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_DECIDE) fc None m' (seg_rom psegs)).

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma slow_relro : forall m, munch (slow_W L rest0 lo r) me m -> relro_clean m.
Proof.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  eapply relro_clean_munch; [exact RELRO| exact MU|]. unfold slow_W, RELRO_LO, RELRO_HI. cbn [disjoint_from].
  below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_s L LAY) as (_ & _ & _ & Is). pose proof (lo_w L LAY) as (_ & _ & _ & Iw). pose proof (lo_p L LAY) as (_ & _ & _ & Ip).
  pose proof (lo_h L LAY) as (_ & _ & _ & Ih). pose proof (lo_b L LAY) as (_ & _ & _ & Ib). pose proof (io_img _ _ _ _ IO) as Io.
  repeat split; lia.
Qed.

Lemma slow_din : forall m, munch (slow_W L rest0 lo r) me m -> din m L inp.
Proof.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold slow_W. cbn [disjoint_from]. rewrite zb8_length.
  below_open BEL. pose proof IO as I0. io_open I0. unfold zlength in *.
  pose proof (io_is _ _ _ _ IO) as J1. pose proof (io_iw _ _ _ _ IO) as J2. pose proof (io_ip _ _ _ _ IO) as J3.
  pose proof (io_ih _ _ _ _ IO) as J4. pose proof (io_ib _ _ _ _ IO) as J5. pose proof (io_io _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma slow_epi : forall (dF : deflate_state) (code : Z), SKret L flush rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slow_kit ()) [] "#,s8p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000g001_S10g002=S11g002`S12g003>S13Q!s%1g003cS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%^g004HS1<Q11Q12Q16!t@%=O1pB1000S1>g004jp,1Lp,5flushp,5rest0p,2lop,1rp,2mefFf0O8g006QS1?g006lS1@f1p,1LfGO3Q!s;$8OS1A!s;%!sm'g00:2S1BfGO1O4!sM%;YS1Cg00=AS1Dg00=[S1EQ!v]$>;S1FQ!sU&1O2Q1EQ1=!ss'O2S1GO2O1!sn%?eS1Hg00@?S1IQ1=O1S1JQ1Jg00@_S1Kg00BAS1Lf2g00CfS1Mg00DCS1NQ1:g00DmS1Op,1rO1O2S1Pg00FTS1Q!wl$!wI$RO1S1SO2S1Tg00G2f0!sU$2S1UO4i202j0pB0120O2!ta%H_S1VQ1Lf1!v^$Q1T!uk'J=S1Wg00K]!v=/!w++O4S1X!w1%1!vm'MFS1YQ1L!s=+g00NfS1Z!t/$O2!s$/g00PFS1[Q1Lg00QcS1\!x'%1Fp,2fc!wo$HfGp,3inp!tM22meO:g00SSS1]g00U1S1^fFg00VOS1_Q1:Q1TO2S1`g00W5S1a!vT%g00X\S1b!s4%fEfDfCQ!sV$g00ZCS1!tE$!v|%dfB!sA%fGO2fAf@f?f>f=f<f;f:f9f8!sD%Q1MQ!s]'g00[gS1eQ!|P4!|V+\ES1fQ!s%&3Q!|b'gO1S1hO1S1iO1S1j!yc$!s$/2O2S1k!tA5Q!t<,f!s+1!t$&lO1S1mO1S1n!ss1o!ss'Q!sR%2S1p!s9'e!sk'fQ18!s],S1qf7!sJ-!t4'O2S1r!tj@!tg+!s}+fQ!#3O$sO1S1t!uf9uf6f5f4f3OOp,1F!wp+\jO2S1v!y>$g00^WS1wQ1;O1S1x!|J$_9S1yQ!x8$7O3f0Q1@f3!yh$I!zj$Q1Af4!{=/Q1BfJ!~O&Q1CQ1D!~#$0Q!~;%J!tb%Q!~'+Q1HQ!}q$Q1KQ1Lf5Q1TQ1UO4!|l-Q!|g%4!|g0Q1WQ!|F'4!tZ&!|A,!s8$!|<$4!|<1!u&&5!u&3K!u&=K!u&C6!u&=5!u&<5!u&45!u&+5!u$1[Q1LQ!~47LfK!~4=Q1]Q1^fJQ1`Q!}m'Q!}h+IfHfGQ1df!x{&fKO2!}}%fB!}Z/Q1kQ1oQ1pQ1qf;Q1rQ1u!}l%f7!yc'!yV%Q1xf6Q!yD2Af7!w03M!w0=N!w0C9!w0=8!w0<8!w048!w0+8!y24!tc4O!tcC:!tc=9!tc<9!tc49!tc+9!xkHPfO!xkDN!xk9MfLfKQ1dfJ!xk&OO2!y$%fF!xs/!xk0?!xk&!#7a%!xk5:!xk3!vi4Q!viC=!vi=<!vi<<!vi4<!vi+<!xL2!t=1>!t===!t=<=!t=4=!t=+=!w~FTfS!w~DR!w~9QfPfOQ1dfN!w~&SO2!x;%fJ!x-/!w~0C!w~&!~5&!w~5>!w~3!vC1@!vC5!sG1A!sG1!vb,A!vb<A!vb4A!vb+A!vbFXfW!vbDV!vb9UfTfSQ1dfR!vb&WO2!vw%fN!vj/!vb0G!vb&!|+&!vb5B!vb/!#H1$f0!vA,C!vA'!v;,D!v;<D!v;4D!v;+D!{40!so$E!so<E!so4E!so+E!w&D\f[!w&DZ!w&9YfXfWQ1dfV!w&&[O2!w?%fR!w2/!w&0K!w&&!{0&!w&5F!zf3!uu$G!uu<H!uu4H!uu+H!vd-!sX,I!sX4I!sX+I!vMB`f_!vMD^!vM9]f\f[Q1dfZ!vM&_O2!vb%fV!vU/!vM0O!vM&!zs&!vM5J!vM3!u^,K!u^4L!u^+L!v6+!sD,M!sD+M!uz@dfc!uzDb!uz9af`f_Q1df^!uz&cO2!v7%fZ!v&/!uz0S!uz&!yk&!uz5N!uz3!uJ,O!uJ+PO2g00`afQf5!s1$bPS1zfQ!#@G$3inpO3g00d2!s7,!#S18p,3CTXO7g00eZS1{!sD$g00f6S1|Q1Pg00fSO!#Nq$hDS1}!#TW$hbS1~Q1`g00jIS20Q12Q13Q1lO1S21O1S22g00k1S23Q22!#J&3f!#Kk,24O1S25!#Iq$S26O1S27g00kTS28Q22Q27O2O3S29O2S2:O2!tP%lGS2!s-$aS2<Q1<!#Iy$2=Q1;O2S2>g00mAS2?Q!s9$!sG$JQ2=g00maS2@Q1LfTf0g00nfS2AQ!s%7g00oE!#Kc2S2BO4g00odS2C!tY$10FS2DQ1:g010oS2E!s1%1MS2Ff0O1O4S2GO2S2HQ1xi211xi222bsn10112100021012200Q1`O4Q!u&+!t-'2MS2I!z2%O2S2J!sM$S2KO3i231bpB0123S2LQ!wd$!#NI,TQ2:!|%$2Lg0144S2MQ1PQ1SQ27O3Q2;Q10!sO$PQ1Q!#Yg$2S2N!sb'7O2S2OO3g014WS2PQ10Q2N!s+$;Q2>Q!v{4Q!vv%U!{u&0O2S2QQ2BO4Q!us$!uh<!uA$41z!uA$4!u>$<Q1JO1S2R!u}$Jg0153S2Sg016TS2TQ!v0+1S2UO1O2Q2R!tf;f0!tN@S2V!tQ&51o!tQ$5!vi&!t3'!s2$!t&1!wc$!uY%W!sl&X!sl$!wU%g0185S2Y!sZ$KO2!se'K!sJ$eQ!yG$Q!yB$Q2Fg018OS2Z!uL-O1O4g019kS2[!s=/6!w'&T!xV&2NO2S2\!w+$g01;LS2]!sF&Tg01=6S2^g01=VS2_g01?7S2`Q2BfAO2Q2^Q2_Q2T!#U+0!#W\-RO1S2aO1S2bO1S2cO1S2d!#G8$O1!sf:!s%s!~z'!s$X!tu/g01@XS2e!yO,f!sB/B@S2g!sB,h!sB/ChS2i!sB,j!sB/EOS2k!sB,l!sB/G6S2m!sB,n!sB/H]S2o!sB,p!sB/JDS2q!sB,r!sB/KkS2s!sB,t!sB/MRS2u!sB,v!sB/O9S2w!sB,x!sB/P`S2y!sB,z!sB/RGS2{!sB,|!sB'Ug01SnS2}Q2_O1O3!s$?S2~O3S30Q!#6i9!s%~!s%~!s%~!s%LBO!{iBS3!s962!s953!s954!s95!}B4S36!s957!s958!s959!s95:!s95;!s95<!s95=Q2UQ2BQ2\f@Q2YQ1<!zT$Q2C!zj%O2S3>!#7,$!sA&g01TNS3?Q30Q3=O2Q3>O3eQ2Yg01V0S3@Q2BO2S3AQ2;Q!s4$g01VOS3BQ2UO1O3eg01WoS3!#=<%XKS3D!#<%$g01YfS3EQ3=O1S3FO2S3GO1Q2\g01ZFS3HQ2NQ3Gg01[mS3I!#<G%!s:$!u3$0Q2NO2Q3CQ10!s:$N!s2&!#=C%MQ1SQ3FO2O2!sE$!#=m&3FO3O4O4O6!s-$<O6Q2Of0O6i261HpB2126!#>^,N!s/$`O2S3J!#>i%g01\KS3K!#>{'6g01^9S3L!sR%g01^^S3MQ22Q1:Q29!~<$3Ng01_IS3OQ1`Q22!s>%6!#;z1g01a3S3PQ1LfSQ3NQ2BQ1JQ2GpB0122S3QO5!#<9$3R!#;m&!sg$!s5$Q2>eO3g01b]S3S!#IE:jfi!#IE>^fh!#IB8gfffeQ1dfd!#@K%iO2S3Tfcfb!#I^$f^!#IQ&!#IE/Y!#IE%!#Ic%!#hz-!#ix6f!s/'!s%/n!{%%U!s,%V!s,%WO1S3X!s2%Y!{P+2S3Z!#JH'T!#JH&Q23Q12Q18O1S3[!#<v,!t72f!s54f!sA62!~/-S3\O!|z4]!s95^Q28Q3[Q3^O2O3S3_g01dFS3`g01e2S3ag01e^S3b!ty'gO1S3c!ty$4O1!sd$!s4$!t'$!si$dQ23!s;&1!#p:'3e!sQ-\!sQ%Q29O5S3f!sP$5O1S3gQ1]g01f>S3hQ1;Q!s+@g01fk!#J\$3i!#C]%UO2Q3iO4!s5&_O2S3j!s8/eO2S3k!sm'!s]&Q1p!s^&S3l!sQ'!z&+O2S3m!tM1!t='[!s]+n!s8&cO2S3o!t-4u!sO+pO4O4Q2J!uL7!s}']!sT+q!s8&dO2S3r!sN3Y!sN+s!uW+gO2S3t!s~8Q1k!sW+u!sU&aO2S3v!t#3W!sN+wO4!u#$1x!wS=!s\'^!s\+x!t?'!u-$y!tV4q!sP+z!w5,b!w5,{!t/9Z!s]+|!s8&bO2S3}!sN3X!sN+~!w4%!t/%`O2S40!u8?\!s_'41!s[&3TO2!u54r!sM+2!w>+fO2S43!w>:o!sW+!sU'!tZ$5!tN3V!sN+6!w>%O4!#4E7fQ!#3a/47!#3a4O7S48!#<?%11Q3[O1S49O1S4:Q2CQ49Q3_O2S4;!#<J$4:g01gXS4<Q1LQ3ZO2Q4;O3d!#<E$hZS4=g01i:S4>O2S4?!sZ$!s9$ZS4@Q3_O1Q4>!sW%Q1<Q2<g01jZS4AQ10O2S4BO1S4C!tI$BQ2?Q!s?$Q3fQ3gO4O2S4D!tW&Cg01kFS4E!s{&DO3dg01l7S4FQ1L!uV'fT!#:#%3Q!#OT-g01mdS4G!tO%nlS4HQ1!u%$I!tD$HQ1>g01oUS4Jg020>S4KQ3c!wL$df0!{K=!s+$46Q45!#3U$43Q3lO4Q!~y+41Q3rQ!~>%S4L!x@&iO2S4M!sq1xQ3kQ3|!yQ+hO2S4N!sD'uQ3}Q!zw%S4O!}1D!#55%S4PQ3yQ!|^$!|M,nQ3oQ3sO4S4QO4S4RQ!{f3!#3g%!#<&%jO2O2Q!{<$!#3J'44Q3vQ!~g%S4SO4S4TO4O5!zW$!#?D$3!#b&%Q3gO2S4UO3!zN'O5fUO4O2pB0121Q4Gg020nS4VQ48O2g0225S4W!#TH%!#?G$!xF,O5S4XQ2!#yK$`f0O7g023^S4Y!u$$;Q4GQ4VQ1]!wj1LQ2JQ4OO4S4Z!v[,4RQ2WQ4S!|b+!|C-U!#`H,2i271t!t~$7!tG%g025DS4[!tt&!ta2O5O;!#Z^&~Q1`Q20Q22Q!#^}53Q2!#Hf%S4\O1S4]O1S4^Q!#^k$4!#<o$4!}K$`O2Q!#W`4!#ZL2f0!#ZAF!#XF/Q!#Ow'2S4a!#C:$4b!#XJ&S4c!#\y54`!y+%c!#F,+4^!#\t57!s|%d!s]'^O2S4eO3Q!#\o$4d!#\oDVQ!#\eG!u$+4Q1}Q!#\X&Q2SQ2|!#\@1V!sS,!#[b'{!#34'!sL'X!sL,3Q!#[B$4b!#[B'4b!sE$!#[B2Q2Z!vm,1O1O4Q2[!s8/6!#_=0Q4dO2S4f!uW&]!sA&T!#TE&`Q2BfBO2Q2~O3S4gQ3<Q2|Q2BQ4ffA!#M25|O2S4h!#M2/Q3?Q!s`$O2Q4hO3eQ!#Lu,Q3B!v?%3eQ3!#:|$!#Lf%Q3EQ3<O1S4iO2S4jO1Q4fQ3HQ4dQ4jQ!#LW$4d!s5&!#LW$4dO!#LW&4jQ4d!#LW54i!yP%j!yP-i!#LW34ef0O6!#LR23J!z7'!#LB$!s3$6!#3w%1`Q!#L8'4_O3O3S4kQ!#L3'!s9$!#L32!#3e'4k!#3e&!{f&l!xM'!x\%lQ4b!#Kz$Q!#Ku<kfj!#Ku=!#3y%ZQ1xQ4T!#3w=Q23Q!#Io>!#Ii-!#Io<4]!#3\$m!#3e&!$8C+!#I_&4o!s95p!#Ir%4p!#4%$qQ3`Q3aQ!#Ic$!#I8%6!#I[-!sl$!sR$r!sI&!#IN-!tE$2O3Q4_O5S4sQ3g!#7C+!#72-!#7U/PQ4a!#:V'4QO4Q40!#7N-!#NQ5!#A8$XO1S4tO1S4u!uL+2S4v!#7}6S4wQ2YQ!#A2'4qO2S4x!#A2&Q!#A,$47O2Q4xO3dQ!#@p&Q4@Q4q!#@k-!#@S4!u`$!#@S$y!#@S&Q4E!s^&y!su$!#@I/U!zB+!#4;/4GQ!#@4,Q4JQ!#@&'4r!#@&C3wQ3v!#@&$3t!#@&13qQ3k!#@&'z!#KE24PQ43Q3nO4Q!#@:+u!#>z+{!s^%|!#?qA!#AQ%S4}!#?q4!#AT%|O4S4~!xR%!sd0x!#?n/k!#?n+!#AO'44!#AO,50O4!#?k147Q!#?`1V!#?`/Q4VQ4wO2Q!#?V1!wS,O5S51Q4a!#=s+Q!#?Q:!v&;4}!{40~O4S52Q2WQ!u#%!~f%!z`,V!#?_-!#?Z-Q!#?U'!t`2!#?UB3UO1S53!#?;%53!}d$54O2S55!#?;FV!#?;W!#hP&2S56!#6S$57!#?;'58!#?;555!xQ$58!#8i+53!#?;53Q21O1S59!t+%!se+3O2S5;!#?C'5:!#?CDW!#?CH!u0+!#?C4z!#?C3!sS+!#?C'y!#?C5!v',!#?C%57!#?C'57!sE$!#?C7y!#?C3y!#?C3!$-t%Q5:O2S5<!#?C-V!#?C2C!#?C&5=Q3;Q2zQ2BQ5<fB!#?C5zO2S5>!#?C3!s`$O2Q5>!#?C6z!#?C;;O1S5?O2S5@O1Q5<Q3HQ5:Q5@!#?C%5:!s5&!#?C$5:!#?C'5@Q5:!#?C55?!yX%@!yX-?!#?C35;!#?C9!z?&!#?C$!s3$!#?C654O3O3S5A!#?C+!s9$!#?C9UQ5A!#?C05B!xM'!x\%BQ57!#?CClfk!#?CD!#40,52Q40Q50O4S5C!#3l=!#?TB!#?B1!sJ-3WO1S5D!#?&35!$&E45F!#?=%5F!#4'$G!#?=6s!#?=-!sl$!sR$H!#?=5!tE$2O3Q54O5S5I!#?=/!v'&!#:q656!#:q'!#:`$Q1xQ!v>+!#YI4!#?,/5J!#7K6S5K!#?,/5GO2S5L!#?,2vO2Q5L!#?,25G!#?,@!uP$O4O2S5M!#?,-!s^$5M!#?,4V!z++!#3}/!#?,=5H!#?,D~Q3}!#X1%N!#?,2xQ43!#?,&5N!w:4}Q3tQ41!#X#'jO2S5O!sJ'u!#>@'5PO!#b2D!#@[%S5Q!#<A-!sE&!#@^$n!tW%!#W|34P!#?4/lO2O2S5S!#?7%!#@p&44!#@p'5TO4S5UO4S5V!#?=2v!#?=2W!#?=35K!#?=4!wc,O5S5WQ56!#?=E!s+%!vx856!vx%5OQ!v]%S5X!~`-RQ2WQ5U!#?K'!z~-W!#?KE!tn1!#WzH59O1S5YO1S5ZO1S5[!#?[&[!~&%\O2S5]!#?[FW!#?[Ww!#?[+^!#6k%_!#?[+`!#?[6]!#9%$`!#9%,[!#?[58!s|%a!s]'[O2S5b!#?S+a!#?SDX!#?SI_!#?S;x!#?S4_!#?S2w!#?S6_!#?S2_!#?S+_!sE$!#?S7w!#?S3w!#?S3W!#?S&aO2S5c!#?S-W!#?S2D!#?S'dQ3:Q2xQ2BQ5cfC!#?S5xO2S5e!#?S4dQ3:O2Q5e!#?S6x!#?S;:O1S5fO2S5gO1Q5cQ3HQ5aQ5g!#?S&a!s5&!#?S%a!#?S+gQ5a!#?S6f!yP%g!yP-f!#?S4b!#?S:]!#?S-]!#?S:\!#?S$h!#?S,\!#?S<VQ5h!#?S1i!xM'!x\%iQ5_!#?SCmfl!#?SC!#3q$5V!#3c=!#WpE!#?E-!#Wp9!#3P$jO1S5k!#?6&l!#?I4m!s95n!#?\&n!#4+$o!#?\63Q1sO1S5p!#?d/m!#?d&q!#?d6l!#?d&\O5S5r!#?d/!#7%1!#sc:5^!#:i%sQ!#9|,5TO4!#X4>fQ4tO1S5!$jE+2S5u!#7}6S5v!#?}0oO2S5w!#?}15JO2Q5w!#?}3o!#?}Ar!#?}'x!#?}/oO1Q5x!#?}4W!zV+!#4O/!#?}>q!#?}DsQ3o!#?}%MQ3lO4S5y!#q3,PQ3tQ!#|K85QQ56Q3q!#?}'kO2S5z!sJ'u!#?1-{O4S5!#X6B!#AV%S5}!#@$5xQ43Q41!su%~!#@$3}!#@$/mO2O2S60!y&%!#Aa'44!#Aa'6!sp$!#?z15J!#?z2X!#?z4v!#?z4!w`,O5S62Q5^!#?zE!v,/5~Q2W!v{1sQ!u5-61O4S63!#?l+!zm,X!#?lD!t`2!#phLhO1S6!$,>$65O1S66!#?q%66!~7$67O2S68!#?qFX!#?qW!$BX&2S69!#71$6:!#?q'6;!#?q568O2O2Q6;!#9G+66!#XN7!s%&gO1S6<O1S6=O1S6>!t<%?!su'6O2S6@!#@1'6?!#@1DY!#@1H!u@+!#@14v!#@13!sS+!#@1'u!#@15!v;,!#@1%6:!#@1'6:!sE$!#@17u!#@13u!#@13X!w,&6?O2S6A!#@1-X!#@12E!#@1&6BQ39Q2vQ2BQ6AfD!#@15vO2S6C!#@13!s`$O2Q6C!#@16v!#@1;9O1S6DO2S6EO1Q6AQ3HQ6?Q6E!#@1%6?!s5&!#@1$6?!#@1'6EQ6?!#@156D!yh%E!yh-D!#@136@!#@19!zO&!#@1$!s3$!#@1667O3O3S6F!#@1+!s9$!#@19WQ6F!#@106G!xM'!x\%GQ6:!#@1Cnfm!#@1D!#4U040Q63O4S6H!#49=!#X^E!#@BE6!$GA,S6IO!#@%26J!s95K!#@<%6K!#4O$L!#@<6t!#@4-!sl$!sR$M!#@45!tE$2O3Q67O5S6N!#Xr5!v9&!#;{,!#:o'69!#:o$6O!#<405{!#TT$!vc+!#Y'4!#@+/6P!#8=6S6Q!#@+/6LO2S6R!#@+2uO2Q6R!#@+26L!#@+@!ua$O4O2S6S!#@+-!s^$6S!#@+4X!zQ+!#4J/!#@+=6M!#@+D|Q3r!#@+$5O!#@+$6T!#@+,}Q4N!#@+:}Q56Q3x!#@+'lO2S6U!sJ'u!#?5,6V!#Y'D!#AZ$S6W!#@%&S6X!#q<,!#A]$q!su%Y!#@+25s!#@+/n!#q<+!#Ae'44!#Ae,6ZO4S6[!#@+2u!#@+2Y!#@+36Q!#@+4!w`,O5S6\Q69!#Y$K!s+%!w9/6O!w916VO4S6]!v],6YQ2WQ6Z!#@:'!z{-Y!#@:E!tn1!#@:E6>O1S6^O1S6_!#@,&_!~0%`O2S6a!#@,FY!#@,Ws!#@,+b!#7,%c!#@,+d!#@,6a!#9C$d!#9C,_!#@,45Y!s|%e!s]'_O2S6f!#?m+e!#?mDZ!#?mIc!#?m;t!#?m4c!#?m2s!#?m6c!#?m2c!#?m+c!sE$!#?m7s!#?m3s!#?m3Y!#?m&eO2S6g!#?m-Y!#?m2F!#?m'hQ38Q2tQ2BQ6gfE!#?m5tO2S6i!#?m4hQ38O2Q6i!#?m6t!#?m;8O1S6jO2S6kO1Q6gQ3HQ6eQ6k!#?m&e!s5&!#?m%e!#?m+kQ6e!#?m6!$>B$6k!yP-j!#?m4f!#?m:a!#?m-a!#?m:`!#?m$l!#?m,`!#?m<XQ6l!#?m1m!xM'!x\%mQ6c!#?mCofn!#?mC!#3i$6[!#3[=!$1jHf!#?\B^!#?0$!$1a%S6!$1W46p!s95q!#?_&q!#4%$r!#?_56=!#?_/p!#?_&s!#?_6!$20%Q6`O5S6t!#?_/!#6n-!s8&!#:',!#:S'6b!#:S%u!#:<+Q40!#7C-!#Xm5!vK1!$Y4%6vO1S6wO1S6xO1S6y!ur+2S6z!#8/6S6{!#@+0rO2S6|!#@+16PO2Q6|!#@+3r!#@+At!#@+'}!#@+/rO1Q6}!#@+4Y!zh+!#4a/!#@+>s!#@+DnQ3k!#@+%z!#r116OQ4M!#r1&6~!#@+26WQ56Q4PO4S70!#@/%mO2S71!sM'!wz-O4S72!#@/B!#A]$S73!#@/'7!$2E-!#A`$x!xq'!sd/!#@+1o!#@++!#Ae'44!#Ae,75O!#Y/26P!#@%2Z!#@%4{!#@%4!w],O5S76Q6b!#@%E!v&5!u`/6u!u`,S77Q2WQ!u#%!#3>$!zj,Z!#?sD!t`2!#quI!~|$S78O1S79!#?x%79!~I$7:O2S7;!#?xFZ!#?xW!$u9&2S7<!#78$7=!#?x'7>!#?x57;!x^$7>!#9N+79!#?x44\!s|%!#Xg&79O2S7!#Xg+7!#XgE[!#?xH!u$+!#?x4r!#?x3!sS+!#?x'q!#?x5!u{,!#?x%7=!#?x'7=!sE$!#?x7q!#?x3q!#?x3!$Sj&7?O2S7!#Xg/Z!#?x2G!#?x&7BQ37Q2rQ2BQ7AfF!#?x5rO2S7!#Xg4!s`$O2Q7!#Xg7r!#?x;7O1S7DO2S7EO1Q7AQ3HQ7?Q7!#Xg&7?!s5&!#?x$7!#Xg+7EQ7!#Xg67!#Xg$7!#Xg,7!#Xg47!#Xg:!z7&!#?x$!s3$!#?x67:O3O3S7!#Xg,!s9$!#?x9YQ7!#Xg17G!xM'!x\%GQ7=!#?xCpfo!#?xC!#45-77Q40Q75O4S7H!#3q=!$2GH!#@1B7!$xI,S7!#Xg47!#Xg47!#Xg&7!#Xg$7!#Xg7fQ6<O1!#@3-7!#Xl&7!#Xl67!#Xl&7:O5S7!#Xl6!#;A-70Q!#:~+!#:W&7<!#:W%O!#;7-Q1xQ7!#Xl<!#?f/7P!#7z6S7!#Xl07LO2S7!#Xl26zO2Q7!#Xl37!#XlA7!#Xl'7!#Xl/!s^$7!#Xl5Z!zV+!#4O/!#?f=7!#XlD41Q43!#?f$6U!#?f45O!#?f&7T!#?f273Q56Q4}O4S7U!#?f%nO2S7V!sM'!#<5,!#XlD!#A<$S7W!#qo46uQ4MQ4!$0%$7X!#?cAp!#?c'S7Y!yD,44!#YV,7ZO4S7!#Xl26z!#?i2[!#?i37!#Xl5!w`,O5S7\Q7<!#XlK!vu/7UQ!vZ+7O!vZ/S7!#H|,7XQ2WQ7!#HO+!z{-[!#?wE!tn1!#?wC9O1S7!$cP&7!$cP$7_O2S7!$cPG[!#?jWo!#?j+!$cP%7!$cP+7!$cP67!$\?$7!$cP,7!$cP6!$K3$7!$cP&7^O2S7!$cP+7!$cPE\!#?jI!$cP<p!#?j4!$cP3o!#?j6!$cP27!$cP+7b!sE$!#?j7o!#?j3o!#?j3[!#?j&dO2S7!$cP/[!#?j2H!#?j'gQ36Q2pQ2BQ7ffG!#?j5pO2S7!$cP4!s`$O2Q7!$cP7p!#?j;6O1S7iO2S7jO1Q7fQ3HQ7dQ7!$cP&7d!s5&!#?j%!$cP+7jQ7!$cP67!$cP$7!$cP,7!$cP47!$cP:7!$cP-7!$cP:7!$cP$7!$cP,7!$cP=ZQ7!$cP17l!xM'!x\%lQ7!$cPDqfp!#?jD]Q1xQ7[!#3S=!$2^H!#?Y92b!#>|$!$2647!$cQ47o!#?J&o!#3o$p!#XR6!%,s/7!$bx%S7!$2A67!$2_%Q7_O5S7!$2A0!#6T1!#9M'!#9,-!#:?'7a!#:?%s!#?K-!$2A>6xO1S7!#q;-7u!#7P6S7!$2A07!|A$!$2A27PO2Q7!$2A37p!#?MA!$2A'7!$2A/!s^$7!$2A5[!z9+!#42/!#?M>!$2AEq!vS$!v^$y!v{$!#?P3zQ3pO4S7zO!#q>37WQ56Q5QO!#q>&oO2S7{!#;q,!#>\+|O4S7}!#?SA!#A%%S7~!#?S75OQ4}!su$80!#?SAq!#?S+81!#=U+44!#=U-!#?M17!#X83\!#?M4!$2A5!w`,O5S82Q7!$cTF!v&/80!$2A+!t|/7s!#X>,8!$2A+!zm-\!#??D!t`2!#??B4\O1S84!#??%84!}z$85O2S86!#??F\!#??W!%Nv&2S87!#6W$88!#??'89!#??586!xQ$89!#8m+84!#??47!$Jw$8!s]+4O2S8!$cL+8!$cLE]!#??H!u$+!#??4n!#??3!sS+!#??'m!#??5!u{,!#??%88!#??'88!sE$!#??7m!#??3m!#??3\!vm&8:O2S8!$cL/\!#??2I!#??&8=Q35Q2nQ2BQ8<fH!#??5nO2S8!$cL4!s`$O2Q8!$cL7n!#??;5O1S8?O2S8@O1Q8<Q3HQ8:Q8!$cL&8:!s5&!#??$8!$cL+8@Q8!$cL68!$cL$8!$cL,8!$cL48!$cL:!z7&!#??$!s3$!#??685O3O3S8!$cL,!s9$!#??9[Q8!$cL18B!xM'!x\%BQ88!#??Crfq!#??D!#4$040Q83O4S8C!#3d=!$1lH!#?P9!${j$S8!$cQ48!$cQ48!$cQ&8!$cQ$8!$cQ7i!#?P-8!$cQ&8!$cQ68!$cQ&85O5S8I!$1];!v<&y!#?J,iQ87!#:0$8J!#;^$!#;M&7|!#S@$8!$cb<!#?H/8K!#7Y6S8L!#?H/8GO2S8M!#?H2uO2Q8M!#?H28!$cbA8!$cb'8N!#?H-!s^$8N!#?H4\!zB+!#4;/!#?H=8!$cbExQ4N!vb&OQ7V!#?H46U!#?H$8P!#?H5~Q56Q5}!#?H'pO2S8Q!sD'O!#>Q-R!#WrD!#@y%8S!#?E8zQ5QO4S8TO4S8U!#?HAr!#pZ+!#A%+s!#A%,8VO4S8W!#?K2!$1`3]!#?K38L!#?K4!wc,O5S8XQ87Q!$1`P!s+%!wJ%!{4'!w9'8RO4S8Y!~v-UQ2WQ8V!#?Y'!z~-]!#?YE!tn1!#?YB5YO1S8Z!#?Y&Z!~'%[O2S8\!#?YF]!#?YWk!#?Y+]!#6q%^!#?Y+_!#?Y6\!#9/$_!#9/,Z!#?Y46^!s|%`!s]'ZO2S8a!#?Y+`!#?YD^!#?YI^!#?Y;l!#?Y4^!#?Y2k!#?Y6^!#?Y2^!#?Y+^!sE$!#?Y7k!#?Y3k!#?Y3]!#?Y&`O2S8b!#?Y-]!#?Y2J!#?Y'cQ34Q2lQ2BQ8bfI!#?Y5lO2S8d!#?Y4cQ34O2Q8d!#?Y6l!#?Y;4O1S8eO2S8fO1Q8bQ3HQ8`Q8f!#?Y&`!s5&!#?Y%`!#?Y+fQ8`!#?Y6e!yP%f!yP-e!#?Y4a!#?Y:\!#?Y-\!#?Y:[!#?Y$g!#?Y,[!#?Y<\Q8g!#?Y1h!xM'!x\%hQ8^!#?YCsfr!#?YC!#3a$8W!#3S=!$1XH!#?E-!#?H,!$c?$S8i!#?54!&N_3S8k!#?H&k!#3o$l!#?H559O1S8m!#?,,j!#?K&n!#?K6i!#?K&[O5S8o!#?K/!#6W-!#72/!#9}$!#:<&8]!#:<%p!#:6$8T!$'V$!#7+,!#Wu5!#Wx$wO1S8qO1S8!}9'1O2S8s!#7[6S8t!#?[0!|L$u!#?[18KO2Q8u!#?[3l!#?[Ao!#?['v!#?[/lO1Q8v!#?[4]!zD+!#4=/!#?[>n!#pLDPQ4M!#pL$7{!#;4'!sB%6OQ71!#pL&8w!#?X28SQ56Q6W!#?X'qO2S8!#\|'O!#>d+y!sh%z!#WzB!#A4&{!#?[76UQ5}O4S8|!$14Cs!#?X+!#A9+s!#A9-}!#Wz38K!#?U2^!#?U4t!#?U4!w],O5S8~Q8]!#?UE!v&;!uq%!{>+|O4S90Q2WQ!u#%!~r%!zj,^!#?GE!t`1!#?GB6>O1S91!#?G%9!~#%92O2S93!#?GF^!#?GW!&$R&2S94!#6_$95!#?G'96!#?G593!xQ$96!#8u+91!#?G55!s|%7!s]'!s4$8!#?G'97!#?GD_!#?GH!u$+!#?G4j!#?G3!sS+!#?G'i!#?G5!u{,!#?G%95!#?G'95!sE$!#?G7i!#?G3i!#?G3!&=s%Q97O2S99!#?G-^!#?G2K!#?G&9:Q33Q2jQ2BQ99fJ!#?G5jO2S9;!#?G3!s`$O2Q9;!#?G6j!#?G;3O1S9<O2S9=O1Q99Q3HQ97Q9=!#?G%97!s5&!#?G$97!#?G'9=Q97!#?G59<!yP%=!yP-<!#?G398!#?G9!z7&!#?G$!s3$!#?G692O3O3S9>!#?G+!s9$!#?G9]Q9>!#?G09?!xM'!x\%?Q95!#?GCtfs!#?GD!#4$,9!#Wz$}O4S9@!#3d=!$1#H!#?X9!$Iz$S9A!#?E39!&+S3S9C!#?X%9C!#4$$D!$0p82!sU$!#?<+!sq$!sW$E!#?Z5!tJ$2O3Q92O5S9F!#X#5!#:}:!#:;'94!#:;$9GO4Q8xQ!#:s$Q1xQ!vY+!#X#4!#?J/9H!#7^6S9I!#?J/9DO2S9J!#?J2sO2Q9J!#?J29D!#?J@!ua$O4O2S9K!#?J-!s^$9K!#?J4^!zG+!#4@/!#?J=9E!#?JD}Q5O!#?J$8Q!#?J5V!#?J&9L!wK4{Q56Q73!#?J'rO2S9!%;&&7O!#>S'9NO!$0pD!#@x%S9O!#<T-!tW&uQ71Q6W!tW%P!#?GAtO2O2S9Q!#?J%!#A''s!#A''9RO4S9SO4S9!%mg28s!#?P2_!#?P39I!#?P4!wc,O5S9UQ94!#X#K!vx;!{4$9MQ!v]%S9V!~{-PQ2WQ9!%]A+!z~-_!#?^D!tn2!$0sC8O1S9W!#?^&W!~'%XO2S9Y!#?^F_!#?^Wg!#?^+Z!#6v%[!#?^+\!#?^6Y!#94$\!#94,W!$bY5Z!s|%]!s]'WO2S9^!#?^+]!#?^D`!#?^I[!#?^;h!#?^4[!#?^2g!#?^6[!#?^2[!#?^+[!sE$!#?^7g!#?^3g!#?^3_!#?^&]O2S9_!#?^-_!#?^2L!#?^'`Q32Q2hQ2BQ9_fK!#?^5hO2S9a!#?^4`Q3!ww$a!#?^6h!#?^;2O1S9bO2S9cO1Q9_Q3HQ9]Q9c!#?^&]!s5&!#?^%]!#?^+cQ9]!#?^6b!yP%!$7E,9b!#?^4^!#?^:Y!#?^-Y!#?^:X!#?^$d!#?^,X!#?^<^Q9d!#?^1e!xM'!x\%eQ9[!#?^Cuft!#?^C!#3a$9T!#3S=!$0sH!#?M92aO1S9fO1S9g!#?=4h!s95i!#?P&i!#3r$j!#?P6n!#?K/h!#?K&k!#?K6g!#?K&XO5S9l!#?K/!#6W1!#9S49Q!#:E+9Z!#:E%m!#9R$9RO!$0vA8qO1S9!'%C,S9o!#7S6S9p!#?S0jO2S9q!#?S19HO2Q9q!#?S3j!#?SAl!#?S'r!#?S/jO1Q9r!#?S4_!z<+!#45/!#?S>k!#?SC5QQ5z!#?S%xQ8JO4S9s!#?V0{!${399O!#;Y'!#?S$sO2S9!&+X&7O!#>_-uO4S9v!#?VA!#A+%S9w!#?V8VQ7!~^$S9x!#?VAu!#?V$y!#?V$!#A7+s!#A7+zO!$0v49H!#?P2`!#?P4p!#?P4!w`,O5S9{Q9Z!#?PE!v,/9x!%<959yQ!{9$9MQ9zO4S9|!#?B+!zm,`!#?BE!t`1!#?B?!#bx$!s/$!}r%}O2S9~!#?:F`!#?:W!&Y~&2S:!sH%S:1!#?:':2!#?:6~O2O2Q:2!#ii,m!#?:43U!s|%3!s]&8mO2S:4!#?:':3!#?:Da!#?:H!u$+!#?:4f!#?:3!sS+!#?:'e!#?:5!u{,!#?:%:1!#?:':1!sE$!#?:7e!#?:3e!#?:3`!vm&:3O2S:5!#?:-`!#?:2M!#?:&:6Q31Q2fQ2BQ:5fL!#?:5fO2S:7!#?:3!s`$O2Q:7!#?:6f!#?:;1O1S:8O2S:9O1Q:5Q3HQ:3Q:9!#?:%:3!s5&!#?:$:3!#?:':9Q:3!#?:5:!%:u$:!$7@,:8!#?:3:4!#?::~!#?:-~!#?::}O3O3S::!#?:,}!#?:<_Q::!#?:0:;!xM'!x\%;Q:1!#?:Cvfu!#?:D!#3x040Q9|O4S:<!#3\=!$0nH!#pL:jO!x3$=!#?53:>!s95?!#?H%:?O2O3S:@!#Wr81mO!#Wr/!sq$!sW$A!#?M5!tJ$2O3Q9}O5S:B!$0s;!#;<5!#:6&:0!#:6$:C!#;M&9u!#SC$!vY+!#Wr4!#?E/:D!#7V6S:E!#?E/:@O2S:F!#?E2oO2Q:F!#?E2:@!#?E@!ua$O4O2S:G!#?E-!s^$:G!#?E4`!zG+!#4@/!#?E=:A!#?ED}Q6U!#?E$9M!#?E$:H!w/08Q!#?E:w!#?E1tO2S:I!sD&7O!#>N,:J!#WrC!#@s%S:K!#?B8{Q7!#@9$:L!#?BAv!#K^$mO4Q!#@{+s!#@{,:MO4S:N!#?B2o!#?B2a!#?B3:E!#?B4!w],O5S:OQ:0Q!$0mP!w65!{-,:!wW$P!vZ,:LQ2WQ:M!#?P'!zx-a!#?PD!tn2!#WlCRO1S:Q!#?X%:Q!}}%RO2S:S!#?X'1;f0Q!'Qj'!#>X'T!#>X5:S!#8-$T!#8-,Q!#>X0g026mS:UO2S:V!s]'QO2S:W!#>X+V!#>X%1;Q2Q!tJ34S:X!tJ$0Q1PQ!s2&;!sL+!tL$Y!s8/!#;W%!sI-!sx,e!u6'PO2g027KS:Y!sE,1O6Q:Vg0295S:ZQ1P!s8%W!#:>9!uu&!#:>$!s3$6g029Vg02:>S:[!#:E/:R!#:E$\g02:j!#:G%!s;$6!t}&:\!u$-;!#9u@wfv!#9uC!y~%:N!yp>!#9d9f!#9g03!s%7fQ2c!#9>$!&bw4:^!s95_!#9d&!%BU$:`g02<SQ:[!#9;6^!#9;%!sA6!&c0%Q:RO4S:a!#9V/!|h3C!y,1S:b!|y/!#Qa5!uQ'6v!u722S:c!}O7!#9F0`O2S:d!#9F1:DO2Q:d!#9F3`!#9FAa!#9F'e!#9F/`O1Q:e!su$!$>'K!#4<%WQ71!#8k%t!#i_48x!#4X,!#5$/K!#8h1uO2S:f!sD&7O!#7t+O4S:g!#8hA!#:>%S:h!#8h78QQ7!&>e$:i!#Nc5!#8h-w!#8h+!#:F+s!#:F-j!#6V+!x,,b!#6V5!}2-f0O5!#6C+!&]4'!#6I-:U!#6A&U!{3%!&A%$!#6>&g02=?S:lQ1:f0g02=dS:mQ1:g02>IO2S:nO3g02>n!'/u-:o!#KG'!#5C%NQ1:!sH,2S:p!#5}+!t'$Q2QQ!t#$!{1-4!|,$2S:qO3Q!sz+4!#Li&!'0$0!so'f0Q!sV13!#6Q%:o!#6K':o!sE$!#6?&:pO2Q:Y!'/J01MQ:p!v3$Q:ZQ:p!s;$!#<}$!tH+!#5g+k!#5g$rQ3O!w,-2!s?%6!u_0:rQ:nO3S:sQ:o!#5sCxfw!#5sD!ze-:iQ:bQ!yC%S:t!yF<!#6+3!#6/,9f!#5G2u!#5G&u!y:%vg02@P!#5%%!yX%!#5%$2a!#5D/1!&qS2!xB&3!v7$S:w!#5I%!tw'o!{?7!#4F0vO2S:!&MF2:cO2Q:!&MF3:v!#4FAw!#4F'!&MF/!s^$:y!#4FV73Q7V!#4F$:I!#4F49M!#4F:h!#4F1!u^$!%X{&7O!#3R+!#F,C!#5n%S:{!#4C8xQ8S!sm$:b!sa0!#4@1x!#4@,!#5v's!#5v-!#4=$f0!w{+c!#4<6sQ:of0O5g02A<Q1Lfb!{%$!#V'2O!#V''|fJfNQ10Q10Q2}g02BbS:}O1Q1IQ:}O1g02CNQ10g02ClS:~Q10f2O2f1g02DJQ10!':W$2DhS;0!s5$g02EFg02EjS;1!s8'FUS;2g02G4S;3Q;3g02GTS;4g02H4S;5Q!sQ&Q;2Q!sG$Q!sB%XS;6!tL%ICS;7!tw$4O2S;8g02IfS;9g02JMQ10Q!sD&!&yr%2S;:g02K0S;;!sg%KSS;<!zG$QO2S;=Q!s4%1eQ2bO1S;>O2O3O3!uD$L6S;?O7Q1wQ;3O1Q!to9Q!tj$Q;8Q;9Q!t5$Q;:!s}'SO2S;@O3O4Q;?O7O8g02LV!sm,!u<$Ag02M8f0f2!|B$=Q3!$~4%4=g02Mjf!w3$Q3bO3dg02NV!u6$Uf1O3O4S;Bi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!yD$;i2<4__x!yR%!u'%0Q1{f0Q1|f1Q1MQ:QQ!v5$2O2Q1{!s:$f2!uQ$O2!'V@$pB112;!s+$<f0Q1P!z,$f@O3i2=7__arith!tK$=O8!'Rm%!zQ'!#\-%g02O5Q:|!#Ae$!wE$PZ!#J$&P!#\U+!'5i:3!#W[4;CO1S;DO2S;EO3S;F!su,:WO3g02QE!{Z';!wV%10f!'v+$1!s9-!yO%Qj!s9%f1f0O3O1i2>1y!sR$>!sX&1PQ1P!#]t%1PO2Q;EQ:Wg02RH!vu'!s%/M!t</!s1:M!tn'Y!tS%Rn!t^+SQQ1M!t[$2O4O2i2?1m!s]$?i2@1n!s1$!'^P$T!tb'TO2Q;DQ:Qg02T5Q3@!t\,3EQ3E!tT:3!$j1&3Ef0O1!#Rc';CQ:Q!#`\&QO2O<OBO!yX$2}Q!#3D-Q!#37$1O2Q!~|&!|YCg02TZ!|['!s+%8Q;@O3Q;=!|[+Q;AQ;B!{[%!{O%!{F%!{>%Q!xE'f!w2%Mf!}E%!#Qn%!zq%!zk$O1!zY&4Q;F!#At%;!y0%!zh$e!{4%0!'an%4f1Q1Pf0O6!sF&d!{0&P!zt$UA!#?>:{fz!'4T>!#;,C~Q8Q!#;,%z!#;,4:I!#;,9!#:C+!#;k$S;G!#;>1xO2S;H!t5'OQ9MQ8{!#;>H{!sy&I!#;>79tQ9O!#;>EzO2S;J!#;A&!tc%wO2S;K!tc's!#<2+!#Hb+!#@I+e!#`4,;Lg02VcS;M!t/$;Q1H!s/~!s/?>!s%$!#AS$!#@VE!vt+:f!vt&N!v&%p+01@O2S;!$8u%!s;+FO2S;P!xz5!sG+DO2S;Q!y/C!w7%}O2S;R!tH&S!y91p+01HO!'/3&7!t0-BO2S;T!sr,;K!sh&U!yWH!tI%~O2S;!#CI%!y^7!t<+CO2S;W!t<-H!t<&X!y|Ep+01JO2S;Y!z#0p+01GO2S;Z!uT's!s?,AO2S;[!w`-!#bu%;\!zH;t!#Gk,1]Q1^!#MK,!#Z<'!'?o3!'z`$!&l~'!&U$';Y!+,Q&f7f6f5!&<C+!%{F'!%bI'!%Ij'!%1L'!$q3'!$X_'!$@D'!$#x'!#gb&f4f3f2f1!'@Z%!uH-0!#E8,!'ed$WQ2^Q!#>j&O2S;]Q2?!s4%!#5a+Q2^Q!s?-g02W=S;^p!++V%MQ!s2+4^O2!sV4!+,%,!+,5:!$/W-!+/e6!tQ6X`S;_!tQ-_!s~:3Q!'X?%1O1S;`!s,%a!sz9ZDS;b!sz-!s2&g02[hQ3eQ1eQ!sh$2S;c!sh9\ES;d!sh-!s2'!sV;]iS;e!sV-!s2'!tp;_MS;f!sV-!s2'3EQ1G!vI'}Q;]O!'U#3S;gp,2mef0O3S;h!'k51!s;$i!s;$ZQ1Lf!x{$j!'rP+!x}-S;k!s>$@f0p,1Lp+01!'lK&z!s9&,3inpO3S;lQ1A!s:'!#;p$Q1B!sX%1O!+/M1i2A2m'pB012AO2i2B2t6!s4$BO2i2C2t5!s4$CO2i2D2t!#=Y$DO2i2E2t!#WT$EO2i2F2a7!s4$FO2i2G2a!sl%GO2i2H2a!sl%HO2i2I2a!sl%IO2i2J2a!sl%JO2i2K2a!#AT$KO2i2L2a!#H3$LO2i2M2t!sB%MO2i2N2t!sB%NO2i2O2t!#BL$OfxQ!#:W~!#:W?!#:N[I!#5l%mQ!#7l&!#6@'EO2S;n!#:A4;W!#:4H|O2S;!&/?%;p!#:4'!#7T+OQ;[Q!#76&!#9d8;S!#9L7;TQ!#:D$!#9-DIO2S;q!#9-&;P!tK'sQ;OQ;N!#8[:s!#8[Vp+01G!#8^:q!#8^~!#8^Y!~u%!~f%!~\%!~J5J!sQ&!~9<J!~95!~3'!~,'!~#'!}y'!}s'!}m'!}g'!}a'!}['!}U'!}O'!}I'!}C'!}=%fw!}/~!}/9!|~[9!%,U%;rQ!#C7%Q;!$V85;T!|qI{O2S;s!sy&t!|q,!{L+O!{L/!|q:p!|q9!}Q'!|qEHO2S;u!|q+n!tK'sQ;VQ;m!|q;r!|q[Fp+01E!|t9u!|t~!|t~1I!|tCI!|t~!|t@fv!|l~!|l0!|c\!$^<%;vQ!#9f%Q;W!|c6[!|cIzO2S;w!sy&x!|c,!{>+O!{>/!|c:t!|c9!}C'!|cEGO2S;y!|c+!$x;,;RQ;r!|c;q!|c[Ep+01Dp+01C!|f7y!|f~!|f~1H!|fCH!|f~!|f8ft!|^~!|U_8x!{Z&zQ!#9J%Q;T!|U6O!|UIyO2S;!#\S&|!|U,!%BX,!{0-!|U:x!|U9!}5'!|UEFO2S;}!|U+!#W#&7sQ;oQ;v!|U;p!|U[!|P%p+01B!|U7}p+01@!|X~!|X}G!|XCG!|X~!|X0fs!|Py!|G\!#fZ$S;~Q!#9-%Q;[!|G6V!|G:;X!|+,!z_+O!z_/!|+:|!|+9!|d'!|+EEO2S<0!|++!#aC&7sQ;sQ;z!|+;o!|+[!|#%p+01A!|+6<0f~f}!|%~!|%{F!|%CF!|%~!|%$fr!{yp!{pR;IQ!#88%Q;O!{_6R!{_;U!{_,T!{_-!z:,!{_:X!{_9!|?'!{_EDO2S<1!{_+[!{_-wQ;~!{_;n!{_[!{Z%p+01@!{_71f}f|f{!{_~!{_yE!{_CE!{_{fq!{Wg!{NSG!#nu&Q;V!{N6o!{N;\!{N,[!{N-!z%,!{N:U!{N9!|-'!{NECO2S<!$3`';O!{N-{Q;I!{N;m!{N[!{I%f~!{K72!{I$zfy!{K~!{KwD!{KCD!{Ksfp!{C^!{:R:{!#xG&Q;R!{:6s!{:;N!{:,O!{:-!ym,!{::\!{:9!{r'!{:EBO2S<3!{:+!%{0,;HQ;G!{:;l!{:[@f~f}!{773!{5&xfw!{7~!{7uC!{7CC!{7kfo!{/U!z~Sh!#}q&Q;o!z~6w!z~;m!z~,!&B8,!yY-!z~:N!z~9!{^'!z~EAO2S<4!z~+R!z~-KQ:{!z~;k!z~Wf~f}f|!z{74!zy+vfu!z{~!z{sB!z{CB!z{cfn!zsL!zjSK!$2?&Q;s!zj6{!zj;r!zj,R!zj-!yE,!zj:m!zj9!{J'!zjE@O2S<5!zj+o!zj,:zQ:h!zj;j!zjX}f|f{!zj75!zh-tfs!zj~!zjqA!zjCA!zj[fi!zbC!zYR9w!#~J&Q;w!zY6H!zY;v!zY,!y4+O!y4/!zY:r!zY9!{9'!$>uA~O2S<6!zV+s!zV-fQ:K!zV;i!zVX|f{fz!zV76!zT/fr!zV~m!zVp@!zVC@!zVSfh!zN:!zESO!#{i&Q;!%k<5;K!zE;z!zE,s!zE-!x{,!zE:v!zE8!z}+!zEB}O2S<7!zE+w!zE-IQ9w!zE;h!zEX{fzfy!zE77!zC/fq!zE~lfk!zEjf~!zB?f~!z?Kfg!z71!z-R8{!#y4&Q;H!$Mp5z!z-;~!z-,w!z--!xd,!z-:z!z-9!zf'!z-B|O2S<8!z-+{!z-,!$N-'!z-7g!z-Xzfyfx!z-78!z+/fp!z-~kfjfi!z-i}!z-@}!z-Cff!y~$!yuSS!#vT&Q;K!yu6f!yu;I!yu,!xS+O!xS/!yu:~!yu9!zU'!yuB{O2S<9!yu+H!yu-!$Un+!yu5f!yuXyfxfw!yu79!ys/fo!yu~jfifhfg!yug|!yu@|!yu;feg02a1S<:!yi&;L!vaNxfwfv!#y]6J!v_/fn!va~!v_$ff!va5!$Z6-<;!v<%1WQ!$Js&eO3S<<!s;$!$Js+!s;$=!s;$ZQ1LfeO2S<!|~$!$_u-!$Js$<?!wF&e!wF${O3S<@!s9$z!s9%!$Js'<AQ1A!s:'!wZ,{O1O4S<BO2S<CO2S<DO2S<EO2S<FO2S<GO!$kZ$VQ<;O2Q<:Q<<Q<GfI!s1$=Q<FfE!s1$>Q<EfD!s1$?Q<Df0!s1$@Q<Cfa!s1$AQ<BfCf]!|N'!s$G!$a}RQ;LO;eO4i2P3STKpB212P!%3@$i2Q2FR!s2$QOBi2R3sfE!s5$ROB!s-~!s-6i2S4LOs!$n[$Si2T3DIN!s3$T!,<a=gff!$dl@1^feQ1!+rE6dfcfbQ1dfa!#59%fO2!+r<0!,CO&!+rB,V!+rB%!,?}%!{B&!,<a,Q!~}/ei2U2MI!~-$Ui2V2WM!s2$V!$kh$n2001000010!%P_$00!$OV$6i2W2MU!s2$W!sRC!s+$P!sLHQ!s+$0!sR7!sU%!sR%!sF'11!tl;X2_H!s2$X!sr+!sR<Y4DOUT!s4$Y!sTEZ2DR!s2$Z!sRC!s+$Ai2[3y3!$S;$[i2\3y3!sF%\i2]3y29!s3$]i2^3y28!s3$^i2_3y2!$Tk$_i2`3y2!sZ%`i2a3y1!sZ%ai2b3y1!sZ%bi2c3y1!$Uc$ci2d3y1!tP%di2e3y1!st%ei2f3y1!$U`$fi2g3y1!$U_$gi2h3y1!#8&$hi2i3y1!u+%ii2j2y!tB%ji2k2y!t4%ki2l2y!t3%li2m2y!t2%mi2n2y!sb%ng02aL!#4m%!,o+:!|>+2me!|S81f0!|S=f0f1O;ei2o4code!tE$oi2p2dF!s2$po").
Qed.
End KIT.

Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Ltac with_mem k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => k mm end.
Ltac name_mem id := with_mem ltac:(fun mm => rename mm into id).

Lemma le4_sx32_wz : forall v, 0 <= v < 2^32 -> le4 (sx32 (wz v)) = le4 (wz v).
Proof.
  intros v Hv. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 32) with 4294967296 in *. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma toofar_mach : forall ss ms, 0 <= ms < 2^32 ->
  (bv_swrap 32 (ss - bv_unsigned (sx32 (wz ms))) mod 18446744073709551616 < 4097 <-> wrap32 (ss - ms) <= 4096).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slow_kit ()) [] "#$dXp%1p%2p%3p%4p'2g001_S10Q10g006QS11g00eZS12g026mS13f0O2S14g02c4S15f0g02cPS16g00[gS17g003>S18g003cS19O1O1S1:Q17Q18!s%1!sB&;O1S1<O1S1=O1S1>O1O2S1?O2O2g00hDS1@!t_$2cmS1Ag002`S1B!sh$>O1S1CO1S1Dg02dSS1EQ1B!s>&Fg00DCS1GQ1Dg00VOS1HQ1Df!t,$IO2S1JO2S1KO2!t,%e:S1LQ15g02eSS1MQ1EQ!sk$f6S1Nf!uq$O2!u?7!s%~!s%gCO1!s$'S1OO1S1P!s8,!s$AS1QO1S1R!sPE!s$?S1SO1S1T!v\$g00\ES1UQ1O!sB%VO2Q!yw$f3S1WQ!w1$2O2O1!w1$PO1S1XO2S1YO2i201zpB0120Q!y+$Q1A!xA+Z!s6$LQ15Q!x''!ss$!sJ%!s7%!x2%!x6%!t]$!tK$YO2!s{1MQ1Nf2!s}%[Q1?O2S1\!t,F!t]&!t1&!t532f0Q1XO2!t<'g02gSS1]!u^$!w-$^Q1:O2g02h4S1_g00lGS1`!tG$:Q13O3S1aO1Q!s9&^g00CfS1bg02[hS1cQ1:g02hMS1dQ!sr&S1eO2!u#$!s6'fO2O3pB1000g02hjS1g!sC'!uR$3!sN&hQ11Q12!s7$f!sB&f!sB$O2!se+iQS1i!se0!tv$2!sb$!s4%!sb$2!sb$3!sb0j8S1j!sb,a!uM'e!u`$!sM,^S1k!sM6fQ1^!sM'!s[$!s:%0Q1]Q1N!ui$bQ1Nf9!x=%!s7'Mf8Q16Q!#4@%CO1S1lO2S1mO!x^$Q1^!s/'mO2!s:4!x;$_!tQ'T!wZ&n!wZ,!tG-:!tG39!sz$f2!sx'2!t4,!s:/S1o!sW$c!t/$dQ1o!tF$!x5&!s3'!uq,g!s;'!x,'TO2S1p!x,-!tU/Nf;!tf3:!tf%3!tR'3!tf,!s:/S1q!t&&r!t:&r!tZ&!tX'iQ!sI&!sD$T!xx0T!tU3<!tU3;!tU%4!tA'4!tU,!s:/S1s!tU&tO!yp%t!yp0Q1jQ!sI&Q1n!w^'d!tJ0=!tJ3<!tJ%5!t6'5!tJ,!s:/S1u!t#&!z`+Q1kQ!s<+!t=+!ua1>!t=3=!t=%6!t%'6!t=,!s:/S1v!t#&v!t=,dQ!s<+!t74?!t73>!t7%7!s{'7!t7,!s:1!sv']Q1Nf@f?!sC&!{S-^!{S&wO1S1x!{V+fAf@O2S1y!zr'^!tq$y!se$O!zr%!s3'!zr0!s;%!zr'^O2S1z!zr2fBfAO2S1{!sF&|!sV&|!sv&!z6-{!st,!tw$2S1}!z9'^!st&CfBO2S1~!st%20O!yU$20!yU5!sI%Q1w!yU/fDfCO2S21!sC&!xq0!s<+w!xq/fEfDO2S2!vk&2!ux-dQ!s<'!sS+FfEO!s:-]!xC&G!xC3F!xC%!wj'!s/%!xC%!w~,!wh+!sj$H!sj3G!sj%@!sj'@!sj,@O2S23!x=02!wh%O!x=$!s3+!x=/!s;&Q!x23!tL$I!tL3H!tL%A!tL'A!tL,AO2S24!wi&!}2$5Q25!t@&!x_,!sI&Q!xT3!t>$J!t>3I!t>%B!t>'B!t>,BO2S26!t>&!{q$2Q27!y%4!sI&!y%1!t;$K!t;3J!t;%C!t;'C!t;,!yV$8!sp&!yV18!t-3!uC'L!t-3K!t-%D!t-'D!t-,!z'$9!sp%29!z'0!s<&!t$/M!t$3L!t$%!zD'!s/%!t$%!zX3!s\-M!s\%F!s\'F!s\&!#3B,m!#3B$2:O1S2;!#;r3MfN!sj%G!sj'GO2S2<!zB'm!u8$!#7J$O!zB%!s3'!zB0!s;%!#3Y&mO2S2=!#;M9MfO!tA%H!tA'HO2S2!#6-$S2!|V$5Q2?!t5&!z7->!t3,!uM$2S2@!zB'm!t33P!t3%I!t3'IO2S2A!t3&!zD$2Q2B!z+5!sI%Q2:!#:^6MfQ!s}%J!s}'JO2S2C!tg&!yn1C!sp3!to1R!sp%K!sp'KO2S2D!sZ&D!yX0!s<&!sj5S!sj%L!sj'L!xo+!#4t'MfT!sK%MO!#4O6MfU!sE%NO2S2E!xf'!#4&$E!sW$!xf&!s3'!xf0!s;%!#4&6MfV!t#%OO2S2F!sN$S2G!xL&G!ss&!xL-!sI%!#3]6MfW!sq%PO2S2H!sq&I!x2&I!x25!sI%!#383MfX!sn%QO2S2J!sK&!w{1J!sa3!tQ'Y!sa%RO2S2K!sK%2K!wl0!s<&!s[/Z!s[%SO!}y/f[!xS&!}E&f\!||/f\!sD$!w;$!s2+!w:-!s:&Q!|n1f]!s<$S2L!w#&!#3W$!w#-!sH&Q!|A1f^!s^&M!vl&M!vl3!sH&!{w/f_!s9%!vY0!s;'!{U-f`!uu%`!vE-!s:&!sG&a!s3'f5g0185S2Ng02kDS2Og02kjS2P!#3W&!ui$eS2QO1!u7$4Q15f0!sA&f=Q2NQ2OQ!sV&!zt&zeS2R!sV&2Q13f8!v<$f!#8@$O2S2SfEQ!sy+!sI$@!sI%@!t$'MQ!si1H!sF%!yy%O2fU!sF2P!sF%P!sF']!th1!#Jm%pe!sZ/X!sZ%X!sE&fe!sZ1:!sZ%heS2T!s]/`!s]%`!sH&g02lKQ1:Q1l!sU$!y3'l!vY$!wH%S2U!wQ'2!#Q#'2Vg02m3S2Wg02mO!si%f1O3pB0000i212HapB0121Q2VQ2W!sc'm!y>'pB1121f1Q!to$2U!xM$!s%Ng01=6S2Xg02BbS2Yg02n3S2Zg02n_S2[!#[m$oHS2\!s1$301S2]!#^k$FTS2^!#]i$2S2_g030RS2`!sC%nfS2aQ!s%Og00oES2bO1O1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO2S2rO3S2sQ!uC$Q!u>$Q2_Q!tw$Q2pO2S2tO3S2u!sH:oO2S2vO3!sE'!s<%lO2S2w!sY:iO2!sV3fO2!s71aQ!ua$2S2x!s9'bO2S2yO3!s$/Q2ZQ2yg031;S2z!si%g031gS2{!s1%2PS2|Q10!#5q%y!tH3!v}%qO1S2}O1S2~O2S30!sJ1}O2S31!s:'r!uM:nO2O3S3!u?+w!sk1kO2S3!tK2jO2S34!sp4hO2!u]1O3O3g0339S35O!#\4$2XQ2Y!uu$!sw%{!s+$!u`%:O2S36Q2t!uc3dO2!s1'cO2S37!vb+!sk57Q1U!#b+H!sMJ!s%5U!s%~!#gr%38O1S39!#bj?3:!sA=;!sA;!s$OS3<!{2$3=!z?0!w45!s%G!vV\Q!twE!s$D2Q2r!u79TO2!z/0!uS[!wS?>!tT,!#3x,!|K%]!s+$^Q1S!sG%!{L%mO2S3?!sR;!w]%!sR'g!#4E$!u/$3=Q2x!#3q6!|;d!x,+8!s+U8!s_[!s+A!|8&@O1S3A!wD;!sJ%B!sE?!s$d2!|,?!uvL!ts?S3!#oa$2Q30!t8;!sI$2S3DQ31!sJ23D!{f&!y^2C!zS+!yDK!t{%U!uM'!yAD!s%S!v$%!#4liEO1S3F!weD!tB%!}[$S3G!sc$2!#<U0~O1S3HO1S3IO2S3J!wI<G!wI%K!se&3HO2S3L!wT3K!x4&!wT2G!#4W'!wTA36!tl03IO1S3MO1S3NO2S3O!t=+33Q34!#;q1y!#3Y0_!sq1NO1S3PO1S3QO2S3R!#4\;!}5'O2S3S!ud'P!#AW-!t-'!t^/J!s/'L!s/'0Q2s!#4^6g033eg034QQ10!wl'!~O&Tg0352!t^,!xQ$19!s4&17!#F;%O4O3Q!#B;&!xf63E!xY'!y4=R!uX%UQ2x!x33!wK+e!ul/!wg72aQ3QO1S3VO1S3WO1S3XO2S3YO3S3Z!vN0!vj,WO2S3[!t#5!yd/t!vd'2!sF-?!vm1!vq$35O2!xr-!wa+Y!wu6[!s:5!ta&V!u_-3O!sK'!sB%MO2S3\!ss4!t{,31!{@0!xX,!wi33U!}eBS!w}&37!w=A3XO1S3]!xy$!sO:3]!uI/!|t4!v&43SQ!{z/!sN+\!u]0!sC%u!t;-v!wZ5!w^+!s$$3O2!s$5g01SnQ2YO1O3O3g00@?!s4$g02CNS3^!t+$!s+3g02ClS3_Q10f@O2f8g02DJQ10O1O4f4Q!s@%<O2O4f2!s_'!s:$:O2f6!s2&>!|M$4f1!t/1!sB$9O2f5!s2&=!sn$3!sF0;O2f7!s2&?!sn%O4g02Dh!tT$g02EFS3`g02EjS3a!s;'FUS3bg02G4S3cQ3cg02GTS3dQ3`Q!sL&Q3bQ!sB$Q3dg035SS3e!sB92H4S3f!sB;XS3g!#M|$67!vQ%KSS3hQ!#KJ'iQ1DO3S3jg02TZS3kQ!sD&3O2S3l!uE$L6S3mO7O6S3ng00^WS3oQ3cO1Q!tG9Q!tB&2ICS3p!st$!#5%%2S3qQ3kg02K0S3r!th&ZS3s!vs$jQ!sU&=!zk$!s3&8Q38!sb%tO3O4Q!tZ$8Q!tR+!vS8!s=<!ve8!u?@!v0'^O2S3uQ3kQ3l!tU'6S3vQ!v+GQ!ud$Q3t!uL';O2S3wO3!sv$!sB%!u{%u!sH&39!u{2T!u{%x!u{fnQ!x0JJMS3y!t\$xQ!t|8!wy+U!to&!u%+3AO2S3z!t|Mg037=S3{!wgVlg02IfS3|!tJ'TO2S3}!tH&!scB}g037aS3~Q3u!tz'7!vx[!x|Q!vy%!v_%<O2S40Q3zO3Q!y/@1UQ3@!w1'}!x|O!vyXQ!vt+!#AA&2S41!vyH41Q!vt~!vt6!vn$40Q3q!v^A1;!v^&41!v^~!v^49O2S42!vYI2!vY$!#4$$TO2S43!vdd!#5QU43!#5F1!wOO3}!{/84!#3$'8!wJ%2!wJ~!wJ33@O2S44!wJI4!wJ$i!w?~!w?<3i!w?Yu!{]4i!wK%44!w+6g038H!y+V!z[/VO2!~kL|!s['X!s[+O7O8!s$7g02LV!su,dO2g02M8f0f2Q2Ng01hZS45g01e^S46O2Q1`Q45g02Mjf0f2O2Q46O3dg02NV!tA$3f!~J$i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!$CR$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%Ai2B!s5$!t_%Bi2C!s5$!t`%Ci2D!s5$!ta%D!v@$!s%O2:g038lS47!#r}%48!#z2%!$3L'mf@O2f>O!#yz,wQ!sV,9!$#2'f?!$<_$!$##%!s]$=!s]-!t%'Q1Nf>!$;s$!t0'?O2f<!sQ-2SQ!t#-Q1Nf<f>O2!#we$!t-'?O2S4:f:!th/!#up&!t+$5f6!#xX&!st,Nf>f9!sm%4:f8!sc77!sc%7!#wS'n!uf+!sl/<!t[,T!u8$9!ss7=!ss%=!#wl'a!ss4^!sm':!u[$?!sm/LQ15f;!$KL'<!$KL'!#vt%!s+_125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0f<fCf;fJfBfQfIfXfnf_fPfefffmfWf^fAfHfOf7fVf6f]f5fdf4fkOKi2E7__arith!}s$Ei2F7__sat35!s7$Fi2G!s7&4!s7$G!s='H2H0!s2$Hi2I2H!sU%Ii2J3H1!s?%Ji2K3H1!s@%Ki2L3H2!s@%Li2M3H2!s@%Mi2N3H3!s@%Ni2O2r!s?%Oi2P2q!s2%Pi2Q3H33!s3$Qi2R3H32!s3$Ri2S3H31!s3$S!sk'T3H29!s3$Ti2U2r!u3%Ui2V2q!s2%Vi2W3H28!s3$Wi2X3H27!s3$Xi2Y3H26!s3$Y!tr'Z3H2!s`%Zi2[2r!tY%[i2\2q!s2%\i2]3H2!s3%]i2^3H2!tr%^i2_3H2!tr%_!s+$Li2`3H1!tr%`i2a2r!sR%ai2b2q!s2%bi2c3H1!tr%ci2d3H1!tr%di2e3H1!tr%e!s+$Ki2f3H1!tr%fi2g2r!t?%gi2h2q!s2%hi2i3H1!tr%ii2j3H1!t:%ji2k3H1!sM%k!s+$Ji2l2H!tq%li2m2r!wk%mi2n2q!s2%ni2o2H!tp%oi2p2H!to%pi2q2H!tn%q!s+$Ii2r2H!tm%ri2s1r!s1$si2t1!sH%ti2u2H!tj%ui2v2H!ti%vi2w2H!th%w!s+$Hi2x1H!s1$x!$Vl,!$IZ,2!$6}21!$R-$g039IS4;Q1D!#Hf$<O2Q1d!$RK%4;Q1F!s>%!#3L$S4>O2Q4=O2Q!s0%<!#5:$!s<11!$Wd,Q1\Q1XO2S4?O2e!$XY52!$XY0Z!#Zp&!sl-!sa&WQ1[O1S4@g039g!s3$O6Q1Jg03;KS4!$Zr&O6Q1G!sx$H!s+$K!tq%A!s3+6!tT9!$a$$3<:Q1IO1!tS412Q4@!#5Z%ei2y3HmspB012yi2z2!s2&zi2{2s!s2%{o").
Qed.

Lemma Z8_eqm : forall x y, x mod 2^8 = y mod 2^8 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H. Qed.

Lemma le1_Z8 : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = [Z_to_bv 8 v].
Proof. intros w v H. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z8_eqm. exact H. Qed.

Lemma av8_write_le1 : forall m A a n i (w : word) v,
  u8arr psegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr psegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof. intros m A a n i w v ARR Hi Hn E. rewrite (le1_Z8 w v E). apply (av8_write m A a n i _ v ARR Hi Hn eq_refl). Qed.

Ltac pb_store ARR a n A idx v RNG :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok psegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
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
  pose proof (u16arr_store_ok psegs _ A (avct fc dl n) (2 * idx) (wa (A + 2 * (2 * idx))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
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
  pose proof (u16arr_store_ok psegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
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

Ltac close_lens_set LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; FillWinModel.dsred; rewrite ?arr_len_set;
  [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

(* 1.4 (zl14-cmp): the GOT slots of _length_code / _dist_code (1.3.1: 0x29380 / 0x29388, lemma got_tables_cells)
   are gone; 1.4 made both tables file-static and addresses them pc-relative, so the walks read no GOT. *)

Ltac ld8ro TAB a n A idx v Ev RNG :=
  let RD := fresh "RD" in
  pose proof (u8ro_read psegs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) TAB (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD;
  let RV := fresh "R" v in
  assert (RV : 0 <= arr_get a idx < 256) by RNG;
  remember (arr_get a idx) as v eqn:Ev;
  zs; cbv beta; rewrite (bv8_small v) by lia; clear RD.

Definition dist_reg (ss pm : Z) : Z :=
  bv_swrap 32 (bv_unsigned (wz ss) + Z.lxor (bv_unsigned (sx32 (wz pm))) 18446744073709551615).

Lemma dist_reg_facts : forall ss pm, 0 <= ss <= 65536 -> 0 <= pm < 2^32 ->
  - 2^31 <= dist_reg ss pm < 2^31 /\ dist_reg ss pm mod 2^32 = (ss - 1 - pm) mod 2^32.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slow_kit ()) [] "#$},p%1p%2p%3p%4p'2g001_S10Q10g006QS11g00eZS12g026mS13f1O2S14Q12f1g00[gS15g003>S16Q!s%Og003cS17O1O1S18O1S19!s2%:O1S1;O1!s$5S1<O1S1=O2O2Q11Q14g02c4S1>f1g02cPS1?Q15!t/$!t#&@!s6$!sy$AO2S1BO2O2g03=Wg002`S1CQ1;O1S1Dg03<:S1Eg00VOS1FQ1Df2O2O1S1G!t=&2Q13g00DCS1HQ1DQ1GO2S1IO2S1JQ1>Q1Ig03>JQ1DO1!t6%2lKS1KQ1@Q!tM%L!sM$3Q1@O2S1M!sy%!sB$!s?'BO2pB1000S1N!s/'O!sN'!s\$Pg02m3S1Qg02mOS1R!t,%f1O3pB0000i202HapB0120S1SQ1PQ1Q!si'!t-+pB1!sF$TQ!to&5!v$&UO2S1VQ!tl,U!tl,?!sP$!sH$WO2S1X!tq'Y!s/'Z!t='!te%U!te,!t_'[!t_1W!t_3\f1g0185S1]g02kDS1^g02kjS1_!u{'O2Q1MeS1`O1S1aQ1Yf4Q!s3%bQ1N!z}$1SnS1cg02BbS1dO1g00@?S1eQ!s3%2ClS1fQ10!{7%gg02DhS1hQ10!sE$EFS1ig02EjS1j!s;'FUS1kg02G4S1lQ1lg02GTS1mg037=S1nQ!sQ&Q1kQ!sG$Q1mg02H4S1o!sB;XS1p!u#$2KSS1qQ10Q13O2S1rg02IfS1sg02ICS1t!sA$7O2S1uO4g02L6S1vO7S1wQ!t,9Q!t$$Q1ug037aS1xg0367!s9$!t6%!ye$yQ1DO3S1zO4Q1vO7O7S1{g00^WS1|Q1lO1Q1{O8g02LV!t4,mO2S1}g02M8f0f2Q1]g01hZS1~g01e^S20O2g00lGS21Q1~g02Mjf0f2O2Q20O3dg02NV!uc%f1O3O4S22i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yn$4!sr$!}Z&f0O2S23Q1>f0!yw$O2S24!#38$Q1>f1!s;+5!z9-4f0Q!~6&EQ!~^%:O2O1O2f7O2i257__arith!tM$5i266__sat3!s6$6i27!s6%1!s6$7i28!s6%0!s6$8!s<'9!s<%2!s6$9!sb':1R!s1$:!tt$!#3T%!tu&g00hDS26!#7=$f6S27Q15g00\ES28Q!s%~!s%~Q28!#7K&29O1S2:O1S2!#8E7!s$~!s$+S2<!xk33O2S2=O1O2S2>O2!yw'1Q12g03?3S2?!#5g&5Q!u0$2S2@O1S2Ag02dSS2BQ1C!#9s$2Cg00CfS2D!t4'!t1$5O2S2EO2f0!zM%F!#6h$2FQ2!#5<$21!~z%eSS2GQ2FQ1BO2Q2GQ27Q27f5Q15!vd%2f4O2!sD$S2HO3O2i2;1z!|%$;Q!yQ$f4!u8/Q2AQ2BQ2CQ2Df0!su$!uw44O2S2I!uN%JO2!tq%K!tq&K!tq0!ta$K!tl&!tN$!tI/g02cmS2LQ1D!tC&!t8%2=O2S2MO2S2N!w#%!ss'f0!u`'f4!uL&OO3!sz/Q!su$!wk%P!sa/Q!t6-!vv%!sq&!sg+g02gSS2Q!#>i&!s%P<!y^CR!s,%S!#6]$2Tg02h4S2U!to&1@Q13O3S2VO1!u&'SQ2Dg02[hS2WQ1@g02hMS2XQ!sk+Y!xc&!s6'ZO2O3!#<`%2[g02hjS2\!sF,]Q1M!#5d'Q2Z!wz&Z!#<'%!s`'^g02iQS2_!s`,`Q1>!tr&!#A&$!s4$!sh%2!sh$3!sh/ag02j8S2b!sh,cQ2V!uO'Y!ub$!sS'dg02j^S2e!sS,f!sS-ZQ2S!sS,g!sd$!s=$10Q2Q!{['GQ2DQ2Gf:Q1WO2f1O2Q2S!s/&1W!s4&Q!w5+2S!w5&hO1S2i!y<-!sr-;!sr%2!sr'2!sr&S2j!sH$W!wi$XQ2j!sF$!wS&!s3'!u&'Q2\!s;'!#Ae%2SO2S2k!wP-G!tI3<!tI%3!tI'3!tI+l!se&m!x'&m!t=&!t;'_Q!sI&!sD$!u]$2S2n!w{&2S!t;6=!t;%4!t;'4!t;+o!t;&p!xV&p!xV0Q2bQ!sI&Q2h!vb'X!t,3>!t,%5!t,'5!t,+q!tw&!x{+Q2eQ!s<'!sx,!u#4?!sx%6!sx'6!sx+r!sb&r!sx,XQ!s<'!sr8@!sr%7!sr'7!yG0!yz$fA!s|&!y>&fB!xm/fB!wH&Q2G!s2+!xk-!s:&Q!x_1fC!vy&s!wp&s!s`&!x6+!sH&Q!x&1fD!s^&t!wY&t!wY3!sH&!wX/fE!w/6!s;'!w--fF!uz%F!v\-!s:&!sG&G!v5-!ve0H!ve%?!ve'?!ve+!#58'W!}%&uO1S2v!tC'!sj-!#@g$f@!sj'!~i$w!w2&1W!x9$w!sJ$!w3$!s3,!|y0!s;%Q1X!|n1!t6-J!t6%A!t6'AO2S2x!yX&y!wV&y!t&&!|f-!sI%!}{$W!|f&z!#5c&W!t33K!t3%B!t3'BO2S2{!t3&|!x'&|!|^5!sI%Q2u!|^-!s}-L!s}%C!s}'CO2S2}!tg&!|V1}!sp3!to1M!sp%D!sp'DO2S2~!sZ&~!|N0!s<&!sj5N!sj%E!sj'E!xd'!y7&!sK$O!sK%F!sK&!|U+!sE&P!sE%GO2S30!|g/Q30!sW$!x[%!s3+!x[/!s;&!|j2!t#&Q!t#%HO2S31!sN$S32!x-%3!tY%!xL/!sI&!|}2!sq&R!sq%IO2S3!#7f%34!x2%34!x24!sI&!#5j0!sn$S!sn%JO2S35!sK%!w{1!s<'!#5S/!sa$T!sa%KO2S36!sK%36!wl/!s<'!s[/U!s[%LO!#4}/V!xS&!}:&fW!|q/fW!sD$!w;$!s2+!#4}-!s:%!|n2fX!s<$S37!w#&7!s`&!#4}+!sH%Q!|A1fY!s^&8!vl&8!#4}3!sH%!{w/fZ!tQ&!#4}/Z!sN3Gf[!uu%[!#4}-!s:%!sG&\!s3'f5Q1]Q1^Q!#VK%!ux%1XeS39O1Q24f=!sG0!zV'keS3:O1S3;!v++f!uA$>f8!sK&S3<fEQ!sm$!sI+@O2S3=Q1>!#9u%O2fMQ!so%>!sL,H!so%H!so+?fU!sL&@!sL,P!sL%P!sL+Af]!#XD$3B!sL,X!sL%X!#Cq%S3CQ1VQ1ZQ1[Q1\Q1aQ1YQ10!s%Dg01=6S3DQ1dg02n3S3Eg02n_S3F!#IH$oHS3G!s1$301!#QQ$FT!#KS%S3Hg030RS3I!s@%nfS3JQ!s%:g00oES3KO1O1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3!}M$TO3S3UQ!t]$Q!tX$Q3HQ!t?$Q3RO2S3VO3S3W!sH:QO2S3XO3!sE'!s<%NO2S3Y!sY:JQ!tr$2S3ZO3!s;'!}^$[O3S3\O3!s$%g031;S3]!sm%g031gS3^!s1%2PS3_Q1!#4}%!s_%`!tR1JQ3SO1S3aO2S3b!sB'T!s/'V!s/'X!tu:OO2S3cO3S3d!t#1MO2!s1'LO2S3eO3S3f!u+'!u0&39S3g!{Z$!xj$Q3E!tPOY!vo,Z!uT&h!t''Q!v0'Q!uh,!s_+b!s_,!xB+W!u51PO2S3i!s:'c!s/'Y!sl-!uH$j!uH/O3Q!uE&1cQ1dO1!s9$!#a=,NS3k!se$!s+-!#aO$5O2f3!s2&9O2S3lO4f2!sI07O2f4!s2&;O2S3mO4O4f1!st66O2f<!s2&:O2S3nO4f<!sI08O2S3o!sL+<O2S3pO4O4O4Q!#bx%Q1i!#`x8!s=8g035SS3q!sY9!#aj?zg02TZS3rQ1r!#aO&6S3sQ!#aJ'!se@!#c3$!uG$tQ3rg02K0S3u!{j%6ZS3v!t4%!sP&2!v0$wO3!s6'8Q16!#[h,3x!}-%yO3!t['8!tX,!v1OQ!v+XqQ!}h&S3zQ!v23{!v2I!ut$Q3y!uY&3xO2S3|O3Q3r!sB'!v3$3!v3'16Q29O1O2O3S3}!v8,!v;%!v8'~!v8$40!v8f!xKIg02JMS41Q10Q40Q!u971!u9-!x%&42!xK+19O2S43!u#On!wzVrQ1s!tU,!#:6%44!tC&!scA44Q1xQ3!#j1+!vq[!y2Kt!xt?!xR'5O3Q44!vVf!#mGC!ut2S46!uw~!w7$!{m=28Q18!uw%7O3Q1u!uw8!uFB3rQ!xi+O8!s$/Q1}Q2!#kS$!#l#$!s2%!#aa$4i2<4__x!#cT$<i2=4__x!sB%=i2>4__x4!s4$>i2?4__x5!s4$?i2@4__x6!s4$@i2A4__x7!s4$Ai2B4__x8!s4$Bi2C4__x9!s4$Ci2D5__x1!#v'$Di2E!s5$!#oJ$Ei2F!s5$!t]%F!uR$!s%C2ug038lS48!#GA$S49!#J+%3!#J+'f<O2f:!#It-hQ!sV,:!#O+'f;!#Z{$!#Ny%f<O2S4;f9!s`-!t+'Q27f:!#ZW$!t3';!#Yk$!sQ+!#F1'4!#F1$4!#H;&!t@'f7!t9,;!#[D$!sc55!sc%5!#G<&4<!sf,;Q2DQ4;!tD0!t$&f8!s8'!s+J124!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0f;fBf:fIfAfPfWfHf^fgfOfVf@fGfNf6fUf5f\OC!#sj&G7!#sj$!#sK$Gi2H!s7%!#s@%H!s='I2H!sI%Ii2J2H5!s2$Ji2K3H1!s?%Ki2L3H1!s@%Li2M3H2!s@%Mi2N3H2!s@%Ni2O2r4!s2$Oi2P2q!s2%Pi2Q3H!#tu%Qi2R3H27!s3$Ri2S3H26!s3$S!sk'T3H2!s`%Ti2U2r!#u|$Ui2V2q!s2%Vi2W3H2!s3%Wi2X3H!}3&Xi2Y3H!}F&Y!tr'Z3H1!ul%Zi2[2r!sR%[i2\2q!s2%\i2]3H1!tr%]i2^3H1!tr%^i2_3H1!tr%_!s+$Li2`3H1!tr%`i2a2r!t?%ai2b2q!s2%bi2c3H1!tr%ci2d3H1!t:%di2e3H1!sM%e!s+$Ki2f2H!tq%fi2g2r!v~%gi2h2q!s2%hi2i2H!tp%ii2j2H!to%ji2k2H!tn%k!s+$Ji2l2H!tm%li2m1r!s1$mi2n1q!s1$ni2o2H!tj%oi2p2H!ti%pi2q2H!th%!sP%Ii2r1!yB%r!#Vn,!#[&0!$'e%g039IS4=!$-D%S4>O2Q2X!#uA%4=Q2C!s>%?!#l2$4@O2Q4?O2Q!s0%>O!#q#&!sy$BO2S4AO3e!tF-!#rg,2PO!#qX'!sM&Mg03;KS4B!#r>%O6!#v2-Q2N!#3'$B!s3+6!t%->!sq,S4CeQ4CQ2JQ10Q1]Q10f0O!#t_%!#~&-2E!#BD$Q2TQ2[Q2]Q2^Q2`Q2aQ2cQ2dQ2fQ!#nN5DQ2Df>!#v9$f8O2!#nL,!#^90Df?!sL&9!sL$2O2S4D!#^@/4D!#Vh'G!s3,!#^@-!s;&!#^@6Df@!t-&:!t-$3O2S4!#fs$S4!#yI%4!#f\$!#^G-!sI&!#^G6DfA!sx&;!sx$4O2S4!#g9$S4H!#Z`$4H!#^N3!sI&!#^N3DfB!su&<!su$5O2S4I!sR%!#^U0!s<'!#^U2DfC!sh&=!sh$6O2S4J!sR%4J!#^\-!s<'!sb/D!sb&>O2S4K!#ls,!x9'7f0f8!x&57f1f9O2S4L!ws1L!ws/L!ws7L!ws97f2f:O2S4M!vj&N!wd&N!wd5M!wd97f3f;O2S4O!si&P!wU&P!wU5O!wU67f4!#=N$Q!wF8Q!wF67f5f=O2S4R!w7&R!w70R!w707f6f>!v}3Q27fL!$$:,K!w26Q27fM!sJ-LO2S4S!w?1S!w?/S!w?7S!w?:Q27fN!t+-MO2S4T!va&!$:?%4U!wL5T!wL:Q27fO!sv-NO2S4V!sv&W!wY&W!wY5V!wY7Q27fP!ss-OO2S4X!wf8X!wf7Q27fQ!sf-PO2S4Y!ws&Y!ws0Y!ws1Q27fR!s`-Q!x$0fM!wl1fN!wU/fN!wT,!s2+!wS-!s:&!#uf2!zv'!$#{%4Z!w;3!sH&!#uf2!#c~$S4[!v{&[!#gg3P!vz4f!{K7f!{J5f!{&%f!{?/f!{>/fS!v5/Y!v52Z!v50Z!v5-Z!v56Z!v58[!uU&\!v5&\!v54[!v58!sN%S4]!v5&]!v54\!v55]!v57]!v55^!v5%^!v5/^!v5/_!s3'f5Q3:O1Q11Q!$<#&!u|&3;Q!#j7$!sE&!#j,&!sE'>Q3?Q3@Q3AQ3BQ3CQ!#LDF!s%+!#c'2!#dq'!s%/aO1S4^O1S4_O1S4`O1S4!s:$bO2S4c!#dv84aO2S4d!#gH14^O2S4e!#c%3dQ!#f~+!#cqA!tq'4b!#A~$f!t1+!tY+4d!tb:_O2S4g!tb,!#gE4iQ3e!#d/0!#d1+!vK3!t''4cO3S4h!tK<4e!t@,!#f{'cQ!#fY+!uh84f!s/'!t$'!u;&`O2!s@'g!s/'!vp+!#l@4iO3Q!#fS2!uJ4!tL+^!s+$_Q1!$Ev%4iQ!#lU-!#lJ'j!sQ&4iQ3[!s{0!vE-f!t#-[!s/'XQ3ZO!#h#8O!#h',Q!#g~43of4Q3p!#gm,3nf6!#fm%>O2!#gc53lf5!sG&=O2O4f3!s?'mf7!s?&?!s`%!#gLZ!#]<L|!#ZC53wO3Q47!#b]e{!#h&N29O2S4j!t_-}Q!#b2~!#b2,3t!#azG3t!#az~!#az4!#eh%1!vB,3~O2S4k!$Nl&!#={&O3Q!#hF93yO3Q3t!#ep~!#ep1!#lQ&2S4l!#epHl!vt~!vt<1uQ44O3S4m!vT642O3Q4l!vTN!#d}~!#n&-!s+$4k!u;'!#o+$<O2Q4jO3!#gs%!uG70!#e><!xus45!xeI5Q1xQ1y!xed!#r\Vy!#rQ1!wJJz!#o}3y!w8%45!vyO!#jUD47!vb+!sr'n!wmkg03?P!yT,15Q2RO1S4nO2S4oO2!x2$m!x2ImQ1xQ4o!x2-!~HB3r!#6k+!#k~2!#l-H!#k~$!#kv$!#kn$!#kf$!#k^$!#kV$!#kN$!#kF$!#k=$!#k4$!#k'$i2s5__x1!sw%si2t!s5$!t$%ti2u!s5$!#le$!xZ$!s%M!#hv'6!#i^+?O2!#Vq$p!#HB'!sM+8Q!s</!#i^+!#O-%8!#O-,9O!#km,@!#k?:6O2Q1>f!$8^$O2S4q!sz/f6!#Xv$!sm'AO2f8!#lY-!sT/DQ2Df<Q4K!tK3B!s\2!tK+!$i&$fA!$eg&2V!#n2'!s{'!#UT&1@f;!$@Q$!#KO+!v0$AfBO3!sy$!s|$2?Q4nO1Q27f;!#X3$r!#Md%rQ4n!t4%!s^$=f>!$Vb$1!#loL!#m/~F!s+$s!s+$t!s+$uf0f8f?fFfMfTfZf7f>fbfgfhfEfLf[fSf=fDf4fKf3fRf2fYf1f`fcOJ!{d$!#l9$I!#gn$!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!$a~$S!sJ-T!s+$U!s+$V!s+$W!s+$X!s+$Y!sz-Z!s+$[!s+$\!s+$]!s+$^!s+$!#k>%!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!#jn%!s+$!$fM$g!s+$!$di$i!s+$j!s+$!#jJ%!s+$l!s+$m!s+$n!s+$o!s+$!$f}$!#j$%!s+$r!yJ-A!#i{,Df7!#aa%1!{w%sQ!#iU0S4t!yh&t!$]V34t!$_D17!}G-!|y$BO2S4uO3O2e!tO1BQ2CQ4sO2S4v!t-&v!t-5v!#iR%!sh%i2v2Eu!uE$vi2w1!s1%wi2x1E!s1$x!$^d&IO2g03@3f4Q1LQ1OQ1SQ1T!$=m6!$od%!#LA&!#L9'1g!#JyC!$#Q\s!#9R&=O2!#=v5{!#82B!sb$!#Vu$2f!sm&2Q!$ka2f;f9O!s^%!|+%!#pz$!#q4$8!s2-!$jq%O2O6g03A[Q2>Q2<!va$B9Q2>f0O2O6i2y2Rx!sQ$y!x:/g03Cbf3!#lR$w!x:&w!x:5w!yB23!yB-2!yB&!xU&z3Hpm!ua$zi2{3Hss!s3${i2|2!s?&|i2}2!s>&}o").
Qed.

Lemma tally_b0 : forall dv e, dv mod 2^32 = e mod 2^32 -> bv_unsigned (wz dv) mod 2^8 = wrap8 (wrap16 (wrap32 e)) mod 2^8.
Proof.
  intros dv e E. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. unfold wrap8, wrap16, wrap32.
  change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  change (2^64) with 18446744073709551616. change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1 : forall dv e, dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (Z.shiftr (Z.land dv 18446744073709551615) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e E. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. unfold wrap8, wrap16, wrap32.
  change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2^64) with 18446744073709551616. change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_dd : forall dv e, dv mod 2^32 = e mod 2^32 ->
  Z.land (Z.land (dv + -1) 18446744073709551615) 65535 = (e + -1) mod 2^16.
Proof.
  intros dv e E. change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_sx16_inc : forall v, 0 <= v < 65536 -> le2 (wz (bv_unsigned (sx16 (wz v)) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. apply le2_wz_mod. unfold sx16. rewrite !Z_to_bv_unsigned. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_swrap16_inc : forall v, 0 <= v < 65536 ->
  le2 (wz (bv_swrap 16 (Z.land v 18446744073709551615) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. apply le2_wz_mod. rewrite Z_to_bv_unsigned. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_sx16_wz : forall v, 0 <= v < 65536 -> le2 (sx16 (wz v)) = le2 (wz v).
Proof.
  intros v Hv. apply le2_wz_mod. unfold sx16. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1_mod : forall dv e, dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (Z.shiftr (dv mod 18446744073709551616) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e E. rewrite <- (tally_b1 dv e E). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma tally_dd_mod : forall dv e, dv mod 2^32 = e mod 2^32 ->
  Z.land ((dv + -1) mod 18446744073709551616) 65535 = (e + -1) mod 2^16.
Proof.
  intros dv e E. rewrite <- (tally_dd dv e E). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma le2_swrap16_inc_mod : forall v, 0 <= v < 65536 ->
  le2 (wz (bv_swrap 16 (v mod 18446744073709551616) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. rewrite <- (le2_swrap16_inc v Hv). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.
