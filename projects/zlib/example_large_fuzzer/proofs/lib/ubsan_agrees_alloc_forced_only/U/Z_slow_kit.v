(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Export Z_slow_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_slow_kit () := KReplay.lz_vm "#$cFI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!vXsU:Z_slow_kit4SINV!tR25Logic3and!tKw6Z_drep4DREP!t+}doutC!z1~ate7ds_strm!{@tP!wf-3Box!{4/!wg%Peano2le00C!yU<length!uz~tate:cs_out_rev!t8s3Lib4Step8rw_cells!t0w5Image5usegsC56Stdlib6ZArith6BinInt1Z3addC!#39?;bv_unsignedC!x~~t4r_sp!#4J=Z03!#36~t:!s/$frame!wUxFrame3stk!t+}5munch!vD~it6!s/$W!u:~wmono!t-w3Mem7mem_in!~1yExec3evt!wG~it=!s/$post_gen!u>w6MState2MS!u?~it5slowR!#4'@7Z_to_bv!~W~it:Z_SLOW_EPIK!#@AB2!tXs6Common8PropExec7seg_romC:!uh~3KIT8!s3$di!yYt!#@8'3!t'x!yX0c_lo!#:z;2le!#;><sub!tju<Z_defl_iface<!ym&STACK!{MAD!#<R,_in_range!#;Q?1!ul>t!t;A:bv_modulusC!#GD68eq_ind_r!{Q~!{Q$6v_addi!t|A9bv_!v7%!#K:F1K!#LmC1!vv@2!woB!#4>%_obligation_1!#K&72eq!#F[3!#3U+4prod!#NH-!sF81!sf=list00C4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!tS<3nat!#OQ-!sE71!#60C1!zLEextract!#QN?1!ubK6BvBase@le!uU%_to_wor!#F:~it4r_ra!}I<9add_assoc!}#86!}#%!#B1wCells6c!xW%!t/|4cell!xz4!{o,1!#CUz3le8!t&{8load_u64!#DZwStep@!#Oe&!}D%atK!~NA2I!x0~ell00!y9~!y9$5!}<~it5r_s11!t1~!t1&0!#3R~t4r_s9!t0~!t0%8!t0~!t0%7!t0~!t0%6!t0~!t0%5!t0~!t0%4!t0~!t0%3!t0~!t0%2!t0~!t0%1!t0~!t0%0!#6zA1!#=5|7cell_atI!#BH?0!tO}5csize!#@&;sym!#<Rz2w!#Al<6of_nat!#<l{=wa_of_!#V`&!ut78eq_trans!tS|D!#O]'!#Jx&!#egC6!sK'!#G685Riscv7Prelude4sex!vat!#O/29b_add!t8w3Lib8StepFast<sf_load_goal!t8~st;sf_evt_step!},x!#g2$mkR!#5-~t4r_gp!t0~!t0$t!t0u!#\/&5dl_AsK!{O@5Instr5instr06!sRHmsize04!#8?<bool01K!|oItree02!sSO1!#TeY:fetch_wordI!u2A0!uRB2!tPZ8is_ecallI!wZM0!#4WADecodeC:d!s-$_any!~9~st?sf_install_loadK!v$Y>machine_result01!v0A3Sem4core00K!sOJ1!#8/H9bvmap_setI!#[SY!u@'!$,5%!#6W~t;sf_pair_eq1!t7~st8sf_congT!uE~!uE02!#>a{@!#>X&lit_self!#Ah;7add_0_rC!yyD5alu64!#6+Galuop!#F}t!#?&28alu_addi!#8=M8!#A_En!#B+Enot!vQE2w!zpx!#vk%6ret_pc!usN4!#@#|;stk_releas!#pP<>p!#y}$_nonneg!#px<pow!#j@74True00!s_<:pow!t'&!#;5;:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vh$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKin!#?-=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!slF!#of<!v`%1!wG<8B!um&!sH6!zT-CZ!sT$Checker_sound!sXA=!sX0C!z+<4f!#n3~s:!#iP$!#VX$!tR4;ZifyClasses;rew_iff_rev!sQB5mkrel!#TZ8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!zrI!#9Uw4Exec8evt_done!#qW9x0!#zb:x!$Fe~dl_S!#PJ~_Aw!t,~l_Ap!#;;<mul!tJ~l_Ah!t,~l_Ab!t,~l_NO!zH83and!{mu!$2Q0SKret!w~=op!xC=6modu!$36=3b2z!sC=ltb!sC<4lxor!sD<8ltb_spec!#=D;8BoolSpec!$Ld3!vw%9False_ind!#AZ<div_mod!sf83no!vR>div!sC<=mod_pos_bou!tL>!sM$neg!sM25!#6s$PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#;r?!#Cz/3!#7NC5Psatz06!sOK!#?J>3P!#\S$!spI2!sOK5!sOK7!v8N2!sRN!#DBF5!sJF3!#;|H!sqG7!#CND5!sIE7!#;j75!|i$!#GP7!v@;!y+D2!sGC!#EoE6!#?4v7ZBridge<zb_lxor_sign".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [comment removed for export] *)
Definition Z_SLOW_HEAD : Z := 0x1a134.      (* [comment removed for export] *)
Definition Z_SLOW_AVAIL : Z := 0x1a114.     (* [comment removed for export] *)
Definition Z_SLOW_LTAIL : Z := 0x1a714.     (* [comment removed for export] *)
Definition Z_SLOW_TAIL : Z := 0x1a750.      (* [comment removed for export] *)
Definition Z_SLOW_EPI : Z := 0x1a994.       (* [comment removed for export] *)
Definition Z_SLOW_TRAP : Z := 0x1a9d0.      (* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Definition slow_frame (fj : list byte) (r : sregs) : list cell :=
  [CB 8 fj; C8 (wz 4097); C8 (wz 4294967295); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition slow_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
   (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

(* [comment removed for export] *)
Definition slowR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (18446744073709551615 - (dl_As L + 2504))) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (18446744073709551615 - (dl_As L + 212)))
      (wz 18446744073709551615) (wz 261) (wz 31) (wz 3) (wz 32) (wz (dl_As L + 2504)) x28 x29 x30 x31.

(* [comment removed for export] *)
Record slow_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkSctx {
  sc_lo : lo <= bv_unsigned (r_sp r) - Z_SLOW_STACK;
  sc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  sc_lay : dlay_ok L;
  sc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  sc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  sc_relro : relro_clean me;
  sc_din : din me L inp }.

(* [comment removed for export] *)
Lemma dout_munch : forall W m m' L rest0 c, dout m L rest0 c -> Box (length (cs_out_rev c) <= length rest0)%nat ->
  munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_NO L) (Z.of_nat (length rest0)) -> dout m' L rest0 c.
Proof.
  intros W m m' L rest0 c D [R] MU WM DJ. unfold dout in *. eapply u8arr_transport; [exact D| exact MU| exact WM|].
  rewrite (outv_length rest0 c R). exact DJ.
Qed.

(* [comment removed for export] *)
Definition SINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -128) (slow_frame fj r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

(* [comment removed for export] *)
Definition SK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

(* [comment removed for export] *)
Definition SKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz code) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_SLOW_EPI) fc None m' (seg_rom usegs)).

(* [comment removed for export] *)
Definition Z_SLOW_HASH : Z := 0x1a15c.
Definition KH (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  SK L flush rest0 lo r fj F fc me Q Z_SLOW_HASH X.

(* [comment removed for export] *)
Definition Z_SLOW_DECIDE : Z := 0x1a2ac.
Definition KD (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_match_length X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_SLOW_DECIDE) fc None m' (seg_rom usegs)).

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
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

(* [comment removed for export] *)
Lemma slow_epi : forall (dF : deflate_state) (code : Z), SKret L flush rest0 lo r fj F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slow_kit ()) [] "#,krp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000g001_S10g002=S11g002`S12g003>S13Q!s%1g003cS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Og004HS1<Q11Q12Q16!t1%=O1pB1000S1>g004jp,1Lp,5flushp,5rest0p,2lop,1rp,2fjp,2mefAf0O9g006LS1?g006gS1@f1p,1LfBO3Q!s;$8ES1A!s;%!sr'g009cS1BfBO1O4!sM%;JS1Cg00<mS1Dg00=GS1EQ!vS$=gS1FQ!sU&1O2Q1EQ1=!ss'O2S1GO2O1!sn%?QS1Hg00A3S1If1g00BSS1Jg00C0S1KQ1:g00CZS1Lp,1rO1O2S1Mg00E<S1N!wG$!v|$OO1S1PO2S1Qg00EZ!ul&1rO2S1R!u''GBS1SQ1If1!v=$Q1Q!s@'H`S1Tg00J@!uo/!vc+O4S1U!vc%1!vG'KdS1VQ1I!s=+g00MDS1W!t/$O2!s$/g00NdS1XQ1Ig00PAS1Y!wb%1Fp,2fc!wI$CfBp,3inp!tM22meO:g00QlS1Zg00SJS1[!xb11rfAf@f?f>g00TmS1\Q1:fBO2f=f<f;f:f9f8f7f6f5f4f3OCp,1FQ!sL$g00USO2S1]!tX$g00W;S1^Q1;O1S1_f2g00W]S1`Q1IO1O7O3f0Q1@f3!u&$D!v+$Q1Af4!vW/Q1BfE!yC&Q1CQ1D!xs$0Q!y/%E!y/'!xw'Q1HQ1If4Q1QQ!wu&Q!wp%4!wp0Q1TQ!wO'4!tI&!wJ,!s8$!wE$4!wE1!tq&5!tq3F!tq=F!tq:5!tq55!tq<5!tq45!tq+5!to1XQ1IQ!y+7GfF!y+=Q1ZQ!xz6EfDfCfB!xO%fFO2!y4'!x}1!xu'!xh%Q1_f6Q!xV2Af7!vS3H!vS=I!vS:8!vS58!vS<8!vS48!vS+8!xD4!tR4J!tR:9!tR59!tR<9!tR49!tR+9!w}HKfJ!w}TIfHfGf!}N&fJO2!x7'!x,1!w}5:!w}3!v44L!v4:<!v45<!v4<<!v44<!v4+<!w^2!t+$=!t+5=!t+<=!t+4=!t++=!w8FOfN!w8TMf!wp$!w8&NO2!wJ'!w@1!w85>!w83!uf$?!uf5@!uf<@!uf4@!uf+@!vj0!so$A!so<A!so4A!so+A!vUDSfR!vUTQfPfOfN!vU&RO2!vg'!v]1!vU5B!vU3!uQ$C!uQ<D!uQ4D!uQ+D!v@-!sX,E!sX4E!sX+E!v%BWfV!v%TUfTfSfR!v%&VO2!v;'!v11!v%5F!v%3!u:,G!u:4H!u:+H!uj+!sD,I!sD+I!uV@[fZ!uVTYfXfWfV!uV&ZO2!uh'!u^1!uV5J!uV3!t~,K!t~+LO2g00YEfMf5!s1$ZoS1afM!tU%3inpO3g00\L!s7,!#F_6mep,3CTXO7g00]oS1b!sD$g00^KS1cQ1Mg00^hO!#Bh$`TQ1:Q!#E#+!vl$bg00aGS1dQ1M!sL$aeS1e!s`%bAQ1:O1!se&bjS1f!#Hl$cHS1g!v9%Q1QO2S1hg00doS1iQ12!#J='eWS1jQ!#J@&kO1S1lO1S1mg00f<S1nQ!s1%_S1o!#Jx,j!s%'!s_&pO1S1qO1!s4%rO1S1sg00g=S1tQ1mQ1sO2O3S1uO2S1vO2!tr%h0S1wg00hJS1xQ1<!#C_%yQ1;O2S1zg00hjS1{Q!s9$Q1<g00iJS1|Q1=O1S1}Q1yg00ijS1~Q1IfQf0g00joS20Q!s%7g00kN!ts%!s$,S21O4g00kmS2!tf&lOS23!#EV$m8S24!s1&VS25f0O1O4S26O2S27Q1_i201xi212bsn10112000021012100Q1hO4Q!u7+!t-'nVS28!xQ'S29!sM$S2:O3i221bpB0122S2;Q!x;$!x3'JQ1QQ1v!|s$2;g0108S2<Q1MQ1PQ1sO3Q1wQ10!sO$MQ1N!#NS$2S2=!sb'sO2S2>O3g010[S2?Q10Q2=!sZ$wQ1z!tw,1<Q!v{$Q!vv%!#3I&0O2S2@Q21O4Q!us$!uh;!uA%31z!uA$3!u>$<Q1}O1S2A!u}$}g0117S2Bg012XS2CQ!v0+1S2D!{b$2A!tf;f0!tN@S2E!tQ&41o!tQ$4!vi&!t3'!ss$!t&1!wc$!uY%F!sl&G!sl$!wU%g0149S2HQ1zQ2:O2!se&2:!sJ$eQ!yG$Q!yB$Q25g014SS2I!uL-O!y}$15oS2J!s=/6!w'&Q!xV&2=O2S2K!w+$g017PS2L!sF&Qg019:S2Mg019ZS2Ng01;;Q21p,2fjO2Q2MQ2NQ2C!yI'o!}Z$!#Ui-OO1S2!s'$PO1S2QO1S2R!#B_$O1!sf:!s%tqO1S2S!}?3!s$IS2T!t{2g01<\S2U!yU,V!sB/>?S2W!sB,X!sB/?bS2Y!sB,Z!sB/ADS2[!sB,\!sB/BfS2]!sB,^!sB/DHS2_!sB,`!sB/EjS2a!sB,b!sB/GLS2c!sB,d!sB/HnS2e!sB,f!sB/JPS2g!sB,h!sB/L2S2i!sB,j!sB/MTS2k!sB,l!sB'Dg01O6S2mQ2NO1O3!s$AS2nQ!#6l9!s%~!s%~!s%~!s%L!{kFo!s95p!s95q!s95r!s95s!s95t!s95u!s95v!s95w!s95x!s95y!s95z!s95{Q2DQ21Q2KfAQ2HQ1<!zQ$Q22!zg%O2S2|!#70%!sA%g01OVS2}Q2nQ2{O2Q2|O3eQ2Hg01Q8S2~Q21O2S30Q1wQ!s4$g01QWS31Q2DO1O3eg01S7S3!#=?$1SSS33!#<+$g01TnS34Q2{O1S35O2S36O1Q2Kg01UNS37Q2=Q36g01W5S38!#<J%!s:$!u3$0Q2=O2Q32Q10!s:$=!s2&!#=F%JQ1PQ35O2O2!sE$!#=p&35O3O4O4O6!s-$<O6Q2>f0O6i251HpB2125!#>a,K!s/$hO2S39!#>l%g01WSS3:!#>~'6g01YAS3;!sR%g01YfS3<Q1m!s7$u!~7$3=g01ZQS3>Q1h!sA$uO3O6!#;}1g01\;S3?Q1IfPQ3=Q21Q1}Q26pB0121S3@O5!#<<$3A!#;p%!sg%!s5$Q1zeO3g01]eS3B!#J::bfa!#b[>1_NS3Cf`!u@%`lS3D!#5,$g01bNS3E!s4%f_f^f]!#b7&1d0S3Fp,1LO!y$$G!s?%!#J~&O2S3H!#A+%aO2S3If\f[fZ!#K:0Q1c!#;j{!s%-2T!|&3!s$US3JQ1JQ!ui'Q!#ID2!#IM15O1S3KO1S3L!sr42S3MO2O2S3N!z6,!t#9!s%2!t,+3!#JW&3OO1S3PO1S3QO1S3R!t<5O2S3S!t7@j!s+'kO1S3TO1S3U!sd%S3V!u#%WO2S3X!w|,3JQ3W!t&%Y!s<&3JO2S3Z!#Aq3jQ18!ur/[!sH,2S!s9%\!s[14!sQ']!s>-8O1S3^O2S3_!t?'MO2S3`!#Qk&OO!#io+!uS7!va-!uL$1S3aO1S3b!s2%c!vR/S3d!#RK'Q!#RK&Q1nQ12!tX&e!zw-!wl5!w{5!sA5!#9?,S3f!tL-!s9&g!s95hQ1tQ3eQ3hO2O3S3ig01eOS3jg01f;S3kg01fgS3l!ty&!y4%m!ty$4O1!sd$!s4$!t'$!si$nQ1n!s;&1!yl,o!sQ-f!sQ%Q1uO5S3p!sP$!{E$qQ1Zg01gGS3rQ1;Q!s+@g01h4!#QV$3s!#JJ%RO2Q3sO4!s5&XO2S3t!s8/]O2S3u!sm'!s]&Q3[!s^&S3v!sQ'Q!#4b&O2S3w!tM1!s^+S!s^+x!t/&\O2S3y!sO4`!sO+zO4O4Q29!uM7!u='V!sT+{!sg'HO2S3|!s~4]!sP+}!uZ+_O2S3~!u$:Y!sW'40!sU&ZO2S41!tQ3T!sN+2O4!u%$1_!wV=!s\'W!s\+3!t?'GO2S44!tV4\!sP+5!w8,E!w8+46!u6:X!s^+7!tB&[O2S48!tX3U!sN+9!w7%!se$1hO2S4:!u9>Q3N!s`+!#Q8%Q3IO2!sM4_!sM+<!w@+^O2S4=!s~:Z!sW+>!sU&YO2S4?!u03!yj+4@!w@%O4!#457!~[$3cO1S4A!~1+2S4B!#3n4O7S4C!#C6%11Q3eO1S4DO1S4EQ22Q4DQ3iO2S4F!#CA$4Eg01haS4GQ1IQ3dO2Q4FO3d!#C<$icS4Hg01jCS4IO2S4J!sZ$!s9$cS4KQ3iO1Q4I!sW%!tA$xg01kcS4LQ10O2S4MO1S4N!tI$MQ1{Q!s?$Q3pQ3qO4O2S4O!tW&Ng01lOS4P!s{&OO3dg01m@S4QQ1I!uV'fQ!#@v%3@!#VN-g01nmS4R!tO$205S4SQ1>O2S4T!tD$SQ1>g020^S4Ug021GS4VQ3m!wT$nf0!{U=!s+$4@Q4?!#3b$4=Q3vO4Q!#3-+xQ3uQ!~J%S4W!xH&aO2S4X!sk13Q3|Q!}s-`O2S4Y!sD'0Q48Q!{$%S4Z!};D!#5B%S4[Q44Q!|h$!|W+47Q3yQ3{O4S4\O4S4]Q!{o2!{V+!#BC$bO2O2Q!{D$!#3T'4>Q41Q!~q%S4^O4S4_O4O5!z_$!#F;$3d!#<;&qO2S4`O3!zN'O5fRO4O2pB0120Q4Rg0227S4aQ4CO2g023>S4b!#[B%!#F>$!xF,O5S4cQ29Q1hQ1hf0O7g024gS4d!u$$;Q4RQ4aQ1Z!uI1WQ29Q4ZO4S4e!v[,4]Q2FQ4^!|j+!|C-R!#hX,2i261t!t~$6!tG%g026MS4f!tt&!ta2O5O!#aX'g!s=$iQ1mQ1n!s+$!#Be1!#P'%S4gO1S4hO1S4iQ!#er$4iO2O3S4jO2S4kO!w[%!#aF@f0!#a;E!#_@0Q!#Vk'2S4l!#J1$4m!#_D&S4n!#cs54k!y+%n!#L|+4i!#cn57!s|%o!s]'iO2S4pO3Q!#ci$4o!#ciDSQ!#c_G!u$+3Q1fQ!#cR&Q2BQ2lO!#c:/2E!sS,!#b\'k!#34'!sL'G!sL,2Q!#b<$4m!#b<'4m!sE$!#b<2Q2I!vm,1O!u+$J!s8/6!#f70Q4oO2S4q!uW&L!sA&QQ2nQ2zQ2lQ21Q4qfB!#Sl5lO2S4r!#Sl/Q!#Sg%zO2Q4rO3eQ!#SW,Q31!v&%3eQ3!#:&$!#SH%Q34Q2zO1S4sO2S4tO1Q4qQ37Q4oQ4tQ!#S9$4o!s5&!#S9$4oO!#S9&4tQ4o!#S954s!y;%t!y;-s!#S934pf0O6!#S4239!yz'!#R|$!s3$6!#3b%1hQ!#Rr'4jO3O3S4uQ!#Rm'!s9$!#Rm2!#3P'4u!#3P&!{Q&v!x8&!xG&vQ4m!#R\$Q!#RW<cfb!#uk=!#3d%eQ1_Q4_!#3b=Q1nQ!#Ig>!#Ia-!#Ig<4h!#3G$!#[$%S4!#Zv44!#Zv44z!#Ij%4z!#3l${Q3jQ3kQ!#I[$!#I0%6!#IS-!sl$!sR$|!sI&!#IF-!tE$2O3Q4jO5S4}Q3q!#7-+!#6u-!#7@/[Q4l!#:A'4\O4Q4:!#79-!#N44!#@u0~!#7X6S50Q2HQ!#@e'4{O2S51!#@e&Q!#@`$4BO2Q51O3dQ!#@K&Q4KQ4{!#@F-!#@-4!uP$O4O2S52!#@-&Q4P!s^%52!su$!#?|/R!z2+!#3n/4RQ!#?g,Q4UQ!#?]'4|!#?]D2Q41!#?]$3~!#?]44=!#?]&53!#K+24[!#?S'!#?m'40!#>U'54!s^%5!#?LA!#A+%S56!#?L8uQ43O4S57!xB%!tP0!#?I0c!#?I+!#A&+>!#A&,58O4!#?F14BQ!#?;1S!#?;/Q4aQ50O2Q!#?11!wS,O5S59Q4l!#=N+Q!#?+:!v&;56!z|/57O4S5:Q2FQ!u#%!~V%!z`,S!#?:-!#?5-Q!#?0'!t`2!#?0H!#YK$S5;O1S5<!#>{%5<!}a$5=O2S5>!#>{FS!#>{W!#o+&2S5?!#6P$5@!#>{'5A!#>{55>!x^$5A!#8f+5<!#>{53Q1lO1S5B!t+%C!se'<O2S5D!#?''5C!#?'DT!#?'H!u0+!#?'4j!#?'3!sS+!#?''i!#?'5!v',!#?'%5@!#?''5@!sE$!#?'7i!#?'3i!#?'3!#_c&5CO2S5E!#?'-S!#?'&yQ2jQ21Q5EfC!#?'5jO2S5F!#?'7yO2Q5F!#?'6j!#?';yO1S5GO2S5HO1Q5EQ37Q5CQ5H!#?'%5C!s5&!#?'$5C!#?''5HQ5C!#?'55G!yC%H!yC-G!#?'35D!#?'9!z&&!#?'$!s3$!#?'65=O3O3S5I!#?'+!s9$!#?'9RQ5I!#?'05J!x8&!xG&JQ5@!#?'Cdfc!#?'C!#4$-5:Q4:Q58O4S5K!#3d=!#?<B!#?&1!#?<95;!#>k,5!#h;3S5M!s95N!#?9%5N!#4&$O!#?953K!#?9-!sl$!sR$P!#?95!tE$2O3Q5=O5S5Q!#?9/!v3&!#:}65?!#:}'5!#]L'!vR+!#Y85!ut'3bO1S5RO1S5SO1S5!#lN+2S5U!#7o6S5V!#?Q/5OO2S5W!#?Q2~O2Q5W!#?Q25O!#?Q@!uh$!#?Q$X!#?Q-!s^$5X!#?Q4S!zX+!#4</!#?Q=5P!#?QD9Q48!#X0%Y!#X05~!#?Q'Y!wR356!#W~1bO2S5!#DC'0!#>d+[O!#b;D!#A#%S5\!#<e-!sr&7Q4=Q4!sm$S5!#W{BdO2O2S5^!#?[%!#A<'>!#A<+_O4S5`O4S5a!#?a2~!#?a2T!#?a4V!#?a4!wc,O5S5bQ5?!#?aE!vf&!vx7!{L'5ZQ!v]%S5c!#34,]Q2FQ5`!#?o'!z~-T!#?oE!tn1!#?oH5BO1S5dO1S5eO1S5f!#?r&f!~B%gO2S5h!#?rFT!#?rWg!#?r+i!#7?%j!#?r+k!#?r6h!#9U$k!#9U,f!#?r58!s|%l!s]'fO2S5m!#?j+l!#?jDU!#?jIj!#?j;h!#?j4j!#?j2g!#?j6j!#?j2j!#?j+j!sE$!#?j7g!#?j3g!#?j3T!#?j&lO2S5n!#?j-T!#?j&xQ2hQ21Q5nfD!#?j5hO2S5o!#?j7xO2Q5o!#?j6h!#?j;xO1S5pO2S5qO1Q5nQ37Q5lQ5q!#?j&l!s5&!#?j%l!#?j+qQ5l!#?j6p!y;%q!y;-p!#?j4m!#?j:h!#?j-h!#?j:g!#?j$r!#?j,g!#?j<SQ5r!#?j1s!x8&!xG&sQ5j!#?jCefd!#?jDcQ1_Q5a!#3N=!#WoE!#{o0!#?Y8eO1S5tO1S5!$4B%S5!$4845!$4845x!#?_&x!#3o$y!#Wr63Q3KO1S5z!#?g/w!#?g&{!#?g6v!#?g&gO5S5|!#?g/!#6l1!#sV:5i!#:T%}Q!#9g,5_O!#r2<jQ!#?`0~!#7`6S6!#X305yO2S6!#X325UO2Q6!#X335y!#?`A|!#?`&6!#X3/!s^$6!#X35T!zN+!#42/!#?`>{!#?`C3{Q3y!#?`%XQ3vO4S63!#X60YQ!#|985\!#;f'!#?`$cO2S6!#yw&40!#>l,65O4S66!#?cB!#A9$S67!#?c73~Q56!su%8!#?cAeO2O2S69!xz%!#AD+>!#AD'6:!y3%!#?]/5U!#?]2U!#?]36!#X@5!w`,O5S6;Q5i!#?]E!v,/68Q2F!v{1}Q!u5-6:O4S6<!#?O+!zm,U!#?OD!t`2!#pJK3PO1S6=!~^$6>O1S6?!#?T%6?!~/$6@O2S6A!#?TFU!#?TW!$I-&2S6B!#7%$6C!#?T'6D!#?T56AO2O2Q6D!#9?+6?!#XH8!uZ%OO1S6EO1S6FO1S6G!t<%H!su'?O2S6I!#?l'6H!#?lDV!#?lH!u@+!#?l4f!#?l3!sS+!#?l'e!#?l5!v;,!#?l%6C!#?l'6C!sE$!#?l7e!#?l3e!#?l3U!w,&6HO2S6J!#?l-U!#?l&wQ2fQ21Q6JfE!#?l5fO2S6K!#?l7wO2Q6K!#?l6f!#?l;wO1S6LO2S6MO1Q6JQ37Q6HQ6M!#?l%6H!s5&!#?l$6H!#?l'6MQ6H!#?l56L!yS%M!yS-L!#?l36I!#?l9!z:&!#?l$!s3$!#?l66@O3O3S6N!#?l+!s9$!#?l9TQ6N!#?l06O!x8&!xG&OQ6C!#?lCffe!#?lC!#4@14:Q6<O4S6P!#3|=!#XXE!#?}E6>!#?Q,6QO!#?d26!$@j3S6S!#?w%6S!#4:$T!#XX6L!#?o-!sl$!sR$U!#?o5!tE$2O3Q6@O5S6V!#XX5!v9&!#;f-!#:Z&6B!#:Z%W!#;w065!#Sz$!vc+!#Xi5jQ5SO1S6X!uU+2S6Y!#806S6Z!#?w/6TO2S6[!#?w2~O2Q6[!#?w26T!#?w@!ui$!#?w$\!#?w-!s^$6\!#?w4U!zY+!#4=/!#?w=6U!#XYD3Q3u!#?w$5Z!#?w%]!#?w0X!#?w967!#?w1dO2S6^!t#'0!#?$-_!$1YD!#AM$S6`!#?t&S6a!#X\0YQ5\!su%b!#?w25}!#?w/f!#q6+!#AX+>!#AX-cO4S6d!#?w2!#XV3V!#?w4Z!#?w4!w`,O5S6eQ6B!#XVK!vi&!w9-6W!w916_O4S6f!#32,bQ2FQ6c!#@,'!z{-V!#@,E!tn1!#@,E6GO1S6gO1S6h!#?x&!$G=$6iO2S6j!#?xFV!#?xWc!#?x+k!#75%l!#?x+m!#?x6j!#9K$m!#9K,h!#?x45d!s|%n!s]'hO2S6o!#?`+n!#?`DW!#?`Il!#?`;d!#?`4l!#?`2c!#?`6l!#?`2l!#?`+l!sE$!#?`7c!#?`3c!#?`3!$V/&6nO2S6p!#?`-V!#?`&vQ2dQ21Q6pfF!#?`5!~g$q!#?`7vO2Q6q!#?`6d!#?`;vO1S6rO2S6sO1Q6pQ37Q6nQ6s!#?`&n!s5&!#?`%n!#?`+sQ6n!#?`6r!y;%s!y;-r!#?`4o!#?`:j!#?`-j!#?`:i!#?`$t!#?`,i!#?`<UQ6t!#?`1u!x8&!xG&uQ6l!#?`Cgff!#?`DfQ1_Q6d!#3F=!$1?H!#p~-!#?O7g!#>{$!#XB%S6!#X846!$1R46y!#?R&y!#3l$z!#?R56F!#?R/!$0y%S6!#XC66!#Xa%Q6iO5S6!#XC0!#6Y-!s8&!#9n,!#:>'6k!#:>%}!#:#+Q4:!#7--!#XC4!#?J0~!#7M6S7!#XC06zO2S7!#XC26YO2Q7!#XC36z!#?JA!#XC'7!#XC/!s^$7!#XC5V!zC+!#4#/!#?J>!#XCD4[Q4=!#?J$64!#p}16WQ5Z!#p}&7!#uQ36`!#?J&S7!#?M&eO2S75!t&'0!wU,O4S7!#XCB!#@{%S7!#XC'S78!#?M0XQ67!xL'!sd/!#?J1g!#?J,!#A''>!#A',79O!#X@26Y!#?G2W!#?G37!#X@5!w],O5S7:Q6k!#?GE!v&5!u`/6}!u`,S7;Q2FQ!u#%!~q%!zj,W!#?9D!t`2!#piIz!~K$7<O1S7=!#?>%7=!}|$7>O2S7?!#?>FW!#?>W!$zx&2S7@!#6k$7A!#?>'7B!#?>57?!x^$7B!#9%+7=!#?>44g!s|%!$1R&7=O2S7!$1R+7!$1REX!#?>H!u$+!#?>4b!#?>3!sS+!#?>'a!#?>5!u{,!#?>%7A!#?>'7A!sE$!#?>7a!#?>3a!#?>3W!vm&7CO2S7!$1R/W!#?>&uQ2bQ21Q7EfG!#?>5bO2S7!$1R8uO2Q7!$1R7b!#?>;uO1S7GO2S7HO1Q7EQ37Q7CQ7!$1R&7C!s5&!#?>$7!$1R+7HQ7!$1R67!$1R$7!$1R,7!$1R47!$1R:!yz&!#?>$!s3$!#?>67>O3O3S7!$1R,!s9$!#?>9VQ7!$1R17J!x8&!xG&JQ7A!#?>Chfg!#?>C!#3x-7;Q4:Q79O4S7K!#3\=!$1RH!#?OB7<!#>~,7!$1R47!$1R47!$1R&7!$1R$7!$1R61jQ6EO1!#?Q-7!$1W&7!$1W67!$1W&7>O5S7!$1W6!#;+-74Q!#:i'!#:B'7@!#:B%R!#:z-Q1_Q7!$1h@jQ5RO1S7SO1S7!#p~-7U!#7u6S7!$1`07OO2S7!$1`26~O2Q7!$1`37!$1`A7!$1`'7!$1`/!s^$7!$1`5W!zf+!#4J/!#?a=7!$1`D56Q3~!#?a%^!#?a464!#?a'!$,f37!#X,'S7Z!#?a%fO2S7[!sG&40!#<0+!$1`D!#A7$S7!$1`56}Q5ZQ6`!tW%]!#?^Ah!#?^'S7^!yT,4>!#Xo,7_O4S7`!#?d2!#X,3X!#?d4!$1]5!w`,O5S7aQ7@!#X,K!vu/7ZQ!vZ+7R!vZ/S7b!#3?,]Q2FQ7_!#?r'!z{-X!#?rE!tn1!#?rC9O1S7c!#?e&c!~8%dO2S7e!#?eFX!#?eW_!#?e+f!#7:%g!#?e+h!#?e6e!#9P$h!#9P,c!#pw59!s|%i!s]'cO2S7j!#?e+i!#?eDY!#?eIg!#?e;`!#?e4g!#?e2_!#?e6g!#?e2g!#?e+g!sE$!#?e7_!#?e3_!#?e3!%&0&7iO2S7k!#?e-X!#?e&tQ2`Q21Q7kfH!#?e5`O2S7l!#?e7tO2Q7l!#?e6`!#?e;tO1S7mO2S7nO1Q7kQ37Q7iQ7n!#?e&i!s5&!#?e%i!#?e+nQ7i!#?e6m!y;%!$hS,7m!#?e4j!#?e:e!#?e-e!#?e:d!#?e$o!#?e,d!#?e<WQ7o!#?e1p!x8&!xG&pQ7g!#?eCifh!#?eDbQ1_Q7`!#3>=!$1MH!#?T92P!#>w$!%?Q47r!s95s!#?E&!%Uf$7t!#Wk6=!#?@/r!#?@&u!#?@6q!#?@&dO5S7v!#?@/!#6?1!#98'!#8p-!#:&'7f!#:&%w!#?F-!#Wk;!#?00x!#736S7y!#?00tO2S7z!#?017UO2Q7z!#?03t!#?0Av!#?0'{!#?0/tO1Q7{!#?04X!z1+!#3m/!#?0>u!#?0D\Q4Y!vV&|!vs$!#?33^Q3zO4S7}!#p:47!$132gO2S7~!#;T+!#>?+80O4S81!#WnB!#@d$S82!#?6764Q7!#U1$83!#?6Ai!#?6+84!#=8+4>!#=8-!#?017!$103Y!#?04y!#?04!w`,O5S85Q7f!#?0E!v&/83!$10+!t|/7w!#Wt,86!#>z+!zm,Y!#>zD!t`2!#>zB4gO1S87!#>z%87!}r$88O2S89!#>zFY!#>zW!%T;&2S8:!#6O$8;!#>z'8<!#>z589!xQ$8<!#8e+87!#>z47<!s|%!%_&&87O2S8>!#>z'8!%^}EZ!#>zH!u$+!#>z4^!#>z3!sS+!#>z']!#>z5!u{,!#>z%8;!#>z'8;!sE$!#>z7]!#>z3]!#>z3!%An&8=O2S8?!#>z-Y!#>z&sQ2^Q21Q8?fI!#>z5^O2S8@!#>z7sO2Q8@!#>z6^!#>z;sO1S8AO2S8BO1Q8?Q37Q8=Q8B!#>z%8=!s5&!#>z$8!%NM+8BQ8!%NM68!$/t$8!#]v,8A!#>z38>!#>z9!yz&!#>z$!s3$!#>z688O3O3S8C!#>z+!s9$!#>z9XQ8C!#>z08D!x8&!xG&DQ8;!#>zCjfi!#>zC!#3k14:Q86O4S8E!#3O=!$0[H!#?39!$z;$S8F!#>x38G!s95H!#?3%8H!#3k$I!$0L6Q!#?3-!sl$!sR$J!#?35!tE$2O3Q88O5S8K!$0L;!#6]%|!#?,,sQ8:!#9s%L!#;I$!#;8&80!#Rf$!vT+!#WM5jQ7SO1S8!#Z/+2S8N!#7L6S8O!#?;/8IO2S8P!#?;2xO2Q8P!#?;28I!#?;@!ui$O4O2S8Q!#?;-!s^$8Q!#?;4Y!zJ+!#4-/!#?;=8J!#?;C67Q4X!vj&RQ7[!#?;475!#?;$8S!#?;482!#?;1hO2S8T!wz'R!#>D-U!#WHD!#@l%8V!#?88^Q7\O4S8WO4S8X!#?;Aj!#p'+!#@t+w!#@t-YO4S8Z!#?>2x!#?>2Z!#?>38O!#?>4!wc,O5S8[Q8:!#WHK!vo0!wJ$!{<'!w9'8UO4S8\!~~-XQ2FQ8Y!#?L'!z~-Z!#?LE!tn1!#?LB5dO1S8]!#?L&]!~3%^O2S8_!#?LFZ!#?LW[!#?L+`!#6y%a!#?L+b!#?L6_!#97$b!#97,]!#?L46!#p/$8c!s]']O2S8d!#?L+c!#?LD[!#?LIa!#?L;\!#?L4a!#?L2[!#?L6a!#?L2a!#?L+a!sE$!#?L7[!#?L3[!#?L3!%Z-&8cO2S8e!#?L-Z!#?L&rQ2\Q21Q8efJ!#?L5\O2S8f!#?L7rO2Q8f!#?L6\!#?L;rO1S8gO2S8hO1Q8eQ37Q8cQ8h!#?L&c!s5&!#?L%c!#?L+hQ8c!#?L6!#{|$8!#]],8g!#?L4d!#?L:_!#?L-_!#?L:^!#?L$i!#?L,^!#?L<YQ8i!#?L1j!x8&!xG&jQ8a!#?LCkfj!#?LD\Q1_Q8Z!#3>=!$0GH!#?8-!#?;,!$a\$S8k!#?$4l!s95m!#?;&m!#3Z$n!#?;55BO1S8!#>x-l!#?>&p!#?>6k!#?>&^O5S8q!#?>/!#6B-!#6u/VQ4l!#:#+8`!#:#%r!#9y$8W!$&j$!#6o,!#WK4!#?60s!#766S8t!#?60nO2S8u!#?618NO2Q8u!#?63n!#?6Aq!#?6'v!#?6/nO1Q8v!#?64Z!z4+!#3p/!#?6>p!#?6D`Q5Z!#oU$7~!#:g'!sB&WQ7[!#oU&8w!#?33V!#?31iO2S8x!sD&7R!#>?+y!sh%z!#?6B!#@g&{!#?6775Q82O4S8|!$08Ck!#?3+!#@l+w!#@l-}!#WH38N!#?02[!#?04t!#?04!w],O5S8~Q8`!#WHF!v&:!uq%!{-+|O4S90Q2FQ!u#%!~b%!zj,[!#>zE!t`1!#>zB6GO1S91!#>z%9!}o%92O2S93!#>zF[!#>zW!&,=&2S94!#6O$95!#>z'96!#>z593!xQ$9!%xZ,91!#>z5>!s|%7!s]'!s4$8!#>z'97!#>zD\!#>zH!u$+!#>z4Z!#>z3!sS+!#>z'Y!#>z5!u{,!#>z%95!#>z'95!sE$!#>z7Y!#>z3Y!#>z3!%q`&97O2S99!#>z-[!#>z&qQ2ZQ21Q99fK!#>z5ZO2S9:!#>z7qO2Q9:!#>z6Z!#>z;qO1S9;O2S9<O1Q99Q37Q97Q9<!#>z%9!s5'!#>z$97!#>z'9<Q97!#>z59;!y;%!#]],9;!#>z398!#>z9!yz&!#>z$!s3$!#>z692O3O3S9=!#>z+!s9$!#>z9ZQ9=!#>z09>!x8&!xG&>Q95!#>zClfk!#>zD!#3k,90Q4:Q8}O4S9?!#3O=!$0'H!#?39!$HD$S9@!#>x39A!s95B!#?3%9B!#3k$C!$/t81lO!$/t/!sq$!sW$D!#?55!tJ$2O3Q92O5S9E!#WM5!#:h;!#9~&94!#9~$9FO4Q8xQ!#:^$Q1_Q!vY+!#WM5!vA-3a!uZ'GO1S9H!ul+2S9I!#7c6S9J!#?O/9CO2S9K!#?O2sO2Q9K!#?O29C!#?O@!u{$O4O2S9L!#?O-!s^$9L!#?O4[!za+!#4E/!#?O=9D!#?OC77Q6!vv%Q8T!#?O5!%:`'9M!we4{!#?O1jO2S9N!t#'R!#>X'9OO!$/~D!#@}%S9P!#<Y-!tW&}Q7[Q8V!tW%Q!#?LAlO2O2S9R!#?O%!#A0'w!#A0'9SO4S9TO4S9U!#?U2s!#?U2\!#?U39J!#?U4!wc,O5S9VQ94!#W_K!vx;!{N$9NQ!v]%S9W!#3=,QQ2FQ9T!#?c'!z~-\!#?cD!tn2!#?c?3^!#?[%3^!~=%XO2S9Y!#?[F\!#?[WW!#?[+Z!#70%[!#?[+\!#?[6Y!#9F$\!#9F+3^!$`x5e!s|%]!#:{&^O2S9^!#?[+]!#?[D]!#?[I[!#?[;X!#?[4[!#?[2W!#?[6[!#?[2[!#?[+[!sE$!#?[7W!#?[3W!#?[3!&2&&9]O2S9_!#?[-\!#?[&pQ2XQ21Q9_fL!#?[5!y+$`!#?[7pO2Q9`!#?[6X!#?[;pO1S9aO2S9bO1Q9_Q37Q9]Q9b!#?[&]!s5&!#?[%]!#?[+bQ9]!#?[6a!y;%!#]l,9a!#?[4^!#?[:Y!#?[-Y!#?[:X!#?[$c!#?[,X!#?[<[Q9c!#?[1d!x8&!xG&dQ9[!#?[Cmfl!#?[C!#3D$9U!#36=!$/yH!#?J92OO1S9eO1S9!&5n49!&5n49!&5n&9!$mW$9i!#oo6U!#?H/!&5W&9j!#?H6!&5J&9XO5S9k!#?H/!#6:1!#9649R!#:$+9!#:$&l!#95$9SO!$/|>!#?-0m!#7-6S9n!#?-0iO2S9o!#?-19IO2Q9o!#?-3i!#?-Ak!#?-'p!#?-/iO1Q9p!#?-4\!z4+!#3p/!#?->j!#?-D\Q6^!#?-%xQ8LO4S9q!#?1/8T!$y599P!#;4'!#?-$kO2S9r!t#'R!#>:-!w^$t!#?1A!#@_%S9u!#?18~Q8{!su%v!#?1Am!#?1$w!#?1$!#@j+w!#@j+xO!$/|49I!#?'2]!#?'4n!#?'4!w`,O5S9yQ9Z!#?'E!v,/9v!%:-59wQ!{1$9NQ9xO4S9z!#>u+!zm,]!#>uE!t`1!#>u?!#bH$!s/$!}j%{O2S9|!#>uF]!#>uWU!#>u+}!#6J%~!#>u':0!#>u6|O2O2Q:0!#i9,o!#>u5;!s|$:1!s]&8oO2S:2!#>u':1!#>uD^!#>uI~!#>u;V!#>u4~!#>u2U!#>u6~!#>u2~!#>u+~!sE$!#>u7U!#>u3U!#>u3!&Ia&:!v>$3!#>u-]!#>u&oQ2VQ21Q:3fM!#>u5VO2S:4!#>u7oO2Q:4!#>u6V!#>u;oO1S:5O2S:6O1Q:3Q37Q:1Q:6!#>u%:1!s5&!#>u$:1!#>u':6Q:1!#>u5:!&WC$:!#]g,:!&WC4:2!#>u:|!#>u-|!#>u:{O3O3S:7!#>u,{!#>u<\Q:7!#>u0:8!x8&!sV%!s5$!#>uCnfm!#>uD!#3c04:Q9zO4S:9!#3G=!$/tH!#o_:tO1O1S::!#>p3:;!s95<!#?'%:!%wx$:=!#WR83TO!#WR/!sq$!sW$>!#?05!tJ$2O3Q9{O5S:?!$/y;!#;#5!#9y&9}!#9y$:@!#;8&9s!#Ra$!vY+!#WR5jQ9GO1S:!&'M-:B!#7I6S:C!#?8/:=O2S:D!#?82mO2Q:D!#?82:=!#?8@!ui$O4O2S:E!#?8-!s^$:E!#?84]!zO+!#43/!#?8=:>!#?8C82Q75!#?8$9N!#?8$:F!w71x!#?8:u!#?81lO2S:G!sD&7R!#>A,:H!#W@C!#@f%S:I!#?578TQ9P!sr%J!#?5An!#KI$lO4Q!#@n+w!#@n,:KO4S:L!#?52m!#?52^!#?53:C!#?54!w],O5S:MQ9}!#W:K!s+%!w65!{6,:HO4S:N!vZ,:JQ2FQ:K!#?C'!zx-^!#?CD!tn2!$`=COO1S:O!#?K%:O!~,%PO2S:Q!#?K+;f0!',/+!#>K'R!#>K5:Q!#86$R!#86,O!#>K2dO2S:S!sX'OO2S:T!#>F+S!#>F&;Q2@!tE33S:U!tE$0Q1MQ!s2&;!sL+!tG$H!s8/!#;Z%!sI-!sx,e!u1'MO2g0286S:V!sE,1O6Q:Sg029`S:WQ1M!s8%T!#:A9!up&!#:A$!s3$6g02:Ag02:iS:X!#:H/:P!#:H$Yg02;U!#:J%!s;$!#:J$;Q:Y!u$-;!#9x@ofn!#9xC!yy%:L!yk>!#9g9j!#9j03!s%7jQ2Q!#9A$Z!#9T4[!s95\!#9g&\!z/%]g02=>Q:X!#9>6[!#9>%!sA6Z!sA&:PO4S:^!#9Y/!|c32!y,1S:_!|t/!#QG4!#950`!};7!#920]O2S:a!#921:BO2Q:a!#923]!#92A^!#92'b!#92/]O1Q:b!su$!$<uK!s+%8VQ7[!#8W%r!#hq49N!#4D,!#4l/I!#8T1mO2S:c!sD&7R!#7`+O4S:d!#8TA!#:&%S:e!#8T8xQ9u!sp%f!#NB5!#8T-o!#8T+!#:2+w!#:2-g!#6B+!x,,_!#6B5!|{-f0O5!#6/+!&ZB+!#65-d!#6,%1d!z|%!$sH$!#6&&g02=jS:iQ1:f0g02>OS:jQ1:g02?!x?$kO3g02?Y!'3}-:!%Do+!#54%KQ1:!sH,2S:m!#5n+!t'$Q2@Q!t#$!zz-4!{v$2S:nO3Q:!%Ff/1!'404!so&f0Q!sV1!#LR$;Q:!$kb&;Q:l!sE$!#60&:mO2Q:V!'3R1JQ:!v3%Q:WQ:m!s;$!#<i$!tH+!#5X+h!#5X$oQ3>!tg-m!s?%6!u_0:oQ:kO3S:pQ:l!#5dCpfo!#5dD!ze-:fQ:_Q!yC%S:q!yF<!#5u3!#5x,9e!#582r!#58&r!y:%sg02A;!#Gu&d!#4r+2O!#55/1!&nn2!xB&3!v7$S:t!#5:%!tw'l!{?7!#4F0sO2S:!$7=2:`O2Q:!$7=3:s!#4FAt!#4F'!$7=/!s^$:v!#4FW{Q7!%#9%:G!#4F5r!#4F:e!#4F1nO2S:!s`'7R!#3R+!#EqC!#5n%S:x!#4C79NQ:I!sm$:!sm1!#4@1p!#4@,!#5v'w!#5v-!#4=$f0!w{+`!#4<6pQ:lf0O5g02AgQ1If_!{%$!#Ub$fKfOg02CMQ3o!$z,$:yQ1eQ1dQ3oO2S:zQ1bQ1d!sB$!s?%g02D5!sU,{O2!'jG%:|!s/'}!s[&!si%~g02DRS;0g02Dn!s`%f!#Ba$000i272Ha!t{$7S;1Q:~Q;0!sf&!t',pB1!sF$2f1Q2Hg02ERg02F8!t4'O2Q:zeO1S;3Q:|Q10Q10Q2mg02FYS;!{i$|Q;4O1g02G!'ja$2GcS;5Q10f2O2f1g02HAQ10!'@l$2H_S;6!s5$g02I=g02IaS;7!s8'JLS;8g02JkS;9Q;9g02KKS;:g02KkS;;Q!sQ&Q;8Q!sG$Q!sB$LOS;<!tL%M:S;!$f1$4O2S;>g02M]S;?g02NDQ10Q!sD&!&yB%2S;@g02NgS;A!sg%OJS;B!|T$OO2S;CQ!s4%1oQ2PO1S;DO2O3O3!uD$OmS;EO7Q1^Q;9O1Q!to9Q!tj$Q;>Q;?Q!t5$Q;@!s}'PO2S;FO3O4Q;EO7O8g02PM!sm,:O2S;Gg02Pof0f2!~O$HQ3!#8C%4Hg02Qaf!w3$Q3lO3dg02RM!t%$df1O3O4S;Hi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!yT$;i2<4__x!{_%<!xr&1bf0Q1cf1Q1JQ:OQ;!'Wx'b!s:$f2!uQ$!y~0;!s+$<f0Q1M!|:$fDO3i2=7__arith!tK$=i2>7__sat33!s7$>i2?!s7&2!s7$?!s=%O8!'Yx%!}-'!#^W%g02RlQ2n!#DB$!wm$TQ!#LI&M!#^~,!'<K:{O!#G02;IO1S;JO2S;KO3S;L!su,:TO3g02U!v6+w!w~%10f0!#Qj%!s9,!yw%Ua!s9%f1f0O3O1i2@1y!sR$@!sX'MQ1!%rp&1MO2Q;KQ:Tg02V?!t5'!s%/J!t<0!s19J!sS&!s{$g02Ve!t^+WHQ1J!t[$2O4O2i2A1m!s]$Ai2B1n!s1$BQ1QQ1Q!tb'QO2Q;JQ:Og02WlQ2~!t\,34Q34!tT:2~!sg&34f0O1!#U+';IQ:O!#c,&OO2O<OBO<Q:yQ:}Q;1Q;2Q!#4-'2mQ!#3~-Q!#3q$1O2Q!#3^%!};Cg02XQ!}='!s+%>Q;FO3Q;C!}=+Q;GQ;!'<&$8!|1%!|$%!{x%Q!xW'f!vx%Jf!~#%!#TI%!{S%!{M$O1!{;%!zq%!z}04Q;L!#Du%;K!sx$!{4$!'[D$f0O4!t:$3f1Q1Mf0O6!sF&a!{T&M!{@$Y8!#B?:sfr!#B?=!#>-C9uQ8x!#>-%w!#>-4:c!#>-9!#=D+!$}A%;M!#>?1pO2S;!$5O,9rQ:e!#>?G8T!sy&O!#>?7:GQ:x!#>?ErO2S;P!#>B&!tc%oO2S;Q!tc'w!#?3+!#Kc+!#CJ+b!#by,;Rg02ZZS;S!t/$;g02[4S;T!s4%Q!s/~!s/8>!s%$?Q1w!#C\G!vy+!u|%!v8$U!w'&V!s;&xO2S;W!xy%!s8%}O2S;X!y'5!sD%|O2S;Y!y5C!sR%vO2S;!$#h%;[!y?1p+01@O!'/P&7R!sY&zO2S;\!so3tO2S;]!so&^!ydH!s_%wO2S;_!uT%!yk7!sL%{O2S;`!sb3uO2S;a!tC&b!z8Ep+01BO2S;c!z;1~O2S;d!u_'w!s<&yO2S;e!tB3sO2S;!%48%;g!z`;q!#K+,1ZQ3!'^{+!#]F+!'9G&!'5>'!'wI$!&mr+!&UP';c!+&d0!&=0+!%|@'!%c}'!%KK'!%3J'!$s>'!$[7'!$Bo'!$&p'!#jg&f4f3f2f1!'@y%!uH-0!#HQ,!'mw$TQ2MQ1x!#9m$O2S;hQ1{!s4%!#5y+Q2MQ!s?-g02[NS;i!'DP&JQ!s2+4iO2!sV4!'D{,!'F@=!#r?&!'Es7!tQ6\lS;j!tQ-j!s~:3Q2!sx+S;k!s,%l!sz9^KS;m!sz-!s2&g02_jQ3oQ1oQ!sh$2S;n!sh9`GS;o!sh-!s2'!sV;afS;p!sV-!s2'!tp;cES;q!sV-!s2'34Q1G!vI'mQ;hO!'\B3S;!'p7$f0O3S;s!'sH1!s;$t!s;$WQ1If!x{$u!'ys+!x}-S;v!s>$@f0p,1Lp+01C!ye&a!s9&,3inpO3S;wQ1A!s:'!#<0$Q1B!sX%1O!+0r1i2C2m'pB012CO2i2D2t!'R>$DO2i2E2t5!s4$EO2i2F2t!#=q$FO2i2G2t!#Zm$GO2i2H2a7!s4$HO2i2I2a!sl%IO2i2J2a!sl%JO2i2K2a!sl%KO2i2L2a!sl%LO2i2M2a!#B8$MO2i2N2a!#I?$NO2i2O2t!sB%OO2i2P2t!sB%PO2i2Q2t!#C0$QfpQ!#:o&!#:a~!#:auqO2S;!#@G$S;yQ!#8%&;Y!#:M4;`!#:C9;b!#:$'!#7=+RQ;eQ!#6p&!#9Q8;[!#997;\Q!#:1$!#8lDAO2S;z!#8l&;!&b-&7wQ;WQ;V!#8=:p!#8=W~!#8=:z!#8=~!#8=Y!~T%!~E%!~;%!~%5!+CM$Q!}p=B!}p5!}j'!}d'!}^'!}X'!}R'!}L'!}F'!}@'!}:'!}4'!}-'!}$'!|z'!|t%fo!|f~!|f9!|][;N!|S&{Q!#C$%Q;`!|S6\!|S;^!|S,!{-+R!{-/!|S:b!|S9!}3'!|SE@O2S;|!|S+!'+8&7wQ;_Q;y!|S;o!|SX}f|!|S9|!|S~!|S~1A!|SCA!|S~!|S@fn!|K~!|K0!|B\Q!|B&}Q!#J6%Q;\!|B6e!|B;g!|B,!zu+R!zu/!|B:^!|B9!|z'!#RoA~O2S;~!|?+!#LV&7wQ;ZQ;{!|?;n!|?X|f{fz!|?7~!|?~!|?~1@!|?C@!|?~!|?8fm!|7~!|-_:w!|-%<0Q!#T[%Q;e!|-6W!|-;V!|-,!zd+R!zd/!|-:g!|-9!|f'!|-B}O2S<1!|-+!#V{&7wQ;aQ;}!|-;m!|-X{fzfy!|-6<1fx!|-~!|-yf~!|'?f~!|$~!|$0fl!{xy!{o\c!{o&2Q!#Zk%Q;W!{o6_!{o;y!{o,!zM+R!zM/!{o:V!{o9!|O'!{oB|O2S<3!{o+!#]3&7wQ;]Q<0!{o;l!{oXzfyfx!{o73fwfv!{o~!{ox}!{o@}!{o~!{o$fk!{gp!{^\G!{^&4Q!#h6%Q;_!{^6Z!{^;!$x:+!z<,R!z</!{^:y!{^9!|>'!{^B{O2S<5!{^+W!tH'wQ;fQ<2!{^;k!{^Xyfxfw!{^75fvfuft!{^~!{^v|!{^@|!{^{fj!{Vg!{M[9r!{M&6Q!#\z%Q;Z!{M6a!{M;}!{M,!z'+R!z'/!{M:{!{M9!|,'!{MBzO2S<7!{M+!sR'7wQ;UQ<4!{M;j!{MXxfwfv!{M77!{K$sfr!{M~!{Mt{!{M@{!{Msfi!{E^!{<\!#[X%<8!#[c&Q;a!{<6]!{<:<0!{<,!yr+R!yr/!{<:}!{<9!{t'!{<ByO2S<9!{<+!ue'7wQ;xQ<6!{<;i!{<Xwfvfu!{<79!{:&qfp!{<~!{<rz!{<@z!{<kfh!{4U!{'[!$-S%S<:!#ZL&Q;]!{'6f!{';2!{',!ya+R!ya/!{'9<0!{'9!{c'!{'BxO2S<;!{'+a!tH'wQ;NQ<8!{';h!{'Xvfuft!{'7;!{%+ofn!{'~!{'py!{'@y!{'cfg!z{L!zrR;O!#Y#&Q;f!za6U!za;4!za,a!za-!y?,!za:2!za9!{A'!zaBwO2S<<!za+]!za-QQ<:!za;g!zaXuftfs!za7<!z_-mfl!za~!zanx!za@x!za[ff!zYC!zPSM!#W`&Q;U!zP6x!zP;6!zP,]!zP-!y-,!zP:!$6R8!{0+!zPBvO2S<=!zP+f!zP,:wQ;O!zP;f!zPXtfsfr!zP7=!zN/fk!zP~j!zPmw!zP@w!zPSfe!zH:!z?R:x!#VA&Q;x!z?6!$iT:<8!z?,!xu+R!xu/!z?:6!z?9!zw'!z?BuO2S<>!z?+U!z?-cQ;M!z?;e!z?Xsfrfq!z?7>!z=/fj!z?~ifh!z?kv!z?@v!z?Kfd!z71!z-Se!#Tz&Q;N!z-6Q!z-;:!z-,U!z--!xd,!z-:8!$K`8!zf'!z-BtO2S<?!z-+!%Z',!$LJ'!z-7d!z-Xrfqfp!z-7?!z+/fi!z-~hfgff!z-iu!z-@u!z-Cfc!y~$!yuSI!#S[&Q;Q!$S'5w!#[f:O!yu,!%yb,!xS-!yu::!yu9!zU'!yuBsO2S<@!yu+!%Ho,!$T2,!yu5c!yuXqfpfo!yu7@!ys/fh!yu~gfffefd!yugt!yu@t!yu;fbg02ddS<A!yi&;R!vaNpfofn!$&I6P!v_/fg!va~!v_$fc!va5!$XR-<!$<g%1TQ!$Hw&bO3S<C!s;$!$Hw+!s;$D!s;$WQ1IfbO2S<E!s6$!$^9,!$Hw$<F!wF&b!wF$sO3S<G!s9$a!s9%!$Hw'<HQ1A!s:'!wZ,sO1O4S<IO2S<JO2S<KO2S<LO2S<MO2S<NO!$jj$aQ<BO2Q<AQ<CQ<NfJ!s1$DQ<MfF!s1$EQ<LfE!s1$FQ<Kf0!s1$GQ<Jf^!s1$HQ<IfDfZ!|N'!s$G!$`ARQ;RO;eO4i2R3STKpB212R!%4N$i2S2F!s2%SOBi2T3sfE!s5$TOB!s-~!s-6i2U3RSP!s3$Ui2V4LOs!$mx$Vi2W3DIN!s3$W!,C,=^f]!$c=@!,C,5!+vw%!#5<%]O2!+w%$!,C32!,C,4M!~f/ei2X2MI!}o$Xi2Y2WM!s2$Y!$j9$n20010000!%Q;%000!$MC$5i2Z2MU!s2$Z!sRC!s+$R!sLHS!sL+1!tF;[2_H!s2$[!sRE\4DOUT!s4$\!sTE]2DR!s2$]!sRC!#5?$i2^3y3!$PZ$^i2_3y3!sF%_i2`3y29!s3$`i2a3y28!s3$ai2b3y1!$RN$bi2c3y1!$RM$ci2d3y1!t%%di2e3y1!$RK$ei2f3y1!$RJ$fi2g3y1!#6i$gi2h3y1!tP%hi2i2y!t$%ii2j2y!t#%ji2k2y!s~%ki2l2y!sV%lg02e?!yn1!z<01!,gp&!zi+2me!z~81f0!z~=f0f1O<ei2m4code!tJ$mi2n2dF!s2$no").
Qed.
End KIT.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)

(* 1.4 UBSan: the GOT slots of _length_code / _dist_code (1.3.1: 0x2c280 / 0x2c288, lemma got_tables_cells) are gone;
   1.4 made both tables file-static and deflate_slow addresses them pc-relative (auipc + add), so no walk reads the
   GOT for them (a worker's small U/Z_slow_kit, the same change as a worker's P/Z_slow_kit). *)

(* [comment removed for export] *)
Ltac ld8ro TAB a n A idx v Ev RNG :=
  let RD := fresh "RD" in
  pose proof (u8ro_read usegs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) TAB (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD;
  let RV := fresh "R" v in
  assert (RV : 0 <= arr_get a idx < 256) by RNG;
  remember (arr_get a idx) as v eqn:Ev;
  zs; cbv beta; rewrite (bv8_small v) by lia; clear RD.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma sub_guard : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slow_kit ()) [] "#%Asp%1p%2p%3p%4p%5p'2g001_S10Q10g006LS11g00]oS12g00aGS13f1O2S14g00aeS15f1g02D5S16g00f_S17g003>S18g003cS19O1O1S1:Q17Q!s;$eWS1;Q!s%,!sG&<!s,%=O1S1>O1S1?O2S1@O2O2Q11Q12g02fbQ1@O1S1Af1O2Q12f1f2O2O2g00bjS1B!u-$2g?S1Cg00BSS1DQ1Cf2!tK%!s%~!s%~!s%+!vG&EO1S1FO1!s4%G!s/%!s$~!s$2S1HO1S1I!s2%JO2S1KQ16Q!xP&;Q!x1%LO!y>$MO2!sC-GO1S1NO2S1OO2!yz%h0S1P!w}&_S1Qg02h<S1R!sV$IO1S1Sf0O2O1Q1QQ1Rg02hYS1TQ!xO$^KS1Uf4Q1Cf3Q!tZ%VO2S1W!s3&XQ!tO%Tf4!s0$S1YO2O1O3i201zpB0120Q!yL$Q1CQ!yB$Q1Uf3Q1KO2S1Z!sm&[!sm&!u'%Q!t~$!t]%Q1S!s`'V!sK,O2O1S1\!sI%f0Q!tD'!t?5f3!t%8!sa&!t%'X!sK,!v&%!sq'g02i7S1]!tU-KQ1SO2!u/&^O2g02iYS1_Q15!sL$^!|F$Q1^!sN&R!s<'O3!uF4!so'O2g01icS1`Q!so,!vN&f4!t:&a!tG/b!t4&b!s;&!vP&f1!x6'!w607Q1Cf6!t9&S1c!s0$!su/d!vL&7!s;$S1e!s>&fO2S1gO1O3f1!tf35!sJ&h!so/iO2Q1]Q1dQ!sb%j!uG'!s7%!u&$fQ1dO2Q1gO3S1k!tz38Q1Cf7!su&lO2S1m!s3&n!t7,!t}&8!t}&o!sH&pO2S1qQ!ve,!s~-9Q1Cf8!sO&r!u#+s!u4/t!s~&9!s~&u!s>&vO2S1w!u3$vQ1tO2S1x!w:+g01fgS1y!w@$f1!vK-!tL-:Q1Cf9!wH&!wE4z!tF&:!tF&{!s>&|O2S1}g0149S1~!{{'yO1O2i212H0!zd$1f0O1!tk$|Q1zO2S!zv$j=S21!|Y-!tn%g01jCS2!{I$g02j\S23Q1Df;!tH%2!z'%g02k=!sb'JQ13O3S25O1S26!s<'Df<!sY&7Q1Dg02_jS28Q1Jg02kVS29Q2!x3&2:!wv%!s6+;O2O3pB1000g02l3S2<!sC'!vU$!#3p%2=!#:5$!s7$!v=$=!t@&>!sG&?!sW%2?!vv&!sz,ZS2@Q!sN&!sz$!u;$2S2A!sz$!s7%!sz$>!sz&B!sz&C!zc%2C!sW$!sz-mAS2DQ!sN&Q25!v#&29Q1Df?!sl&E!t@&3!uW-mgS2FQ!sA'!s_+!tM%@!s_&G!sD&G!s_'Q29Q!s<'!sT+A!{h/0Q!x%$!yw&BQ1CfA!v#&S2H!sK&!sU+!x$-!sX&CQ1CfB!sX+I!uw&J!t`&KQ1DQ!x@$!tY$K!sO&!x8$!s3'!t{,<!s;'Q!w}4!t=&DQ1CfC!t=+L!t=&M!t=&N!s6&O!xB&O!sP&!t/'@Q!sI&Q!x24!t/&EQ1CfD!t/+P!sw&Q!t/&R!s6&S!xO&S!xO0Q2DQ!sI&!xJ2!t+&FQ1CfE!t++T!sQ%!t%%U!s3&!xd+Q2FQ!s<'!x_1!st&GQ1CfF!st+V!tj&W!sw&X!sa&X!x|0!s<&!sq2HQ1Cf!y?%!xZ&S2Y!y>5UfIQ1CfH!sO/!y'-UfJQ1Cf!xs'ZO2S2[!xp1[!sa+C!s3,!xp0!s;%!xp4UfKQ1CfJ!t&&\O2S2]!s3&^!x]&^!sv&!x]-!sI%!x]4UfLQ1Cf!z+%S2_O2S2`!s3&a!xJ&a!xJ5!sI%!xJ1UfMQ1Cf!zI%O2S2b!vQ&!x71b!sa2!tT%NQ1CfM!tG&cO2S2d!sN&d!w|0!s<&!s^+OQ1Cf!{T'e!wl0f!{[%!w]+fP!wH/f!{8%!wG$!s2+!wF-!s:&!wE2fQ!t9&f!w0&f!s`&!w0+!sH&!w/2f!|>'g!vr&g!vr3f!|=5fS!v_6!s;'!v^-f!|M%fT!vH-!s:&!sG&U!v5-Q1Df0!#4y8f1!|@&h!zj1h!vI,!s3,!zj0h!vK7Q1Df!~3'i!uv&j!vV&j!vV3Q!sI&!#4?4f3!sj&k!sj&l!vb&l!zV5k!vc4Q1Df4!sg&m!vn6Q!s<'!#9A15!sZ&n!sD&n!zE0n!v|-Q1Df6!#3%/f5Q1~g02ERS2og02F8S2p!#<x&!vE$eS2qO1S2r!vN+f0O2S2sQ15f0!sN&S2tf=Q!sO%u!sO,8!va$!#B[%O2S2vfE!sL&w!sL,@O2S2xQ15f@!sO+yfM!sO&z!sO,H!su%!#4y&S2{fU!sL&|!sL,P!sL%!|7'S2}g02CMS2~Q1:Q1?O2S30!#?V&:O2S3!xv+!#?>%13Q1@!ws'S3!s/+3!sN'!s\$4g02DRS35g02DnS3!#NJ$?f!#Jb$000i222HapB0122S37Q34Q35!si'!t-+pB1!sF$8f1Q1~Q2oQ!wG&:!wG$31eS39O1S3:Q32p-0!s%+!xA$!s%<g019:S3;g02FYS3<g02nMS3=g02o9S3>!#P#$obS3?!s1$30KS3@!#PH$E<S3A!#Rt$2S3Bg030lS3C!sC%joS3DQ!s%:g00kNS3EO1O1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO2S3NO3Q!t`$Q!t[$Q3BQ!t<$Q3LO2S3O!sE<JO2S3PO3S3Q!sH'!s?%HO2S3R!s:1GO2S3S!s4'FO2S3TO3!s$'Q3=!sA'EO2S3U!s7$!vE%31US3V!s1%2>S3W!w%$!tK$X!s['DQ3MO1S3YO2S3Z!u$,!sD%KO2S3[!s:'QQ!st$Q!so&7Q!#ZT/!s%~!s%jLO1!s$~!s$6S3\O1S3]!s4$2Q3S!w|0!wq,!s2$!s/%T!wG1!zd/YO1S3^O1S3_O1S3`O1S3aO2S3b!sZ1`O2S3c!s:1^O2S3dQ3Z!yP2Ug032gS3e!sU'!xO%XQ3UO3S3f!s=4RO3S3g!s='d!{G4!yY$P!t2'g033SS3hO2!s$/g01O6S3iQ3<!#O=$0iJS3j!s5$g02GES3k!sv$!s+,g02GcS3lQ10f7O2f3Q!s2%:O2S3mO4f:!sT'!s=$9O2f5g02HAS3nQ10O1O4S3oO4f1!s|/!sT&8O2S3pf4Q!sR+f2!sA&6O2O4O4g02H_S3q!sE$g02I=S3rg02IaS3s!s;'JLS3tg02JkS3uQ3ug02KKS3vg034?S3wQ!sQ&Q3tQ!sG$Q!sB%cS3x!sB7f<O6g02KkS3y!sb92LOS3z!v=%M:S3{Q10!{P$!#5Y%|g035GS3}g02OJS3!#T@$JO2S40!uK$OmS41O7O7g00W;S42Q3uO1Q3r!t>7!s=:g035n!sV9!u,8Q!u$$Q40g02XQS43Q!tf&3O2S44O4Q!ta$6S45Q!t_+!sp>g02NgS46!x>$!ux+EO1S47O2S48!t-'SO2S49O3Q43Q!sU$g036RS4:!t]%!sc'!#e1$!#hU'4;O1O2O3Q3|O3S4<!tn'8Q!vLXQ!uLNDS4=!uL-9O2S4>Q48!u9-Q!u46;!#gB,4?!u4%S4@!sH'<O2S4AO3!u?M!zx8Q!zs:=O6!xgA!tU%4?O2S4BQ3}Q40!tY&S4CO7!vu~!tF$!vT%AQ!xx0!ve4FO2S4DO3Q4B!vHf!t_@4g02M]S4E!tJ'EO2S4F!v2+G!w0;>O6S4H!vP~!vP0>!vP$S4I!vS<4;O2S4JO3Q4F!vSO!tK@FQ4EQ4B!st&!sra9Q3}Q3|!srK!x;X!t}$>!x'+K!sVB>Q3}g0375S4LQ10!#4Y&:O2S4Mg002`S4NQ1>O1O3S4O!vs'7S4P!u6,!y59?O6S4QO8!s$5g02PM!sZ,vO2S4Rg02Pof0f2Q1~Q1`Q1yO!#km$`g02Qaf0f2O2Q1yO3dg02RM!tv$3f1O3O4S4Si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#o8$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__x9!s4$>i2?5__x1!#h]$?i2@4__p!t[%@i2A4__p!t[%Ai2B4__p!t[%Bi2C4__p!t[%C!#LDLQ11f:Q15f1!#QW'5g037XS4T!#Nd%4U!#R{&u!#Uq'f!|`$Vf3!#Ub,!sN,Uf3f:O2Q1DQ4Vf8O2S4W!sM+11f>Q15!#pS%S4XO2!sa-{Q!sQ0!#Q8%7O2fA!sN0e!t'&9!tO-12f9!tF%5Q1Sf9O2!sh,9O2S4YQ15f9Q!#}@$fG!#P='!s+Y126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0Q4TQ15!#ZQ%S4Z!u3&NO2Q4Yf:fHf@fOfGfVfNfUf9fgf8f?fMf5fTf4f[f\f`feOHi2D7__arith!{;$Di2E7__sat27!s7$Ei2F!s7&6!s7$F!s='G2H2!s2$Gi2H2H!sU%Hi2I3H1!s?%Ii2J3H1!s@%Ji2K3H2!s@%Ki2L2r3!s2$Li2M2q!s2%Mi2N3H25!s3$Ni2O3H24!s3$Oi2P3H2!sM%P!sk'Q3H21!s3$Qi2R2r!t+%Ri2S2q!s2%Si2T3H20!s3$Ti2U3H19!s3$Ui2V3H18!s3$V!tr'W3H1!u_%Wi2X2r!t+%Xi2Y2q!s2%Yi2Z3H1!tr%Zi2[3H1!tr%[i2\3H1!tr%\!s+$Ii2]3H1!s`%]i2^2r!tY%^i2_2q!s2%_i2`3H1!s3%`i2a2H!tq%ai2b2H!tp%b!s+$Hi2c2H!to%ci2d1r!s1$di2e1q!s1$ei2f2H!tl%fi2g2H!tk%gi2h2H!tj%!xZ%Gi2i2H!ti%iO2!#u,+i2j1bn211212j0!s#$211000!s'$i2k2b!tz%k!s+$ji2l1H!se$l!#ul'i!#^%%jQ1kQ!#xm+wQ!#wk,Q22!#wf1}Q!#v=-!sE&!#v{$3!#q0/;Q1Cf:!{c&[O!#x+2!#q05<Q1Cf;!sX&\!sX/S4]!#cO/4]!#57&1C!s3,!#cO-!s;&!#q,;=Q1Cf<!t:&^!t:1_!s=&`!#4+$4!#jB$!#ci-!sI&!#q&;>Q1Cf=!tr+!t%,a!t%&!$$6%4b!#d$3!sI&!#p|8?Q1Cf!#x5%4c!t%1!#jo&!#dB/!s<'!#p|7@Q1Cf!#xs$S4e!st1!#j,$Q4f!#d\-!s<'!sn2AQ1C!#b{'!sk,!sR+23Q!#vw&!xc+2I!#hh0I!se'2J!#h`1!s@%!x702M!w`%2!#m~$!#hK/!#nt$!w`02Q!w4%2Q!#h64P!v>229Q!#ts'!#h+0T!sP3WQ2V!#gr/V!uh,Y!un%f!um2f!ul0f!uk,Z!#nq0!uj7\!uj&\!uj3!#sH%!ui1_!ui&_!#n]3K!uh4!#rH%!#n]1L!sN3cfM!ue-!#rB%!s@$eQ!#nO'P!#nO9!#ye%4g!}~1g!ux'1C!s3,!}~0g!v%5!#kp$R!sx&!#np$S4i!v>%4i!v>3Q!sI&!#nO5S!sj&!#o'$S4k!vT%4k!}M5j!vU4Q1DfT!sg&l!v`6Q!s<'!#nO1U!sZ&!#nm%4m!|q0!#oA&!sT'V!|Z4!$3L%!v}-o!vs0!$1m%O2Q1p!vk1!s@&!vk1v!vV%1v!vV4!$1^%!vV1|!vA%1|!vA4!$0m%!|Z14!v77!s<'!sP,;Q27!sH,:!s:$?!s+$rQ2tQ2uQ2vQ2wQ2yQ2zQ2{Q2|Q2}Q30Q33Q37Q38Q!#lpQ!s%&3;Q3<!#dP,!#cN$_O2S4n!s:'N!s/'O!#d^,EO1O2S4o!#cl185S4pg038aS4q!t2$;Q4?O1S4rg039BS4s!sh$@!sB$!z3$tQ19!s7&3AQ3\O1O2O4!sz&!#e|:!s%%aO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO2S4{!#dj3!ss$4yO2S4|O3!s6'uO2!#gY7!tI'4zO1S4}O2S4~!sB04wO2S50Q3N!sf+!#fK-!#l3&3]!#hk$U!#lk14vO2S51!tt4bO3S52!#fc'!tf&4pQ!vu%4;Q!vh%!v]21;Q1H!#j#$!vb$!sW,7Q!wA0:O2!s_,17!#cS%!w>%!#hu'!#hg4[!#nz2!w[44}O1S53O1O1S54O1S55O1S56O1S57O2S58!wX956!#a6$!sB14~!s:+4n!#jw/O3Q3hO2S59!u#?4oO3S5:!u>4!#s<+!x=,!y82x!t^-50!sK351!t{,c!tg2!tk+!wG?!$LG~!$LG~!$LG%!#p}%!s$~!s$D!{#2;!s%~!s%~!vo%;!s%~!s%w4r!wgF!s$~!s$~!s$A!#5y$59!#873!#~&&55O2S5;!~|,!sE24O2S5<O3!s?-d!#82,!sZ/!#92$:O2S5=!#90/!sE$5=Q3T!s:,S!#4P3!tR,4|!#4v+51!#4U0!#;61!t|13DQ57!#qP&!sG158!u:0b!sv'!#72:!uC%SO2S5>Q4o!sw,g!tI:I!tD45>Q!$+<,5;!s/'<!uq3!w1&3!#7h1b!#7K2!#7M&!s$'3O3!s4,!v3,!v]+!vz,0!ti,!#}4'!#A^-[!w%F4{!vt5!#?y$!v$+P!vt<!#:r5S!x^62!sL'c!u934nO!$#&-!v,5!v%$Q!#~~'Q!#~y%Q!#~t3Q!#}l$lQ10f<O2!#}n$!s?%mf6!#~,+!#~V-of3!#~[/;O2f7!sQ/O4Q!#~G%!#mPt!#n[,!#r7~!#r7/D!#ua+<!#u@b4QQ!#wj~!#wj&!#t2=r!#@j$!#w\~!#w\$Q4EQ4D!wu'!sSAD!#{,/!v>~!v>%!#~I+!$+6$5?!vN-@Q4D!v;~!v;-J!v;IJ!v;~!v;6!$&1$4>!u}$!y^6!$&=$J!vAe!#}O<@O6!~;~!~;0J!$$v:4A!#}>r3}!#}>i3|!yU$9!#}>|g039c!u,$OO2Q4EQ5?!zjH5?!#}u/!tjE!#}<DAO6!#}96!s$'Q4RQ4SpB21!#qu%!#nO$!#{F$!#{>$!#{6$!#{-$!#z~$:!#{V$!#{N$!#{F$!#{>$!#{5&m5__x1!#{6$mi2n!s5$!#o'$n!s+$@!s+$A!s+$B!s+$C!#Z_S!#xc'2O2f<!#yM/!#{$,=O2f4!#yT-1f?Q!#zL02m!sU,>O2f8!sU0!t3&;O2S5@Q15!#nf%O2S5A!sj+f7!si,?O2f=!si-!sM-Q1Uf8f?O2!sT,@!sT%S5B!tB/5@fF!tq0EQ!sG/5f=f>O2Q12!$fA%!tv'Af=!s=&f<!#a?$!u6'!s>$5f=!#{}&M!sr%!s+t!#|=`m!s+$n!#|I@4ZQ!$R5$!$lm$f:fAfH!#|?'@fUf9ff!#|C%7fFf6!#|I1dfeON!{M$D!s+$E!s+$F!s2-G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!sn%O!s+$P!sJ-Q!s+$R!s+$!|m%T!s+$U!s+$V!sz-W!s+$X!s+$Y!s+$Z!s+$[!s+$!#zH%!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#yz%!s+$c!s+$d!s+$e!s+$!$/^$g!s+$!#yX%!s+$!#yR/Q20Q!$o|'22O1!sC/!#yj;!sn$!#yd%!sU$l!sU31!sU;Q1T!$yF%g03:FS5Cf3!#fY/!$VZ%NO2S5DQ!$VO+NO!$VO'O!$VO'5E!s/'F!$Uj%!$V:%N!$V:+!to$2S5G!$V40O!$V415HQ3:Q5Ef4Q39O1S5IQ32Q10!#J3&!#J1+lQ10f1O2S5J!#I,B!#7S-!#=i9!$75FQ!$70$4MQ4NQ1GO1!#<R+7S5K!#7zB!#69%!$\V'!%--+4!$2_%O!#54$L!~2/f0f:f8O!$'>$Di2o6__sat!t-%oi2p!s6%!$$?$pi2q!s6%!x\%q!s<'r!s<%!sl%!$%T$oO2O6Q1TQ!%$B&5CQ1[Q23Q!%$[%!#oT,W!#oT0W!#oT'X!#oT1W!#oT5CQ1Uf5Q1aO2S5!$h5%5!y^&5N!#oi3!sI&!$jL56Q1hO2S5!$h&$S5P!#o~$5P!#o~3!sI&!#sA0c!#o~6!s<'!#s7+nQ1!#r}/1!#r},s!sr$3!#5V%!#yZ+:!#yZ/:!v='4[!v=0!s?&!v<0!$&S$5Q4!#yZ4;!u~5!$%m$2Q4^!#yZ3<!uh4!$%D%!#yZ1=!sN24cf>!ue-!$$y%!s@$!#yZ$!#rl,!#3#-5DQ5FQ5GQ!}h'Q!}a<!}WE!}La!#K$5!}DES5Q!uU$tQ!|~1S5Rf0f@f7!}%,s!|K%!$3D$si2t!s6%!$7$$ti2u!s6%!$3F$u!s<'v!s<%!$3n$v!sb%!s+$!}a%!#8f$!#9J-!#9>4!#92-!#9J-!#9>/!sz-l!~1+K!~1,KQ23f!#~]1f3!zo0!$j;'1V!zo13!zo51a!#8P%a!zo44!zo51h!zo%1h!zo45!zo56!zo76!sN21lf!#zV,9!%0/%!s@$r!zo,!ziG5QQ!x[$8!x[/w!w}%!yB%w!s+$!#6-$p!s2-o!sD-1!weQi2x3Hbs!zC$xi2y3Hs!s3%yi2z2!s?&zi2{2!s>&{o").
Qed.

Lemma sub_guard_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change (Z.lxor ?a 9223372036854775808) with (Z.lxor a (2^63)).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  match goal with |- Z.b2z (?a <? ?b) = Z.b2z (?c <? ?d) =>
    destruct (Z.ltb_spec a b); destruct (Z.ltb_spec c d); try reflexivity; exfalso; Z.div_mod_to_equations; lia end.
Qed.
