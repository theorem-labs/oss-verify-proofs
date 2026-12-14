(* reloc-zl14c *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_defl_kit () := KReplay.lz_vm "#$L8I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:!v:q4UnpW1U:Z_defl_kit4DINV!tW25Logic3and!tP|6Z_drep4DREP!t1~rep4doutC!yz~ate7ds_strmI!u@xP:Z_slow_kit3Box00!wv3Peano2le00C!yi<lengthI!{A=Z00!vE~tate:cs_out_rev!z082e!uR5!u8,4list!tru3Lib4Step8rw_cells!zNx3Lib5Image5usegsC56Stdlib6ZArith6BinInt1Z3addC!#4R?;bv_unsignedC!z0~!z0%4r_sp!#5h=Z03!#4T~!#4T$:!s/$frame!xnw5Frame3stk!t+}5munch!vI~!vI&6!s/$W!u?~wmono!t-w3Mem7mem_inv!~ExExec3evt!wL~!wL&=!s/$post_gen!uCw6MState2MS!{x~mkR!#4:@7Z_to_bv!#46~!#46'gp!t5~!t5,t!t5~!t5-s3!t5~!t5-4!t5~!t5-5!t5~!t5-6!t5~!t5-7!t5~!t5-8!t5~!t5-9!t5~!t5&5r_s10!t6~!t6/1!#?X~!#?X%Z_DEFL_EPIK!#NeB2!#7$r6Common8PropExec7seg_romC;!um~!um$4DKIT8!s4$din!w,z!#NX%3!t0}!uH-5dc_lo!#H=;2le!#HY<sub!toz<!to&ifaceB!z&%ATE_IN_STACK!#<d@D!#Ix,_in_range!#Hr?1!uw>t!t;A:bv_modulusC!#Nt68eq_ind_r!{l~!{l$6v_addi!t|A9bv_!v7%!#YyF1K!#[TC1!wQB!#A7%_obligation_1!#R<9q!#R<>prod!#\i-!sF81K!t$;1!#Rv{@!uX'lit_self!ya<7add_0_rC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop01!szA7Prelude4sext!zF~!zF$8alu!zH%!w9v8StepFast;sf_evt_ste!#T,@2!veHinstr08K!veItree!t#C!sS11!#;lC!x1<?!s<2>!t,$!sE+:fetch_word!|L=bool!|L?!sF$2!tPZ8is_ecallI!w0M0!zoBDecodeC:d!s-$_any!yd~st8sf_congTK!uyY>machine_result01I!snY=!sn'!#kT%!#c6;3snd!sC=fst!x:Z=ov_read_bytes!yG<3nat!#l4-!sE71!#;~Dextract!#mg?!{~L6BvBase@le!u3%_to!{|$!#Jb~!#Jb'ra!#8E;9add_assoc!#>^76!#>^$!#WLwCells6c!x:%!t/|4cell!#<Px3Mem3le8!t&{8load_u64!#>]|!#jU&!|e%at!#7'<list02I!wn~ell00!xw~!xw$!#X8~!#X8,2!t5~!t5-1!t5~!t5-0!y,B1!~~}7cell_atI!#7t?0!tO}5csize!#5s;sym!~]{2w!#7]<6of_nat!~w|=wa_of_!#gG&!ut78eq_trans!tS|D!#S,'!#L4&!#v]C6!sK&!#Jd~xec9b_add!#Kvv!#D#/<sf_load_goal!#JHM6!sRHmsize04!#HFA1!uX~st?sf_install!u`$I!#Q4C4core00K!sOJ!#Q2I9bvmap_set!#O~~t;sf_pair_eq1!t7~!t702!#5rwFrame;stk_releas!#_o<>pow_pos_nonneg!#`?<pow!#Yr74True00!s_<:pow!t'&!#8t;:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vh$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKin!#Tk=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!slF!#YY<!v`%1!wG<8B!um&!sH6!zT-CZ!sT$Checker_sound!sXA=!sX0C!z+<4f!#Oh~s:!#KG$!#BD$!tR4;ZifyClasses;rew_iff_rev!sQB5mkrel!#@F8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!zrI1!#A9En!#A^Enot!#fkD2w!#:Gw!$/#%6ret_pc!#@iM!#RjxExec8evt_done!#km9x!#l/93and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition Z_DEFL_EPI : Z := 0x18164.
Definition Z_DEFL_LF : Z := 0x18158.
Definition Z_DEFL_TRAP : Z := 0x18460.
Definition Z_DEFL_DISP : Z := 0x1738c.
Definition Z_PUTSHORTMSB : Z := 0x18614.
Definition defl_frame (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].
Definition defl_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
   (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].
Record defl_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctx {
  dc_lo : lo <= bv_unsigned (r_sp r) - Z_DEFLATE_IN_STACK;
  dc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dc_lay : dlay_ok L;
  dc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  dc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  dc_relro : relro_clean me;
  dc_din : din me L inp }.
Definition DINV (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells usegs m (bv_unsigned (r_sp r) + -64) (defl_frame j0 r))
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -64)
  /\ munch (defl_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.
Definition deflR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_S L)) x10 x11 x12 x13 x14 x15 x16 x17 (wz flush)
      (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.
Definition DKE (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w y13 y14 y15 y16 y17 y18
                         (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).
Definition DK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).
Definition DKB (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 (wz (ds_status X)) y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_DEFL_DISP) fc None m' (seg_rom usegs)).
Definition DKL (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  DK L flush rest0 lo r F fc me Q Z_DEFL_LF X.
Definition DKS (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).
Definition defl_post_gen (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (w : word) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom usegs)
    /\ munch (defl_W L rest0 lo r) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned (r_sp r))
    /\ DREP m' L dF /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).
Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Section DKIT.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Lemma defl_din : forall m, munch (defl_W L rest0 lo r) me m -> din m L inp.
Proof.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold defl_W. cbn [disjoint_from]. rewrite zb8_length.
  below_open BEL. pose proof IO as I0. io_open I0. unfold zlength in *.
  pose proof (io_is _ _ _ _ IO) as J1. pose proof (io_iw _ _ _ _ IO) as J2. pose proof (io_ip _ _ _ _ IO) as J3.
  pose proof (io_ih _ _ _ _ IO) as J4. pose proof (io_ib _ _ _ _ IO) as J5. pose proof (io_io _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.
Lemma defl_relro : forall m, munch (defl_W L rest0 lo r) me m -> relro_clean m.
Proof.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  eapply relro_clean_munch; [exact RELRO| exact MU|]. unfold defl_W, RELRO_LO, RELRO_HI. cbn [disjoint_from].
  below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_s L LAY) as (_ & _ & _ & Is). pose proof (lo_w L LAY) as (_ & _ & _ & Iw). pose proof (lo_p L LAY) as (_ & _ & _ & Ip).
  pose proof (lo_h L LAY) as (_ & _ & _ & Ih). pose proof (lo_b L LAY) as (_ & _ & _ & Ib). pose proof (io_img _ _ _ _ IO) as Io.
  repeat split; lia.
Qed.
Lemma defl_epi : forall (dF : deflate_state) (w12 : word)
    (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : mem),
  DINV L rest0 lo r me dF m' ->
  evt usegs (defl_post_gen r F fc L dF w12 inp rest0 lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w12 y13 y14 y15 y16 y17 y18 (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_defl_kit ()) [] "#++Jp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001_S10g002BS11g002`S12Q!s%1g003ES13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%[g003jS1;Q10Q11Q15!t=%<O1pB1000S1=g004Lp,1Lp,5rest0p,2lop,1rp,2mefDf0O7g0063S1>g006NS1?f1p,1LfEO3Q!s;$81S1@!s;%!sm'g009TS1AfEO1O4!sM%;;S1Bg00<cS1Cg00==S1Dg00=]S1Eg00>;S1FQ!sZ&1O2Q1DQ1<!sx'O2S1GO2O1!ss%?eS1Hg00@?S1IQ1<O1S1JQ1Jg00@_S1Kg00BAS1Lf2g00CfS1Mg00DCS1NQ19g00DmS1Op,1rO1O2S1Pg00FTS1QQ!w@%RO2S1Sg00G2f0!sM$2S1TO4i202j0pB0120O2!tY%H_S1UQ1Lf1!v[$Q1S!uh'J=S1Vg00K]!w%8O4S1W!w-%1!vj'MFS1XQ1L!s=+g00NfS1Y!t/$O2!s$/g00PFS1ZQ1Lg00QcS1[!x$%1Fp,2fc!wl$FfEp,3inp!tM22meO:g00SSS1\g00U1S1]fDg00VOS1^Q19Q1SO2S1_g00W5S1`!vL%g00X\S1a!s4%fCfBfAf@f?f>f=fEf<f;f:f9f8f7g00ZCS1b!s^+[jS1c!s4+]QS1d!s4+_8S1e!s4+`_S1f!s4+bFS1g!s4+cmS1h!s4+eTS1i!s4+g<S1j!th&6f5f4f3OOp,1FQ!uH$g00hdO2S1k!v>$g00jQS1lQ1:O1S1m!yB$k3S1nQ1LO1O7O3f0Q1?f3!vh$G!wj$Q1@f4!x=/Q1AfH!{L&Q1BQ1C!zw$EQ!{3%H!{3'!z{'Q1HQ!zi$Q1KQ1Lf5Q1SQ1TO4!yl-Q!yg%4!yg0Q1VQ!yF'4!tZ&!yA,!s8$!y<$4!y<1!u&&5!u&3I!u&=I!u&C6!u&=5!u&<5!u&45!u&+5!u$1ZQ1LQ!{47JfI!{4=Q1\Q1]fHQ1_Q!zm'Q!zh+GfFfEfD!zp&I!zr+<f;Q!zc'Q!z^'Q!zY'Q!zT'Q!zO'Q!zJ'Q!zE'Q!z@'Q!z;+!{i&!z;'!z-%Q1mf6Q!yt2@f7!w`3K!w`=L!w`C9!w`=8!w`<8!w`48!w`+8!yb4!tc4M!tcC:!tc=9!tc<9!tc49!tc+9!yCHNfM!yCDL!yC9KfJfIfH!yK&M!yM+@f?!yCu!zD&!yC5:!yC3!wA4O!wAC=!wA=<!wA<<!wA4<!wA+<!x|2!t=1>!t===!t=<=!t=4=!t=+=!xVFRfQ!xVDP!xV9OfNfMfL!x^&Q!x`+DfC!xVu!yW&!xV5>!xV3!vs1@!vs5!sG1A!sG1!w:,A!w:<A!w:4A!w:+A!w:FVfU!w:DT!w:9SfRfQfP!wB&U!wD+HfG!w:u!x;&!w:5B!w:/!#G6$f0!vq,C!vq'!vk,D!vk<D!vk4D!vk+D!|<0!so$E!so<E!so4E!so+E!wZDZfY!wZDX!wZ9WfVfUfT!wb&Y!wd+LfK!wZu!x[&!wZ5F!{n3!vM$G!vM<H!vM4H!vM+H!w<-!sX,I!sX4I!sX+I!v}B^f]!v}D\!v}9[fZfYfX!w,&]!w/+PfO!v}u!w~&!v}5J!v}3!v6,K!v64L!v6+L!vf+!sD,M!sD+M!vR@bfa!vRD`!vR9_f^f]f\!vZ&a!v\+TfS!vRu!wS&!vR5N!vR3!uz,O!uz+PO2g00l[fQf5!s1$nKS1ofQ!#C_$3inpO3g00om!s7,!#Sv8p,3CTXO7g011US1p!sD$g0121S1qQ1Pg012NO2O2g014EQ19Q!#Q{+!wh$pg0158S1rQ1!tc$15VS1s!s`%62Q19O1!se&6[S1tQ1:g0179S1ufgg018`S1vQ11!#WL&19HS1wQ!#WO$O1S1xO1S1yg019mS1zQ1yQ1rg01:PS1{!s4%O2O3S1|O2S1}O2!t/%;CS1~g01;]S20!#WB$O2S21g01<=S22!s9%f0Q1_O4Q!s6+h!s6$S23O3i211bpB!v$$24Q1tQ1EQ1NQ19fgO2S25!s6$~Q21!se+!#OY$f0O2S26!t$&!sp$21z!sp$2!sm$:fgQ24g01<]S27!sg/fg!tN&8O2!t&'8Q28O3e!t&%Q2!x\$1=7S29fgO1O6Q1MQ25!u}$g01>aS2:Q25O1O6g01?BS2;g01?jS2<!w6$@VS2=!vV$9Q1|O3S2>O3S2?g01AAS2@fg!sC$|O3O6!uU32?!uK&8Q21eO3g01BjS2A!}A;ifh!}A?]!ue$!}>6ffefdfcfbfaf`fh!}N/!}>u!#5{%!#Tc01DSS2B!#^{&w!s/-w!s81!s%%xO1S2CO1S2D!zs$2EO1S2FO1S2GO1S2HO1S2IO1S2J!{=%!#Gj$S2K!~T+U!~T'Q1z!{u$7O1S2LQ2B!tE-!tH1!s}%M!sx-!|A%2NQ1{Q2LQ!}o$3S2Og01E1S2PQ2<!t,'!sn%!#aE$2QO1S2R!t:$2Q!s4%SO1!sl$!s<$!t3$2O3Q1z!s8&!ui%T!sI'T!sD%|O4S2U!sF$4O1S2VQ1\g01E]S2W!yW$!s+?g01FJ!#Xg$2Xg01G7S2YQ1:fVO2Q2XO4Q!s5%]O2S2Z!s8/dO2S2[!sr'X!s<%!xt+!sd&S2\!sW'!z1+O2S2]!tX1!sd+b!sI,^!sg&_!t>&`O2S2`!sX4j!t>2aO4!tq+gO2S2b!uq7!se&f[!s^+c!s8&bO2S2d!t54h!t52e!t3+fO2S2f!uF:d!uF,g!s`&h!s^&_O2S2i!t_3X!t0+jO4!uA$1m!x0=!s\'\!s\+k!s8&cO2S2l!t^4g!u=2m!wd,a!ty,n!uD:c!sI,o!sg&p!t>&hO2S2q!tf3Y!t7+r!w],Q1!uq$s!uG?Z!s_+tQ!s}4!#3V'!sK+u!wT+eO2S2v!u6:e!s]2w!s[&^O2S2x!tR3W!sN+y!wQ%O4!#4\+Q!#4W+!~~$2JO1S2z!#3m-{!#3m4O7Q27Q!#kp$2LO1S2|O1S2}Q2YQ2|Q2OO2S2~!#9}%}g01GYS30Q1LQ2KO2Q2~O3dQ27g01H[S31g01I;S32O2S33Q1~Q!s9%[S34Q2OO1Q32!sW%Q1;Q20g01J[S35Q1EO2S36O1S37Q2YQ36Q22Q!s?$Q2UQ2VO4O2S3!#;V%37g01KGS39!s{&8O3dg01L8S3:Q21Q21g01M^S3;g01NfS3<Q1\!zs=!s+%yQ2x!#3U%vQ!#3+$!~s+!~Q'aO2S3=Q!~2%S3>!xy-!s+%kQ2lQ!}B%!~E+hQ2`Q!z-%S3?O4S3@!|RC!#5-$S3AQ2[Q!{z%!{i+!{G'iO2S3BQ2t!t#%C!s=%g01Om!yr$:f0O3O2!t&1c!sL+PJ!sL1!zp$!#3<'wQ2iQ2jO4S3D!z$-!yY-V!#Ev,2i231tpB0123!#>f,;Q2<fhQ2>O3!#A=&f0O5!#A4$Q1uQ1_Q1vQ1yQ!#CX$!{$2!#D-,O1O1S3EO1S3FQ!#Cw$3FO2O3S3GO2S3HO!tC%~Q20!{4$:O1S3I!#Cu$3J!yc$I!sH$;Q1JQ3Ig01PgS3KQ1LfVf0g01QlS3LQ!s%7g01RK!#<M33M!~A'g01RjS3!#r>$1SSS3O!s1%T1S3Pf0O1O4S3QO2S3RQ1mi241xi252bsn1011240002101250!#E_+!t}%!t-'U1S3S!#5B'3T!#DN$3UO3!#Eq%3V!vt'!#pO$MQ1SQ3HO2O2Q3Vg01VXS3WQ1PQ1RQ3FO!}S$1E!sO$PQ1Q!#wJ$2S3X!sb'FO2S3YO3g01W;S3ZQ1EQ3X!#Fl%!vq7Q!vl%WQ26Q!v;$!ud$!uY;!u2+!#G3$;Q1JO1S3[!ui$Jg01WWS3\g01Y8S3]Q!ut+1S3^O1O2Q3[!tW;f0!tI@S3_!tL$i261o!tQ$6!vZ&!t3'!ya&!t&/!}%%0O2S3`!sl&a!u:,1Q27Q3JQ3U!#4O%JQ3U!sE$eQ!y-$Q!y%$Q3Pg01ZYS3b!uG-O1O4g01\5S3c!s=/6!vo&V!xB&3XO2S3d!vz$g01]VS3e!sF&Sg01_@S3fg01_`S3gg01aAS3hQ3MfCO2Q3fQ3gQ3]!#>>+1S3i!s=-c!s=,j!s=-b!s=,k!s=+g01bbS3l!sB,m!sB/dIS3n!sB,o!sB/f0S3p!sB,q!sB'^g01gWS3rQ3gO1O3!s$/S3sO3S3tQ!}U:!s%~!s%B!#HB43u!s95v!s95w!s95x!s95y!s95zQ3^Q3MQ3dfB!#<4%3gO1Q2Y!ve%O2S3{!zB%!sA&g01h7S3|Q3tQ3zO2Q3{O3e!#=I$iYS3}Q3MO2S3~!zv$}Q3Mg01j8S40Q!|w$3eg01kXS41!#48$l4S42!#3&$g01mOS43Q3zO1S44O2S45O1Q3dg01moS46Q3XQ45g01oVS47!#3H%!s:$!u3$E!{:$Q41Q1EQ45!s@$1!#4D,MQ1RQ44O2O2!sE$!#4n&44O3O4O4O6!s-$<O6Q3Yf0O6i271HpB2127!#5_,!}7$1_O2S48!#5j%g0204S49!#5|'6g021bS4:!sR%Q!#R{'3G!zB$4;g022GS4<Q1_Q1y!s>%6!#3,1g0241S4=Q1LfUQ4;Q3MQ1JQ3QpB0125S4>O5!#3D$4?!~}&!sg%!s5$Q3JeO3Q!#SO<jfi!#SO=!#=P$!#?B-3CQ!#FS2cQ3B!#>&'!#=q$S4@!#=t=Q1zQ!#Q652!#Q?512!#QZ;3E!{+-4A!{?44B!s95C!#Qu%4CO2O3S4Dg025[S4Eg026GS4Fg0273S4G!#QE,3!#Qe-!s{$!sa$H!sI-!#RM'4I!sQ-A!sQ%Q3GO5S4JQ2V!#D`23>Q3TQ3?!#Lo$!vR+!#HJ2wQ!#HB/4K!#Ag6S4LQ27Q!#H5'4DO2S4M!#H5&Q!#H0%{O2Q4MO3dQ!#Gs&Q34Q4D!#Gn-!#GV4!u4$O!}D$N!#GV&Q39!s^%4NO3dg027SS4O!y~$!tb%fV!zm&4>!#;M/3!#Hu$29@S4PQ1=O2S4QQ22Q!s4$g029iS4Rg02:RS4SQ2RQ1:Q4Hf0!#F]<!s+%jQ2i!#H<%f!#H<5d!#H2&4T!zp$!wO/!#G;$eO4!#HL,hQ3=!#G1&4U!#Q[D!#I`$S4VQ2v!#H/:jO2S4WQ2cO4S4!sT$Y!|^4kQ4W!|^&!#If'w!#If,4ZO4S4[O4O5!yE$!#3g$2{!yN'VO2S4\O3!y<'O5fWO4O2pB0124Q3;Q3<Q4LO2g02;BS4]!#?v%!#3j$!w{,O5S4^Q3!#uO$_f0O7Q3!$<>&!sk%!{524TQ3TQ4UO4S4_!vL,4YQ3`Q4Z!#Ih'!{#-W!#Ih-!#Ic%!t=$g02<kS4`!tj'!tW1O5O;!#Ii>2DO1S4a!#IM%4a!}i%bO2S4c!#IM'!#EG>f0!#EFE!#CP0Q!#?l'2S4d!#79%e!#Gt'4f!#Gt54c!#:#$f!#:#,a!#Go56!s|%g!s]'aO2S4hO3Q!#Gj$4g!#GjDX!#GjH!u$+2Q1tQ!#Gb&Q3\Q3q!#GJ03_!sS,!#Fl'p!#Fl23a!sL,!#FQ&4e!#FQ'4e!sE$!#FQ2Q3b!vm,1O1O4Q3c!s8/!#FG&W!vm&4gO2S4i!uW&e!sA&S!#D:&hQ3MfDO2Q3sO3S4jQ3yQ3q!{M$ifC!#A+5qO2S4k!#A+/Q3|Q!s`$O2Q4k!u&$!#@o+Q40!v?%3eQ4!uu$!#@`&Q43Q3yO1S4lO2S4mO1Q4iQ46Q4gQ4mQ!#@Q$4g!s5&!#@Q$4g!#@Q+m!s@$!#@Q4l!yP%m!yP-l!#@Q34hf0O6!#@L248!z7+9!zD+6Q!#@744b!#@7$nQ!#@2'!s9$!#@22!#3A+n!#3A&!{f&o!xM&!x\&oQ4e!#?yCkfj!#?yC!#3f$4[!#3X=!#?LB!#?U1!#?L32!#?F%S4p!#?/4q!s95r!#?B&!#s<$4sQ4EQ4FQ!#?3/5O1S4t!#>c,q!#?6&u!sL&!#?%/p!#?%%4bO5S4v!#?%/!#6a-!#7+/VQ4d!#9v'4XO4Q2s!#6}-!#`i5!#?K$IO1S4wO1S4!#JX+2S4y!#7T6S4z!#?U0sO2S4{!#?U14KO2Q4{!#?U3s!#?UAv!#?U'|!#?U/sO1Q4|O3dQ!#?P0W!z8+!#41/3;Q!#?@,Q4RQ!#?6+u!#?6DrQ2`!#?6%b!#?65l!#?6'}Q3T!wJ32v!#?6$!#?P+hQ2d!#>8%~!s^$50!#?9B!#@]$S51Q2f!#?9:kO2S52Q2kO4S53!x\%!sn/3AQ5!#_r&!#@j'w!#@j,5!#fv$!#?3-4KQ!#?$1X!#?$4zO2Q!#>{1!wN,O5S55Q4d!#>{E!u};51!{//53O4S56Q3`Q5!#as+!z[-X!#?1:Q!#?+'!t`2!#?+B!|$%2SO1S57O1S58O1S59!#?<%59!}o$5:O2S5;!#?<FX!#?<W!#XF&2S5<!#6T$5=!#?<'5>!#?<55;O2O2Q5>!#8j+59!#?<42C!s|%?!s]'9O2S5@!#?<'5?!#?<DY!#?<H!u$+!#?<4o!#?<3!sS+!#?<'n!#?<5!u{,!#?<%5=!#?<'5=!sE$!#?<7n!#?<3n!#?<3X!vm&5?O2S5A!#?<-X!#?<2E!#?<&5BQ3xQ3oQ3MQ5AfD!#?<5oO2S5C!#?<3!s`$O2Q5C!#?<6o!#?<;xO1S5DO2S5EO1Q5AQ46Q5?Q5E!#?<%5?!s5&!#?<$5?!#?<'5!sC$!#?<45D!yP%E!yP-D!#?<35@!#?<9!z7&!#?<$!s3$!#?<65:O3O3S5F!#?<+!s9$!#?<9WQ5F!#?<05G!xM&!x\&GQ5=!#?<Clfk!#?<C!#48-56Q2sQ54O4S5H!#3t=!#WsK!#?M9!s%%!#3a$I!#?4'5J!#?G35!#mF45L!#?Z%5L!#4:$M!#?Z6w!$%i$5N!#Wo-!st$!sZ$O!#?_5!tM$2O3Q5:O5S5P!#Wb5!#;;75<!#;;'!#;&$Q1mQ!v]+!#W~4!#?O/5Q!#7r6S5R!#?O/5MO2S5S!#?O2yO2Q5S!#?O25M!#?O@!uP$O4O2S5T!#?O-!s^$5T!#?O4X!zK+!#4D/!#?O=5O!#?ODtQ3=!#?O%q!#?O5[!#?O&5U!w:3!#>X%eO4Q4W!s@'hQ2l!#>N%VO!$&<E!#@s$S5W!#<^-!sE&!#?L&lO2S5XQ3A!tW%!#W\34VQ5X!#?L$!#A$+w!#A$'5ZO4S5[O4S5\!#?R2y!#?R2Y!#?R35R!#?R4!wQ,O5S5]Q5<!#WOK!vf8!zz'4WQ!vU%S5^!~m-YQ3`Q5[!#?`'!zl-Y!#?`E!tn1!#?`C7O1S5_!#?P&_!}`%`O2S5a!#?PFY!#?PWl!#?P+b!#6h%c!#?P+d!#?P6a!#8~$d!#8~,_!#Wf57!s|%e!s]'_O2S5f!#?P+e!#?PDZ!#?PIc!#?P;m!#?P4c!#?P2l!#?P6c!#?P2c!#?P+c!sE$!#?P7l!#?P3l!#?P3Y!#?P&eO2S5g!#?P-Y!#?P2F!#?P'hQ3wQ3mQ3MQ5gfE!#?P5mO2S5i!#?P4hQ3wO2Q5i!#?P6m!#?P;wO1S5jO2S5kO1Q5gQ46Q5eQ5k!#?P&e!s5&!#?P%e!#?P+kQ5e!#?P6j!yP%k!yP-j!#?P4f!#?P:a!#?P-a!#?P:`!#?P$l!#?P,`!#?P<XQ5l!#?P1m!xM&!x\&mQ5c!#?PCmfl!#?PD^Q1mQ5\!#3S=!#WfE!#?0-!#??78O1S5nO1S5oO1S5pO1S5!#Wa45r!s95s!#?@&s!#4&$t!#?@62Q5NO1!#?=/r!#?=&!#Wv65!#X<%Q5`O5S5!#Wv0!#6l1!$;A:5b!#:L%w!#9g-5ZO!$9rA4!{&$!#?V/y!#7h6S5!#X#05tO2S5!#X#25QO2Q5!#X#35t!#?VA!#X#'5!#X#/!s^$5!#X#5Y!zQ+!#4J/!#?V>!#X#EcQ2d!#?V$3B!#?V5v!#?V%!#;k3W!#;k'5!$7j'hQ2[!#>U%O4S5}!#?SA!#@w%S5~!#?S=mO2S60Q4!#<u$61!x{351Q60!xj%!#A++w!#A+'62O!#Wy45Q!#?M2Z!#?M4!#Wy5!wH,O5S63Q5b!#WyF!u}-61Q3`!u51w!u5/62O4S6!z|,!zU-Z!#??D!t`2!#p#CCO1S65!#??%65!}b$66O2S67!#??FZ!#??Q^!#6F$68!#?-'69!#?-567O2O2Q69!#8\+65!#?-458!}o$6:!s]'5O2S6;!#?-'6:!#?-D[!#?-H!u$+!#?-4k!#?-3!sS+!#?-&!$Ua+!#?-,!u{,!#?-%6!$Dj&JQ68!sE$!#?-6!$5G+!#?-&!s8-!#?-&Z!vm&6:O2S6<!#?--Z!#?-2G!#?-&6=Q3vQ3kQ3MQ6<fF!#?-5kO2S6>!#?-3!s`$O2Q6>!#?-6k!#?-;vO1S6?O2S6@O1Q6<Q46Q6:Q6@!#?-%6:!s5&!#?-$6:!#?-'6@Q6:!#?-56?!yP%@!yP-?!#?-36;!#?-9!z7&!#?-$!s3$!#?-666O3O3S6A!#?-+!s9$!#?-9YQ6A!#?-06B!xM&!x\&BQ68!#?-Cnfm!#?-D!#3o02sQ!#3P$S6C!#3S;!#WXE!#??62G!#>d36D!s95E!#>w%6E!#3b$F!#W98!#>w2!sq$!sW$G!#>w5!tJ$2O3Q66O5S6H!#>w%!u[&!#VV4!#=~/6I!#6O6S6J!#=~/6FO2S6K!#=~2yO2Q6K!#=~26F!#=~@!tp$O4O2S6L!#=~-!s^$6L!#=~4Z!yI+!#3B/!#=~=6G!#=~D!$O`$X!#;m%!#=~3f!#=~:~!#=~+X!s@'hQ2v!#=$%O4S6M!#VSB!#?G$S6N!#=~=nO2S6OQ51!sz%P!#=~3wQ6O!#;o$!#?W+w!#?W+S6Q!s,%R!#>%0!#VP3[!#>%36J!#>%4!wK,O5S6S!#:\$!#>%B!v$/6PQ3`Q!tc%!t^$!z9-[!#=bE!tA1!#U{C6O1S6T!#=b&T!|M%UO2S6V!#=bF[!#=bQo!#4z%W!#=b+X!#=b6V!#78$X!#78,T!#n<5!~O$S6Y!s]'TO2S6Z!#=b+Y!#=bD\!#=bIW!#=b;j!#=b4W!#=b2c!#=b6W!#=b2W!#=b+W!sE$!#=b7c!#=b3c!#=b3[!#=b&YO2S6[!#=b-[!#=b2H!#=b'\Q3uQ3jQ3MQ6[fG!#=b5jO2S6]!#=b4\Q3uO2Q6]!#=b6j!#=b;uO1S6^O2S6_O1Q6[Q46Q6YQ6_!#=b&Y!s5&!#=b%Y!#=b+_Q6Y!#=b6^!yP%_!yP-^!#=b4Z!#=b:V!#=b-V!#=b:U!#=b$`!#=b,U!#=b<ZQ6`!#=b1!xl%!#=b'aQ6W!#=bCofn!#=b=6R!#34;!$-DHw!#=C2!#;M%n!#=&$b!#==4c!s95d!#=P&d!#3P$e!#=P557!#=K/c!#=K&f!#=K5!tE$2O3Q6UO5S6g!#=K&Rp!$,\<!uH-2F!ti,hO1S6i!t{+2S6j!#6W6S6k!#=j0eO2S6l!#=j16IO2Q6l!#=j3e!#=jAg!#=j'm!#=j/eO1Q6m!#=j4[!yQ+!#3J/!#=j>f!#=jC!$E@%X!#;Y%!#=j3b!#=j96N!#=j'6!t2+hQ2f!#<l%O4S6n!#=jB!#?3$S6o!#=j=oO2S6pQ5W!sz%q!#=j6p!#=j%!#?C'w!#?C+S6!$E|$6s!#=j/6I!#=j2\!#=j4k!#=j4!wK,O5S6t!#:d$!#=jC!v$-6qQ3`Q!tc%!}\%!z9,\!#=jE!tA1!#=j?!$8#$!s/$!|d%uO2S6v!#=bF\!#=bQ!%'T%6w!#=b+x!#=b6v!#78$x!$>d,t!#=b43E!}K%y!#8m&tO2S6z!#=b+y!#=bD]!#=bIw!#=b;i!#=b4w!#=b2d!#=b6w!#=b2w!#=b+w!sE$!#=b7d!#=b3d!#=b3\!#=b&yO2S6{!#=b-\!#=b2I!#=b'|Q3MQ3iQ3MQ6{fH!#=b5iO2S6}!#=b4|Q3MO2Q6}!#=b6i!#=b;MO1S6~O2S70O1Q6{Q46Q6yQ70!#=b&y!s5&!#=b%y!#=b'70Q6y!#=b6~!yP$70!#=b,~!#=b4z!#=b:v!#=b-v!#=b:uO3O3S71!#=b,u!#=b<[Q71!#=b072!xM&!sV%!s5$!#=bCpfo!#=b>s!#3+;!$+YH!#=b918O1O1S73O!#=O274!s955!#=b%7!#`p$76!#T482SO!#T4/!sq$!sW$7!#=g5!tJ$2O3Q6uO5S78!#=g&s!#T49!#=H/79!#656S7:!#=H/76O2S7;!#=H2jO2Q7;!#=H276!#=H@!tp$O4O2S7<!#=H-!s^$7<!#=H4\!y7+!#30/!#=H=77!#=HC!$CR%X!#;7%!#=H3q!#=H:o!#=H+O!s@'hQ2b!#<J%O4S7=!#=HB!#>i$S7>!#=H=pO2S7?Q5!$E'$7@!#=H57?!#=H$!#>y+w!#>y+S7!#T;$7B!#=H0j!#=H2]!#=H37:!#=H4!wK,O5S7C!#:J$!#=HB!v$/7@Q3`Q!tc%!t^$!z9-]!#=HD!tA2!#T4C8O1S7D!#=P%7D!|M%EO2S7F!#=P'!%Bn$!%E4&!#<a&7G!#<a57F!#67$G!#67+7D!#<a2rO2S7H!sX'DO2S7I!#<\'7H!#<\%1:Q26!tE32S7J!tE$EQ1PQ!s2&:!sL+Q7!#PI$:!%G3/~!sI0!sx,!%CB&1PO2Q2!%Gg,1O6Q7HQ2:Q1P!s3%I!#889!uf&!#88$!s3$6!%'+$!#88/7E!#88$KQ2@!#88%!s9$6!tj&7K!tm-:!#7f@qfp!#7f=7B!yJ<!#7f9w!#7i3!#L=612Q5oO1S7L!#7H$!$wO47N!s95O!#7n&O!yn%PQ!%@y'!#7C2NO!%@W-!sA0!%@r&7EO4S7Q!#|e/!|H2!$2%$!%wt,7R!|Y/!#|I76h!u'-2S7S!|}7!#850PO2S7T!#85179O2Q7T!#853P!#85AQ!#85'U!#85/PO1Q7U!su$!$7u?!s+5!$;]%X!#5I%!#7Z23B!#7Z97>!#7Z+p!s@'hQ2q!#6\%!$<:D!#8x$S7V!#7W=qO2S7WQ6N!tQ%!#yS37!$lm%!#9,+w!#9,-!#5l&!wm,^!#5l5!|`-f0O5g02>TQ1Lf]!%\/&!#F:/J!#F:&7XfEfIg02@:Q4I!#4J%YQ1sQ1rQ4IO2S7ZQ1pQ1r!sB$!s?%g02@b!sU,[O2!&&2%7\!s/']!s[&!si%^g02A?S7_g02A[!s`%f!#58$000i282Ha!u>$8S7`Q7^Q7_!tC'!t'+pB1!sF$af1Q27g02B?g02Be!t4'O2Q7ZeO1S7bQ7\Q1EQ1EQ3rg02CFS7cO1Q1IQ7cO1g02D2Q1Eg02DPS7dQ1Ef2O2f!s?$nQ1E!%/t$2ELS7e!s5$g02Ejg02FNS7f!s8'G9S7gg02GXS7hQ7hg02H8S7ig02HXS7jQ!sQ&Q7gQ!sG$Q!sB$I<S7k!tL%IgS7l!tw$3O2S7mg02JJS7ng02K!#H{$!sD%!$ye%2S7og02KTS7p!sg%L7S7qQ1EQ2BQ5IO1S7rO2Q!sD$Q!s?,nO1S7sO2!s9,7LO1S7tO2!%/F%4g02LZS7uO7Q1lQ7hO1Q!u79Q!u2$Q7mQ7n!t7'o!t#&1RO2S7vO3O4Q7uO7O8g02M:!sm,iO2S7wg02M\f0f2!~|$1Q4G!~c&1g02NNf0f2O2Q4G!$y[$O!#~a$rf1O3O4S7xi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!yt$<i2=4__x!|B%=!y:&1pf0Q1qf1Q1MQ7r!s+$sQ!v=$!%dt%p!sB$f2!uY$!zN0<!s+$=f0Q1P!|w$f>O3i2>7__arith!tS$>i2?7__sat33!s7$?i2@!s7&2!s7$@!s=%O8!%ft%!}k'!#OW%g02OYQ7X!#7W$!wu$Q>!#?H&P!#O~,!%3+:z!#:H4yO1S7zO2S7{O3S7|!su,7IO3g02Qi!v>'~!x-%1Ef!&1s$4!s9-!zG%RN!s9%f1f0O3O1i2A1y!sR$A!sX'PQ1P!#QE%1PO2Q7{Q7Ig02Rl!t5'!s%/M!t<0!s19M!sS&!s{$g02SR!t^+T5Q1M!t[$2O4O2i2B1m!s]$Bi2C1n!s1$!%oK$S!tb'SO2Q7zQ7Dg02TYQ3}!t\,43Q43!tT:3}!sg&43f0O1!#GV'7yQ7!$[Y$E!#E;$<OBO<Q7YQ7]Q7`Q7aQ!#4V'3rQ!#4N-Q!#4A$1O2Q!#4-%!}CCg02U>!}E'!s+%mQ7vO3!}P&!#Fd$!}M&Q7wQ7x!|M%!|A%!|8%!|0%Q!x_'f0!w$$Mf0!{\$!sj&!{[%!{U$O1!{C%!zy%!{,04Q7|!#F2%7{!sx$!{<$`!|0%0!%wQ%2f1Q1Pf0O6!sF&_!{\&PO4!#I8+!%+x+}!#Hm,g02UeS7}Q19f0g02VJS7~Q19g02VoO2S80!{&$WT!%C<-8!#IA'!#Gw&!#[k$!%FT+82!uv':Q!t'$Q26Q!t#$!#B$,!#S\$2S83O3Q!sz+!%e#%!%CG2!so'f0Q!sV11!#I,%8!#I#+81!sE$!#Hs&82!#Hs$!%Bn/1MQ82Q1rO2Q2:Q82!s;$!#O#$!tH+2>O3S84Q4<!t\-!%dx-!uT+84Q80O3S85Q8!#HWDuft!#HW<S86!#A_<!s+$6NQ3B!#C'$7?!#C'45X!#C'9!#BK+!$D9%87!#C<'!#B?$rO2S88!sO'hQ52Q7>!#CFHq!sy&9!#CF=tO2S8:Q7!$YS$7R!sk05wQ8:!#CF$7!$@&,4WQ6o!#CF&S8;!#CI2a!#Kk;!#rn-!$z$1S8<!#J~%8<O2O3S8=g02Y6!#Jb%1r!#Jb+5o!#J}/2!%:72!{+&3!%k@$8>!#K&%!tw&81!tw5O7S8?!#J4/8=O2S8@!#J42SO2Q8@!#J428=!#J4@!tQ$O4O2S8A!#J4-!s^$8A!#J4V6oQ4W!z/&!$/v560!z/:89!yv2sO2S8!$w~,5X!x{&!yvD!{W&S8C!yv>uO2S8D!s[,!#L9%S8E!z/;D!z/%!{Z,w!{Z/O4S8Fp,1Ff0!x5+b!#JQ5!~T$!#JK%YbQ1LQ86Q8?g02[DS8GQ!w3%1H!s/~!s/?=!s%$>!xy$!%^{F!v]'7!xb%S8H!v~&xO2S8I!xw%!s8$p+01@O2S8J!%_K:{O2S8K!#4?C!sR$vO2S8L!tB&M!yQ1p+01BO2S8N!s\'!%i`&zO2S8!#OW'XQ8!y@'P!#4gH!sk$wO2S8Q!uP%!yv<p+01DO2S8R!t<-:!t<&S!yy;RQ!%gg+p+01AO2S8!u~+!%gK&yO2S8U!s~-8!s~&!|,&!#Qr%!#3V,p!#Va,1\Q1!%YN+!#[X,!%w-3>f=f<!%'r+!$kR&!uQ$!&MK+f6f5!$S>,!%wFr4f3f2f1!%wF%!uJ-0!|k-3!&0C10O3S8W!&+p1!s;$X!s;$YQ1Lf0O2S8Y!&5;+0!#A@+S8Z!s>$?f0p,1Lp+01!&5?&o!s9&!&&C%S8[Q1@!s:'!#=8$Q1A!sX%1O!&LH1i2D2m'!~h$DO2i2E2t6!s4$EO2i2F2t5!s4$FO2i2G2t!#C9$GO2i2H2t!#@Q$HO2i2I2a7!s4$IO2i2J2a!sl%JO2i2K2a!sl%KO2i2L2a!sl%LO2i2M2a!sl%MO2i2N2a!#4D$NO2i2O2a!#No$OO2i2P2t!sB%PO2i2Q2t!sB%QO2i2R2t!#HX$RfrQ!#4a~!#4a?!#4X[?!|<&\Q!}|'!|e%~O2S8]!#4K48O!#4AB8D!sy&^!#47'!}l,hQ8UQ8!#:X?8M!#3O@CO2S8_Q!#4T$!#3>6_!#:9%J!s@'wQ8IQ8H!~n;o!~nWp+01A!~q=C!~q~!~q[!~b%!~S%!~I%!~75!&AA%!}~=D!}~5!}x'!}r'!}l'!}f'!}`'!}Z'!}T'!}N'!}H'!}B'!}<'!}6'!}0'!}&%fq!|t~!|t9!|k[6p!{p&`Q!#=4%!|k&}O2S8a!|k6U!#D>:S!|Z,!{=+h!{=/!|Z:^!|Z88N!}:&!|M7N!|M&!tf+wQ8QQ8\!|M;n!|M[@f~!|M;B!|M~!|M~1C!|MCC!|M~!|M@fp!|E~!|E0!|<\O!|<&b!#99&!|<&|O2S8c!|<6I!|<;P!|<,!sV+h!{+/!|<:S!|<9T!|t&!|<7T!|<&a!s@'wQ8LQ8`!|<;m!#ESW~f}f|!|99A!|9~!|9~1B!|9CB!|9~!|98fl!|1~!|$`0!|$&d!#ML&Q8K!{v6Q!{v;!%;,+!zf,h!zf/!{v:P!{v9J!|V&!{v7J!{v&c!s@'wQ8DQ8b!{v;l!{vX}f|f{!{v9@fw!{v~!{v}A!{vCA!{v~!{v0ft!{ny!{e[5X!{e&e!#WI&Q8O!{e6L!{e;H!{e,!zU+h!zU/!{e:!$&088]!|E&!{e7]!{e&K!s@'wQ8:Q8d!{e;k!{eX|f{fz!{e5f~fvf~!{b~!{b{@!{bC@!{b~!{b$fk!{Zp!{Q\!&Eq%8f!#]^&Q8U!{Q6D!{Q;\!{Q,!zA+h!zA/!{Q:H!{Q9a!|1&!{Q7a!{Q&!$2Q,8BQ8e!{Q;j!{QX{fzfy!{Q6}fuf}ft!{Q~!{Quf~!{N?f~!{K{fj!{Cg!{:[!#og%S8g!#j6&Q8I!{:6:!{:;`!{:,!$K\,!z&-!{::\!{:9c!{r&!{:7c!{:&!#gv'wQ88Q8f!{:;i!{:Xzfyfx!{:6|ftf|fsfr!{:~!{:t}!{:@}!{:sfi!{2^!{%R8C!#dN&Q8Q!zp6!$Br:8b!zp,U!zp-!y`,!zp:`!zp9K!{P&!zp7K!zp&I!zp,7WQ8g!zp;h!zpXyfxfw!zp6{fsf{frfqfp!zp~!zpr|!zp@|!zpkfh!zhU!z_S9!#bB&Q8L!z_68!z_;d!z_,!yO+h!yO/!z_:b!z_9O!{?&!z_7!%/t%8Q!z_-?Q8C!z_;g!z_Xxfwfv!z_6zfrfz!z]$ofn!z_~!z_p{!z_@{!z_cfg!zWL!zNS7!#`T&Q8D!zN57W!zN;e!zN,Q!zN-!y>,!zN:d!zN9U!{-&!zN7U!zN&L!zN,6pQ89!zN;f!zNXwfvfu!zN6yfqfy!zL&mfl!zN~!zNnz!zN@z!zN[fe!zFC!z=SE!#^i&Q8:!z=6?!z=;f!z=,!y,+h!y,/!z=:e!z=9I!zu&!z=7I!z=&D!z=-OQ87!z=;e!z=Xvfuft!z=6xfpfx!z;'fk!z=~i!z=my!z=@y!z=Sfd!z5:!z+R7V!#]0&Q8!%]&56p!z+;g!z+,D!z+-!xt,!z+:f!z+9Q!zd&!z+7Q!z+&:!z+-0Q!$=+$!z+7d!z+Xuftfs!z+6wfofw!z&'fj!z+~hfg!z+kx!z+@x!z+Kfc!y|1!ysS>!#[R&Q88!ys6!$0T:8C!ys,:!ys-!xc,!ys:g!ys9L!zS&!ys7L!ys&!%|',!$E,,!ys5c!ysXtfsfr!ys6vfnfv!yq'fi!ys~gfffe!ysiw!ys@w!ysCfb!yk$!yb4!$GR$!ti/b!w2Xsfrfq!w26ufmfu!w0'fh!w2~!'9d%!w2gv!w2@v!w2;fag02[^S8h!v~&8?!v`Nrfqfp!v`6tflft!v^'fg!v`~!'=D%!v`5!$Re/i!v;%!$Cl,aO3S8j!s;$!$Cl+!s;$k!s;$YQ1LfaO2S8l!s6$U!s6$!$Cl-m!wE&a!wE$uO3S8n!s9$o!s9%!$Cl+oQ1@!s:'!wY,uO1O4S8pO2S8qO2S8rO2S8sO2S8tO2S8uO!$k7$<Q8iO2Q8hQ8jQ8ufE!s1$kQ8tfA!s1$lQ8sf@!s1$mQ8rf1!s1$nQ8qf]!s1$oQ8pf?fY!#4X&!s$G!$\>RQ8?O;eO4OBi2S3sfEpB212Si2T3STK!s3$T!s+$7i2U2FR!s2$UOB!sM%!s-ci2V3RSP!s3$Vi2W4LOs!$mu$Wi2X3DIN!s3$X!'Nz=efd!'NzCcQ1!'Db6!'DZ$!'DX&d!'R^-!{Wu!'W^%!{W&!'Nz,Q!#39-ei2Y2MI!~B$Yi2Z2WM!s2$Z!$k&$n200100001012!s/$0!$Hd$7i2[2MU!s2$[!sRC!s+$T!sLH!sx%0!sR7!%Ds$!sR%!sF'11!tl;\2_H!s2$\!sr+!sR<]4DOUT!s4$]!sTE^2DR!s2$^!sRC!s+$Di2_3y3!$LI$_i2`3y3!sF%`i2a3y29!s3$ai2b3y28!s3$bi2c3y1!s3%ci2d3y1!st%di2e3y1!$NI$ei2f3y1!$NH$fi2g3y1!$NG$gi2h3y1!$NF$hi2i3y1!tP%ii2j3y1!tP%ji2k2y!tO%ki2l2y!tA%li2m2y!t@%mi2n2y!t?%ni2o2y!t>%oi2p2y!s{%pi2q3w1!#8y$qi2r2dF!s2$ro").
Qed.
Lemma defl_lf : forall (flush : Z) (Q : machine_state -> Prop) (X : deflate_state),
  DKE L rest0 lo r F fc me Q (wz 0) (set_last_flush X (-1)) -> DKL L flush rest0 lo r F fc me Q X.
Proof.
  intros flush Q X HK. unfold DKL, DK. intros until m'. intros (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA.
  unfold deflR, Z_DEFL_LF. unfold defl_frame in FR. unfold defl_W in MU.
  name_mem mA. pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zstep. zstep. zs. name_mem mB.
  tr_groups MUf WMf.
  unfold DKE, Z_DEFL_EPI in HK. eapply HK.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
  - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End DKIT.
Lemma rw_cells_read_lo2 : forall m A cs k v a,
  rw_cells usegs m A cs -> cell_at cs k = Some (C8 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes usegs m a 2 = Some (le2 v).
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C8 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read usegs m A _ k 2 Hb).
  2:{ rewrite !length_app, length_le8, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite firstn_app, length_le8. change (2 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
Ltac rd_lo2 H kn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C8 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_lo2 m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
      end
  end.
Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn -[Z.add Z.sub Z.modulo Z.pow Z.mul].
  Z.div_mod_to_equations. lia.
Qed.
Definition Z_GOT_ERRMSG : Z := 0x2c418.
Definition Z_ERRMSG : Z := 0x2c300.
Lemma errmsg_cells : forall m, relro_clean m ->
  rw_cells usegs m Z_GOT_ERRMSG [C8 (wz Z_ERRMSG)]
  /\ rw_cells usegs m Z_ERRMSG (map (fun p => C8 (wz p)) Z_ERRMSG_PTRS).
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold Z_GOT_ERRMSG, Z_ERRMSG, Z_ERRMSG_PTRS. cbn [map].
  split.
  - pose (cs := [C8 (wz 0x2c300)]).
    apply (InitMem.rw_cells_recast usegs m 0x2c418 [CB 8 (cells_bytes cs)] cs).
    + apply (InitMem.rw_cells_image0 usegs m 0x2c418 (cells_bytes cs)).
      * intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
      * vm_compute. reflexivity.
      * lia.
      * change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
    + cbn. repeat split; exact I.
    + vm_compute. reflexivity.
    + reflexivity.
  - pose (cs := [C8 (wz 66651); C8 (wz 67163); C8 (wz 66447); C8 (wz 66797); C8 (wz 66568); C8 (wz 66304); C8 (wz 66880); C8 (wz 66867); C8 (wz 67058); C8 (wz 66447)]).
    apply (InitMem.rw_cells_recast usegs m 0x2c300 [CB 80 (cells_bytes cs)] cs).
    + apply (InitMem.rw_cells_image0 usegs m 0x2c300 (cells_bytes cs)).
      * intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 80 in Ha. lia.
      * vm_compute. reflexivity.
      * lia.
      * change (Z.of_nat (length (cells_bytes cs))) with 80. lia.
    + cbn. repeat split; exact I.
    + vm_compute. reflexivity.
    + reflexivity.
Qed.
Definition Z_CFG_TABLE : Z := 0x2c260.
Definition Z_CFG6_FUNC : Z := 0x2c2c8.
