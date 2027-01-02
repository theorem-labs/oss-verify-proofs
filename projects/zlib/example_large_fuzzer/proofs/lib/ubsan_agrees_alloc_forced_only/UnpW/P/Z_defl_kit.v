(* [comment removed for export] *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_defl_kit () := KReplay.lz_vm "#$FiI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:!v:q4UnpW1P:Z_defl_kit4DINV!tW25Logic3and!tP|6Z_drep4DREP!t1~rep4doutC!yz~ate7ds_strmI!wu|slow_kit3Box00!wv3Peano2le00C!yi<lengthI!{A=Z00!vE~tate:cs_out_rev!t8s3Lib4Step8rw_cells!ylx3Lib5Image5psegsC56Stdlib6ZArith6BinInt1Z3addC!#3p?;bv_unsignedC!yN~!yN%4r_sp!#5-=Z03!#3r~!#3r$:!s/$frame!xnw5Frame3stk!t+}5munch!vI~!vI&6!s/$W!u?~wmono!t-w3Mem7mem_in!~EyExec3evt!wL~!wL&=!s/$post_gen!uCw6MState2MS!{x~mkR!#4:@7Z_to_bv!#46~!#46'gp!t5~!t5,t!t5~!t5-s7!t5~!t5-8!t5~!t5-9!t5~!t5&5r_s10!t6~!t6/1!#:t~!#:t%Z_DEFL_EPIK!#IGB2!~Ds6Common8PropExec7seg_romC;!um~!um$4DKIT8!s4$din!#I:~ep3!t0}!uH-5dc_lo!#CY;2le!#Cu<sub!toz<!to&ifaceB!z&%ATE_IN_STACKC!#Nz68eq_ind_r!z-~!z-$6v_addi!#9U@9bv_!#Fg$!#RuF1K!#TPC1!#FH?2!t\AD!#;3%_obligation_1!#R`72eq!#N&3!~2,4prod!#V'-!sF81!sf=list00C4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!tS<3nat!#W4-!sE71!#4eC1!vpA:bv_extract!#Y1?1!ubK6BvBase@le!uU%_to_wor!#M>~!#M>+ra!~E<9add_assoc!}+86!}+%!#CPwCells6c!x\%!t/|4cell!y#4!{t,1!#JOz3le8!t&{8load_u64!#Vs{@!#Vs&!}I%atK!~SA2I!x0~ell00!#D\~!#D\+6!t5~!t5-5!t5~!t5-4!t5~!t5-3!t5~!t5-2!t5~!t5-1!t5~!t5-0!|`B1!#6s|7cell_atI!#<3?0!tO}5csize!#9h;sym!#68z2w!#;R<6of_nat!#6R{=wa_of_!#W@&!ut78eq_trans!tS|D!#ex&!tV'_!#fVC6!sK'!#@y85Riscv7Prelude4sext!#Hr~Exec9b_add!t8w3Lib8StepFast<sf_load_goal!t8~st;sf_evt_stepK!w-@5Instr5instr06!sRHmsize04!#3v<bool01K!xNItree02!sSO1!#J/Y:fetch_wordI!u2A0!uRB2!tPZ8is_ecallI!wZM0!|6BDecodeC:d!s-$_any!yp~st?sf_install!{2$K!v$Y>machine_result01!v0A3Sem4core00K!sOJ1!#3fH9bvmap_setI!#PuY!u@'!$%t%!~6~!~6%pair_eq1!t7~st8sf_congT!uE~!uE02!#WW?1!#K_|!#:U&lit_self!#=e;7add_0_rC!z?D5alu64!#6JGaluop!uUu!#;#28alu_addi!#8[M!#P|w!#p~$;stk_releaseI4!w6&9micromega:ZM!s1';!wK%!tL$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKin!#:;=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!slF!#`=<!v`%1!wG<8B!um&!sH6!zT-CZ!sT$Checker_sound!sXA=!sX0C!z+<4f!#^]~s:!#Yz$!#MD$!tR4;ZifyClasses;rew_iff_rev!sQB5mkrel!#KF8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!zrI1!#L9En!#L^Enot!#9-D2w!#;-w!$%x%6ret_pc!#8PM!#aExExec8evt_done!#dv9x0!#n-:x!#Hk3!$B&,1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* 1.4 (zl14-cmp): deflate's frame is 64 bytes (ra, s0..s6); s7 / s8 are never saved or written, flush lives in
   s6 (1.3.1: s4), and the temporaries are s2..s5. *)
Definition Z_DEFL_EPI : Z := 0x17c7c.

Definition defl_frame (r : sregs) : list cell :=
  [C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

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
  /\ rw_cells psegs m (bv_unsigned (r_sp r) + -64) (defl_frame r)
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -64)
  /\ munch (defl_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition deflR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_S L)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x21 x22 (wz flush) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.

Definition DKE (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w y13 y14 y15 y16 y17 y18 y19 y20 y21 y22
                         (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom psegs)).

Definition DK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom psegs)).

Definition DKB (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) (wz (ds_pending X)) (wz (ds_status X)) y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz 0x17078) fc None m' (seg_rom psegs)).

Definition DKH (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) (wz (ds_pending X)) y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz 0x1709c) fc None m' (seg_rom psegs)).

Definition DKL (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz 0x17c70) fc None m' (seg_rom psegs)).

Definition defl_post_gen (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (w : word) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom psegs)
    /\ munch (defl_W L rest0 lo r) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned (r_sp r))
    /\ DREP m' L dF /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

Ltac join_x19 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode (TNode ?A ?x3 (TNode (TNode TEmpty (Some _) TEmpty) ?x11 ?B)) ?x1 ?C) None ?D) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut psegs (fun ms' => ms' = MS (TNode (TNode (TNode A x3 (TNode (TNode TEmpty (Some v) TEmpty) x11 B)) x1 C) None D) F (wz pcj) fc None m rom))
  end.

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
    (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
  DINV L rest0 lo r me dF m' ->
  evt psegs (defl_post_gen r F fc L dF w12 inp rest0 lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_DEFL_EPI) fc None m' (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_defl_kit ()) [] "#+8dp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g001_S10g002BS11g002`S12Q!s%1g003ES13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%gg003jS1;Q10Q11Q15!tI%<O1pB1000S1=g004Lp,1Lp,5rest0p,2lop,1rp,2mefHf0O7g0063S1>g006NS1?f1p,1LfIO3Q!s;$81S1@!s;%!sm'g009TS1AfIO1O4!sM%;;S1Bg00<cS1Cg00==S1Dg00=]S1Eg00>;S1FQ!sZ&1O2Q1DQ1<!sx'O2S1GO2O1!ss%?eS1Hg00AGS1If1g00BlS1Jg00CIS1KQ19g00D3S1Lp,1rO1O2S1Mg00EZS1NQ!w1%OO2S1Pg00F8S1Q!sN&!t{&GeS1RQ1If1!v0$Q1P!s@'ICS1Sg00Jc!vV8O4S1T!v[%1!v?'LLS1UQ1I!s=+g00MlS1V!t/$O2!s$/g00OLS1WQ1Ig00PiS1X!wU%1Fp,2f!tC$fJfIp,3inp!tM22meO:g00RYS1Yg00T7S1ZfHg00UUS1[Q19Q1PO2S1\g00V;S1]!ul%g00WbS1^!s4%fGfFfEfDfCfBfAfIf@f?f>f=f<f;f:f9f8f7g00YIS1_!sf+[0S1`!s4+\WS1a!s4+^>S1b!s4+_fS1c!t8&6f5f4f3OOp,1FQ!tp$g00aNO2S1d!uf$g00c;S1eQ1:O1S1ff2g00c]S1gQ1IO1O7O3f0Q1?f3!v8$K!w:$Q1@f4!we/Q1AfL!xL&Q1BQ1C!yt$EQ!z0%L!z0'!yx'Q1HQ1If4Q1PQ!y10Q!y+%4!y+0Q1SQ!xc'4!tO&!x^,!s8$!xY$4!xY1!tw&5!tw3M!tw=M!tw:5!tw;5!tw<5!tw45!tw+5!tu1WQ1IQ!zF7NfM!zF=Q1YQ1ZfLQ1\Q!z#'Q!yz+KfJfIfH!z&&M!z++!z&-Q!yu'Q!yp'Q!yk'Q!yf'Q!ya+!zW&!ya'!yT%Q1ff6Q!yB2@f7!w93O!w9=P!w9:8!w9;8!w9<8!w948!w9+8!y04!tX4Q!tX:9!tX;9!tX<9!tX49!tX+9!xiHRfQ!xiDP!xi9OfNfMfL!xq&Q!xs+!xq-!xiQ!yF&!xi5:!xi3!vr4S!vr:<!vr;<!vr<<!vr4<!vr+<!xJ2!t2$=!t2;=!t2<=!t24=!t2+=!w|FVfU!w|DT!w|9SfRfQfP!x+&U!x-+!x+-!w|Q!xY&!w|5>!w|3!vL$?!vL;@!vL<@!vL4@!vL+@!wV0!so$A!so<A!so4A!so+A!w;DZfY!w;DX!w;9WfVfUfT!wC&Y!wE+!wC-!w;Q!wp&!w;5B!w;3!v1$C!v1<D!v14D!v1+D!vx-!sX,E!sX4E!sX+E!vaB^f]!vaD\!va9[fZfYfX!vi&]!vk+!vi-!vaQ!w>&!va5F!va3!ur,G!ur4H!ur+H!vJ+!sD,I!sD+I!v6@bfa!v6D`!v69_f^f]f\!v>&a!v@+!v>-!v6Q!vk&!v65J!v63!u^,K!u^+LO2g00eEfMf5!s1$g5S1hfM!#=@$3inpO3g00hW!s7,!#Kz8p,3CTXO7g00j?S1i!sD$g00j[S1jQ1Mg00k8O!#H8$loS1k!#M@$mMS1lQ1\g00o4S1mQ11!#Nv'o\S1nQ!#Ny$O1S1oO1S1pg010AS1qQ!s1%dS1r!#OV,nQ!sY-!s]%sO1S1tg011BS1uQ1pQ1tO2O3S1vO2S1wO2!tY$125S1xg012OS1yQ1;!#Fy%zQ1:O2S1{g012oS1|Q!s9$Q1;g013OS1}Q1<O1S1~Q1zg013oS20Q1IfPf0g0154S21Q!s%7g015SS22!tz,!u$&23O4g0162S24!ti%6TS25Q19g017=S26!s1&[S27f0O1O4S28O2S29Q1fi201xi212bsn10112000021012100Q1\O4Q!u:+!t-'8[S2:!yf%O2S2;!sM$S2<O3i221bpB0122S2=Q!w}$!#JO$Q1JQ1PQ1w!|V$2=g01:BS2>Q1MQ1OQ1tO3Q1xQ1E!sO$MQ1N!#Ri$2S2?!sb'tO2S2@O3g01:eS2AQ1EQ2?!sZ$xQ1{!tw,1;Q!v~$Q!vy%Q!tQ%f0O2S2BQ23O4Q!us$!uh;!uA%31z!uA$3!u>$;Q1~O1S2C!u}$~g01;AS2Dg01<bS2EQ!v0+1S2FO1O2Q2C!tf;f0!tN@S2G!tQ&41o!tQ$4!vi&!t3'!ss$!t&1!wc$!uY%H!sl&I!sl$!wU%g01>CS2JQ1{Q2<O2!se&2<!sJ$eQ!yG$Q!yB$Q27g01>]S2K!uL-O1!y}$@9S2L!s=/6!w'&P!xV&2?O2S2MQ!zU&AZS2N!sF&Pg01CDS2Og01CdS2PQ2Eg01EES2Q!v[,RQ2OQ!sB'FlS2S!sB,T!sB/HSS2U!sB,V!sB/J:S2W!sB,X!sB/KaS2Y!sB,Z!sB/MHS2[!sB,\!sB/NoS2]!sB,^!sB'Fg01PVS2_Q2PO1O3!s$1S2`Q!~1:!s%~!s%B!#5H,!s$%S2a!s95b!s95c!s95d!s95e!s95fQ2FQ23Q2Mf@Q2JQ1;!vL$Q24!vb%O2S2g!zU&!sA%g01Q6S2hQ2`Q2fO2Q2g!zg$Jg01RXS2iQ23O2S2jQ1xQ!s4$g01S7S2kQ!}7$3eg01TWS2l!#4d$U3S2m!#3Q$g01VNS2nQ2fO1S2oO2S2pO1Q2Mg01VnS2qQ2?Q2pg01XUS2r!#3o%!s:$!u3$E!{M$Q2l!s1$p!s@$l!#4k,JQ1OQ2o!#5B$pQ!#5='2oO3O4O4O6!s-$<O6Q2@f0O6i251HpB2125!#6-,K!s/$\O2S2s!#69%g01Y3S2t!#6K'6g01ZaS2u!sR%g01[FS2vQ1p!s7$v!zB%wg01\1S2xQ1\!sA$vO3O6!#3J1g01][S2yQ1IfOQ2wQ23Q1~Q28pB0121S2zO5!#3a%{!#3=%!#3L%{Q2<Q1{eO3g01_ES2|!#AB:hfg!#AB>Zff!#A?8efdfcfbfaf`f_fg!#AM/!#AK%!#A?P!#Ax%!#]k-Q!#>Z+n!s%12!s>=!#gQ$2}O1S2~!{X-30!{k3O1O2S31!#BP'P!#BP&Q1qQ11Q17O1S32!tT$!tE2!tK+2!tZ4!sA5s!tT/!~H534!s955Q1uQ32Q35O2O3S36g01`nS37g01aZS38g01bFS39!ty&!ue$3:!ty$3O1!sd$!s4$!t'$!si$;Q1q!s;&!vE,3<!sQ-3!sQ%Q1vO5S3=!sP$4O1S3>Q1Yg01bfS3?Q1:Q!s+@g01cS!#B[$3@!#;L%QO2Q3@O4!s5&\O2S3A!s8/cO2S3B!sm'!s]&!yV+!sd&S3C!sW'!zO+O2S3D!tS1!tC'X!s]+E!s8&_O2S3F!t44c!t42GO4O4Q2;!uX7!t''Z!sT+H!s8&aO2S3I!t'4a!t'2J!uj+eO2S3K!t,9V!sV+L!s8&^O2S3M!sN3S!sN+NO4S3O!u0$1f!wh=!s_'[!s_+P!s8&bO2S3Q!u64`!u62R!wI,^!wI,S!t49W!s]+T!s8&gO2S3U!sN3T!sN+V!wB%!t/%!y>$W!u=?Y!s_+X!s8&`O2S3Y!u=4b!u=2Z!wM+dO2S3[!t,9U!sV+\!s8&]O2S3]!sN3R!sN+^O4!s$%!#4t7!#3F3!#4C$S3_O1S3`O1S3aO1S3!#>#+2S3c!#4O4O7S3d!#=L%10Q32O1S3eO1S3fQ24Q3eQ36O2S3!#=W%3fg01d@S3hQ1IQ3!u|$gO!sh$g01eBS3ig01ebS3jO2S3k!sZ$ig01fBS3lQ36O1Q3jO!tA,yg01gBS3mQ1EO2S3nO1S3o!tI$nQ1|Q!s?$Q3=Q3>O4O2S3p!tW&og01gnS3q!s{&pO3dg01h_S3rQ1I!uV'fP!#;4%2z!#H1-g01jLS3s!tO%kTS3tQ1=O2S3u!tD$tQ1=g01l=S3vg01lfS3wQ3:!wq$;f0!{|=!s+%^Q3]!#4C$3[Q3CO4Q!#3a+XQ3YQ!~x%S3xQ!{%,!s+%PQ3QQ!~:-fO2S3y!sD'TQ3FQ3VO4S3zO4S3{!}[D!#5t%S3|Q3BQ!}'$!|r,!#4}&hO2S3}Q3\O4S3~O4S40Q!|=3HQ3IQ!{T$3KQ3OO4S41O4S42O4O5!zb$!#@7$31!zk&3>O2S43O3!z4'O5fQO4O2pB0120Q3sg01mVS44Q3dO2g01n]S45!#Lc&y!#Jy$!x+'O5S46Q2;Q1\Q1\!#{]$20FS47Q!#|^$3sQ44Q1Y!u+1xQ2;Q3{O4S48!vH,40Q2HQ41!|m+!|%-Q!#X|,2i261t!t~$6!tG%g021lS49!tt&!ta2O5O;!#Ry&l!s=$mQ1pQ1q!s+$!}s+oO1S4:O1S4;O1S4<Q!#W4$4<O2O3S4=O2S4>O2Q!#Oq4!#R]2f0!#RRE!#PW0Q!#LX'2S4?!#C{$4@!#P[&S4A!#U254>O2O2Q4A!#Fn+4<!#U,56!s|%B!s]'<O2S4CO3Q!#U$$4B!#U$DRQ!#TvG!u$+3Q1kQ!#Ti&Q2DQ2^!#TQ02G!sS,!#Ss'!#E['!w$'2I!sL,2Q!#SS$4@!#SS'4@!sE$!#SS2Q2K!vm,1O1O4Q2L!s8/6!#WN0Q4BO2S4D!uW&N!sA&PQ2`Q2eQ2^Q23Q4DfA!#M^5^O2S4E!#M^/Q!#MY%eO2Q4E!tm$!#MI+Q2k!v&%3eQ2l!ul$!#M:%Q2nQ2eO1S4FO2S4GO1Q4DQ2qQ4BQ4GQ!#M'$4B!s5'J!s5%!#M''4GQ4B!#M'54F!y;%G!y;-F!#M'34Cf0O6!#L~22s!yz'!#Ln$!s3$6!#3X%1\Q!#Ld'4=O3O3S4HQ!#L_'!s9$!#L_2!#3F'4H!#3F&!{Q&!xW%!#LN&!s5$!#LN$Q!#LI<ifh!#LI=!#3Z%8Q1fQ42!#3X=Q1qQ!#I|>!#=e,1!#I|<4;O1O1S4J!#IY%4KO!#Il24L!s95M!#J#%4M!#3l$NQ37Q38Q!#Ip$!#IE%5O1S4O!#I@+!so$!sU$P!sL&!#I^-!tH$2O3Q4=O5S4QQ3>!#7#+!#6n-!s+0|Q4?!#:#+~O4Q3W!#72-!#No4!#@T/4R!#7Q6S4SQ2JQ!#@D'4NO2S4T!#@D&Q!#@?%cO2Q4TO3dQ!#@&&Q3lQ4N!#?}-!#?e4!uP$O4O2S4U!#?e&Q3q!s^%4U!su$!#?[/Q!z5+!#3q/3sQ!#?F,Q3vQ!#?<'4P!#?<DNQ3M!#?<%K!#?<2!#=4$!#?<$4V!#K93!#>;$JO4!#?V,EQ3Y!#>1$4W!s^%X!#?2B!#@c$S4YQ3[!#?22!#G]&iO2S4ZQ3LO4S4[!xL%!sn0!#@p$ZO4Q3yQ3zO4S4\O4!#?+2cQ!#>y1R!#>y/Q44Q4SO2Q!#>o1!w@,O5S4]Q4?!#=4+Q!#>j:!uo;4Y!zi/4[O4S4^Q2HQ!u#%!t}$!zM-R!#>x-!#>s-Q!#>n+!t`1!#>nI2!#TD$4_O1S4`O1S4aO1S4b!#>v&b!}Y%cO2S4d!#>vFR!#>vW[!#>v+e!#6K%f!#>v+g!#>v6d!#8a$g!#8a,b!#>v44:!s|%h!s]'bO2S4i!#>v+h!#>vDS!#>vIf!#>v;\!#>v4f!#>v2[!#>v6f!#>v2f!#>v+f!sE$!#>v7[!#>v3[!#>v3R!#>v&hO2S4j!#>v-R!#>v&dQ2\Q23Q4jfB!#>v5\O2S4k!#>v7dO2Q4k!#>v6\!#>v;dO1S4lO2S4mO1Q4jQ2qQ4hQ4m!#>v&h!s5'!#>v$h!#>v+mQ4h!#>v6l!y;%m!y;-l!#>v4i!#>v:d!#>v-d!#>v:c!#>v$n!#>v,c!#>v<QQ4n!#>v1o!x8&!xG&oQ4f!#>vCjfi!#>vD!#4',4^Q3WQ4!t>$p!#3g=!#?/B!#>u1!#?/:aO1S4q!#>a+r!#>t4s!s95t!#?/&!#|'$4u!#?/6n!#a#$4v!#ay-!st$!sZ$w!#?46r!#?4&cO5S4x!#?4/!v>&!#:x64e!#:x'!#:g$Q1fQ!v]+!#Y/5nQ3!up$y!uL+2S4z!#7m6S4{!#?<0uO2S4|!#?<14RO2Q4|!#?<3u!#?<Ax!#?<'}!#?</uO1Q4}!#?<4R!zS+!#47/!#?<>w!#?<DVQ3F!#?<%y!#?<2!#=A$!#?<%~!wB3!#>E%!wB$}!s@'XQ3I!#>;$50!#azE!#@`%S51!#DD/!sE%!#d?&jO2S52Q3T!tW$53!#?93!#@m$Z!xs,S5!sP$5!#?<14R!#?<2S!#?<4{!#?<4!w@,O5S56Q4e!#?<E!vC&!vU7!zq+}Q!vD%S57!vG,53Q2HQ5!#a3+!z[-S!#?JD!tn2!#?JC7O1S58!#?2%58!}W$59O2S5:!#?2FS!#?2W!#}<&2S5!$,;%5!$$_'S5!$,665:O2O2Q5=!#8u+58!#W&57!s|%>!s]'8O2S5?!#?2'5>!#?2DT!#?2H!u$+!#?24Z!#?23!sS+!#?2'Y!#?25!u{,!#?2%5!$'W+5<!sE$!#?27Y!#?23Y!#?23S!vm&5>O2S5@!#?2-S!#?2&cQ2ZQ23Q5@fC!#?25ZO2S5A!#?27cO2Q5A!#?26Z!#?2;cO1S5BO2S5CO1Q5@Q2qQ5>Q5C!#?2%5>!s5'J!s5%!#?2'5CQ5>!#?255B!y;%C!y;-B!#?235?!#?29!yz&!#?2$!s3$!#?2659O3O3S5D!#?2+!s9$!#?29RQ5D!#?205E!x8&!xG&EQ5<!#?2Ckfj!#?2C!#3L$55!#3>=!#W&E!#>j-!#>y78O1S5FO1S5GO1S5HO1S5I!#>g35J!s95K!#>z%5K!#3m$L!#>z62Q4vO1!#>w-!sq$!sW$M!#>w5!tJ$2O3Q59O5S5N!#>w/!#6W1!#rc:5;!#9~%O!#9A2!#W>=!#?$/5P!#7K6S5Q!#?$/5LO2S5R!#?$2zO2Q5R!#?$25L!#?$@!ua$O4O2S5S!#?$-!s^$5S!#?$4S!zI+!#4,/!#?$=5M!#?$D\Q3Y!#?$%UQ3CO4S5T!#?',!#=3$!#{Q751!#;Q'4Z!s@'HQ3QQ3TO4S5UO4S5VO4S5W!#?-B!#@R$S5X!#?-5!#z7&kO2S5YQ3E!#<a$Z!x|3!#@_%Z!#=0-!#?$2z!#?$2T!#?$35Q!#?$4!w@,O5S5[Q5;!#?$E!ul/5ZQ2H!v[1O!t|3S5!#W>+!zM-T!#>rE!t`1!#>rB4:O1S5]!#>r&]!}R%^O2S5_!#>rFT!#>rWW!#>r+`!#6G%a!#>r+b!#>r6_!#8]$b!#8],]!#V~5a!s|%c!s]']O2S5d!#>r+c!#>rDU!#>rIa!#>r;X!#>r4a!#>r2W!#>r6a!#>r2a!#>r+a!sE$!#>r7W!#>r3W!#>r3T!#>r&cO2S5e!#>r-T!#>r&bQ2XQ23Q5efD!#>r5XO2S5f!#>r7bO2Q5f!#>r6X!#>r;bO1S5gO2S5hO1Q5eQ2qQ5cQ5h!#>r&c!s5'!#>r$c!#>r+hQ5c!#>r6g!y;%h!y;-g!#>r4d!#>r:_!#>r-_!#>r:^!#>r$i!#>r,^!#>r<SQ5i!#>r1j!x8&!xG&jQ5a!#>rClfk!#>rD!#3k03WQ5!t>$k!#3O=!#V~E!#?'<!#nw$S5l!#>]4m!s95n!#>p&n!#3k$o!#Vl84vO1S5p!#>s/m!#>s&q!#>s6l!#>s&^O5S5r!#Vl5!v2&!#:j-!#9e&5`!#9e%s!#:{05V!#RP$!v\+!#V}5!#W$$`O1S5tO1S5u!ue+2S5v!#7\6S5w!#?'0oO2S5x!#?'15PO2Q5x!#?'3o!#?'Ar!#?''y!#?'/oO1Q5y!#?'4T!zZ+!#4>/!#?'>q!#?'DLQ3I!#?'%}!#?'%z!w?,!#=0%!#?'8X!#?''52!s@'P!w^$EO4S5{O4S5|!#W0D!#@R$S5}!#?$&S5~!#?',|!#?'%lO2S60Q3XO4O4S61!#?'25OQ3K!#=,$4ZQ5UO4S62O4S63!#?115P!#?12U!#?14w!#?14!wF,O5S64Q5`!#W3K!tp&!vw-5s!vw15|O4S65!vJ,61Q2HQ62!#??+!za,U!#??D!tn2!#W3C6O1S66!#??%66!}v$67O2S68!#??FU!#??W!$V%&2S69!#6l$6:!#??'6;!#??568O2O2Q6;!#9&+66!#??5;!s|%<!s]'6O2S6=!#??'6<!#??DV!#??H!u$+!#??4V!#??3!sS+!#??'U!#??5!u{,!#??%6:!#??'6:!sE$!#??7U!#??3U!#??3U!vm&6<O2S6>!#??-U!#??&aQ2VQ23Q6>fE!#??5VO2S6?!#??7aO2Q6?!#??6V!#??;aO1S6@O2S6AO1Q6>Q2qQ6<Q6A!#??%6<!s5'J!s5%!#??'6AQ6<!#??56@!y;%!$5L,6@!#??36=!#??9!yz&!#??$!s3$!#??667O3O3S6B!#??+!s9$!#??9TQ6B!#??06C!x8&!xG&CQ6:!#??Cmfl!#??C!#3L$63!#3>=!$/7Hn!#?-85FO1O1S6D!#>s36E!s95F!#?-%6F!#3Z$G!#?-54`!#>~-!sl$!sR$H!#>~5!tE$2O3Q67O5S6I!#>~/!#6?-!#6f%!#9A-!#9i&69!#9i$6JQ!#9H'Q3W!#6l-!#Vs4!#>n/6K!#736S6L!#>n/6GO2S6M!#>n2vO2Q6M!#>n26G!#>n@!ua$O4O2S6N!#>n-!s^$6N!#>n4U!z1+!#3m/!#>n=6H!#>nDTQ3Q!#>n$4Z!#nu15sQ3K!#nu&6O!#>n3}!#>n&S6PQ5!#;h'|Q3[!wK$S6Q!sa%R!#>qB!#@@$S6S!#>q'6T!xV,4Y!#>q%mO2S6UQ3H!xO'!t]0OQ3y!#>n$52Q5{O4S6V!#Vv35v!#>k2V!#>k36L!#>k4!wC,O5S6WQ69!#>kE!uo5!uM/6JQ!uC+S6XQ2HQ!u#%!t}$!zP-V!#>]E!t`1!#>]?!$9N$!s/$!}M%YO2S6Z!#>UFV!#>UWS!#>U+[!#6&%\!#>U+]!#>U6Z!#8@$]!$$Y,O!#nb5s!s|%^!s]&4OO2S6_!#>U+^!#>UDW!#>UI\!#>U;T!#>U4\!#>U2S!#>U6\!#>U2\!#>U+\!sE$!#>U7S!#>U3S!#>U3V!#>U&^O2S6`!#>U-V!#>U&3Q2TQ23Q6`fF!#>U5TO2S6a!#>U73O2Q6a!#>U6T!#>U;3O1S6bO2S6cO1Q6`Q2qQ6^Q6c!#>U&^!s5'!#>U$^!#>U+cQ6^!#>U6b!y;%c!#>U,b!#>U4_!#>U:Z!#>U-Z!#>U:Y!#>U$d!#>U,Y!#>U<UQ6d!#>U1e!x8&!xG&eQ6\!#>UCnfm!#>UD!#3c,6XQ3WQ6VO4S6f!#3G=!$-nH!#>f918!#>@$g!#>S4h!s95i!#>f&i!#3k$j!#Vn9_O!#n`/!sq$!sW$k!#>k6g!#>k&YO5S6l!#Vk5!#:F-!#:5/!#9c&6[!#9c%m!#:F&O!$&=%!vY+!$-j75tO1S6n!uZ+2S6o!#7I6S6p!#>s0jO2S6q!#>s16KO2Q6q!#>s3j!#>sAl!#>s'r!#>s/jO1Q6r!#>s4V!zO+!#43/!#>s>k!#>sDEQ3B!#>s$52!#>s5y!#>s's!#>s26S!#>s+tQ6!t8'4YQ3KQ3HO4S6uO!$-mE!#@B$S6v!#ne46J!#>m%nO2S6wQ3P!tZ%x!#>p6UQ3ZO4S6yQ5YQ6QO4S6zO4S6{!#>v16K!#>v2W!#>v4p!#>v4!wF,O5S6|Q6[!#VcK!v[/!vJ/6m!vJ'!uN%}!~f-xQ2HQ6z!#?++!za,W!#?+E!tn1!#?+>g023US6~!#V`&~!}k$70O2S71!#?1FW!#?1W!%-C&2S72!#6^$73!#?1'74!#?1571O2O2Q74!#8t,~!#?1+P!#?X&~O2S75!#>y'1P!#>yDX!#>yH!tp+!#>y4R!#>y3!sS+!#>y'Q!#>y5!uk,!#>y%73!#>y'73!sE$!#>y7Q!#>y3Q!#>y3WQ1\!#>n-W!#>n&2Q2RQ23Q1\fG!#>n5RO2S76!#>n7!wG$6!#>n6R!#>n;2!xT%7O1!t^$q!x:$7!#>k%1P!s5'J!s5%O2S78!#>b%77!sj$!%+[4!s|'O2!sa$!%+`'!s>&!#>x275!#>x9!yi&!#>x$!s3$!#>x670O3S79O3S7:!#>{+70!#>{<VQ7:!#>{07;!x:&!xI&;Q73!#>{Cofn!#>{D}Q1fQ6{!#3,=!$-_H!#>j&5p!#>;,7<O!#>N27=!#>N%7=!#30$>!$-08!%'g$!#>0+!sq$!sW$?!#>N23<O2O3Q70O5S7@!#V60!#5j0!#8F'!#85$!#9B17!$x8%7A!#>O-!#V6;!#>A/7B!#6^6S7C!#>A/7>O2S7D!#>A2oO2Q7D!#>A27>!#>A@!ua$O4O2S7E!#>A-!s^$7E!#>A4W!ym+!#3S/!#>A=7?!#>ADX!vK$@O4!vp$!#>A3U!#m{96v!#m{'6U!#:o,y!#==%O4S7F!#>;B!#?b$S7G!#>;=oO2S7HQ3|!sz%I!#>;6}!#>;$7JQ60Q!#?^$!#>52o!#>52X!#>537C!#>54!w:,O5S7KQ72!#>5E!uo/7I!$,}+!tn%!s2&A!#>;+S7L!zf+!zG-X!#>#D!t`2!#mdC8O1S7M!#>&%7!$i/$7NO2S7O!#>&+:f0Q!%s,'!#=&'P!#=&6O!#7'$P!#7'+7M!#U51!#=#$Q!sX'MO2S7R!#=5'7Q!#=5&:Q2B!tE33S7S!tE$EQ1MQ!s2&:!sL+!tG$J!s8/!#:T%!sI-!sx,e!u1'MO2g0243S7T!sE,1O6Q7Qg025]S7UQ1M!s8%R!#91:O!#91-O!%>[$26>S7Vg026fS7W!#9;0NO3O3S7Xg027RS7Y!#9=&N!#9=':Q7X!u--:!#8k@pfo!#8kC!zF23WQ!z#B!#8y9n!#8y02!#9992Q5GO1S7Z!#8w$[!#924\!s95]!#9E&!$5J$7^g029;S7_Q7W!#PG5!si$2O3!sA7[!sA&7NO4S7`!#9?/!}I34!yL1S7a!v:/!$$38!$$6$_!u0'!$pR-7c!}l7!#920^O2S7d!#9217BO2Q7d!#923^!#92A`!#92'e!#92/^O1Q7eO3d!#{?G!s+0HQ3K!#8W$60!#8W5}!#8W97G!#8W+w!s:&6mQ3U!#7Y%!#OiD!#Tv%7f!#8T=pO2S7gQ4Y!tQ%!$=O34Z!#gX$!#:&'7A!#:&-!{Z'!wm,Y!#6[5!}6-f0O5g029gQ1IfX!%fs&Q2`fDfHQ1EQ1EQ2_g02;MS7hO1Q1}Q7hO1g02<9Q1Eg02<WS7iQ1Ef2O2f1g02=5Q1E!%U2$2=SS7j!s5$g02>!s'$US7k!s8'?@S7lg02?_S7mQ7mg02@?S7ng02@_S7oQ!sQ&Q7lQ!sG$Q!sB$ACS7p!tL%AnS7q!tw$3O2S7rg02BQS7sg02C8!yY$!sD%!%D^%2S7tg02C[S7u!sg%D>S7v!sI$rQ4qO1S7wO2Q!sD$Q!s?+5FO1S7xO2!s9,7ZO1S7yO2!%TD%4g02DaS7zO7Q1eQ7mO1Q!u79Q!u2$Q7rQ7s!t7't!t#'OO2S7{O3O4Q7zO7O8g02EA!sm,nO2S7|g02Ecf0f2!|E$iQ39!|+&ig02FUf0f2O2Q39O3dg02G!#h'$~f1O3O4S7}i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!yU$:i2;4__x!yc%;!y:&1if0Q1jf1Q1JQ7w!s+$xQ!v=$!%m%%i!sB$f2!uY$O2!&3P$pB112:!s+$;f0Q1M!z@$f:O3i2<7__arith!tS$<O8!%nY%!zd'!#N8%g02G`Q2`!#4P$!wM$IE!#=0&M!#N_,!%W_:f!#7S4~O1S80O2S81O3S82!su,7RO3g02J0!un'x!w^%1Ef0!#BC%!s9,!yw%JU!s9%f1f0O3O1i2=1y!sR$=!sX'MQ1M!#P%&MO2Q81Q7Rg02K3!t5'!s%/J!t<0!s19!sr%!$%t$Eg02KY!t^+L<Q1J!t[$2O4O2i2>1m!s]$>i2?1n!s1$?!#Qh&8Q80Q7Mg02L`Q2i!tT,2nQ2n!tL:2i!uC&2nf0O1!#EU'7~Q7!u^'7MO2O<OBO<!sO$_Q!#3d-Q!#3W$1O2Q!#3D%!|YCg02ME!|['!s+%rQ7{O3!|f&!#D2$!|c&Q7|Q7}!{c%!{W%!{N%!{F%Q!xE'f!vf%Jf0!zr$!sj&!zq%!zk$O1!zY&4Q82!#CF%8!xg%!zh$[!{4%0O4!#Cl$f1Q1Mf0O6!sF&Z!{0&MO!#[O'lfrQ!#\~-:f0fs!#Es'83!#DT&KQ19frO2S84!t~':Q2B!sR+!sO%:frQ83!#Dj$f!#eV%1:frfr!#DU+84O2Q7TfrO1O6Q1JQ84Q6~O2Q7UQ84!#DL$VQ7WfrQ79O3S85Q7Yfr!#Ur1:Q85fr!#CTCtfs!#CTC!s+;4YQ3}!#=O$7H!#=O45YQ!%RUA3y!#<o$86!#=`'!#<c$qO2S87!#<y&mQ52Q5!#S\%S88!#=mBU!s|&9!#=m=sO2S8:Q5}!sz%;Q7a!sn05OQ60!#=p$7g!s:&7AQ4ZQ51O4S8<!#=s8\!#FOO!$G_$S8=!#5G38>!#Et%8>O2O3S8?Q!#Eo-1rQ4_!#X3-!si$!#Et+1r!%E1$8@!sI&8@!#X8&4S8A!#Ew/!vn/!u~88:!u~+!um0!#X#4!#Ep/8B!v45!#Ep18?O2S8C!#Ep2cO2Q8C!#Ep28?!#Ep@!uM$O4O2S8D!#Ep-!s^$8D!#EpV51Q4Z!{G&g!{G560!{G:89!{62!~v$E!zB'mQ5Y!z8&O4S8!#WSC!|r%S8!#WS>tO2S8HQ6S!sz%I!x662H!x6%!|g+7A!|g'S8J!xG-!x$-]!#F'6VQ7WfsQ79O3fsf0O5!#UP+!%S_'!#61/g02MlS8KQ19f0g02NQS8LQ19g02O6O2S8MO3g02O[!%v_-8N!#hp'!#6a,!sH,2S8O!#6h+!t'$Q2BQ!t#$!zZ-!%b_$2S8PO3Q!sz+!#74%!%vj3!so&f0Q!sV1!#jD$:Q8N!#U?'8N!sE$!#7\'OO2Q7T!%v401JQ8O!#7c+O!#jC$u!u>/!#7j%QQ2x!t\-!#7q2!uT$8QQ8MO3S8RQ8N!#8$Cuft!#8$<S8!yX'!z=/!yM88!yM,!y<'S8T!y?<!#5O3!$=~-H!#5=2U!#5=&U!#5=$Vg02Q=!#4t%!#rz$!#4}$5G!#573!%hb/!xV&3!#jS$8W!#59%!tw'N!{87S8X!#4=0VO2S8Y!#4=18BO2Q8Y!#4=3V!#4=AW!#4='Z!#4=/VO1Q8Z!#4=WXQ5!#h8$!}z$!#4=3!#d`:8!#S/+8!s:'6mQ60!#35%!#S/C!#5[%S8[!#40=uO2S8\Q6v!sw$!y^6\!y^&!#5^&7A!#5^-O4S8]p,1Ff0!wr+^!#4+5!{c$!#S'%Qi!wg$SQ8Xg02SKS8^Q!vp$g02SeS8_!s4%Q!s/~!s/8=!s%$>Q1x!#XOH!w-'6!#@H&`!vr&xO2S8a!xa%!s8$p+01@O2S8b!xn5!sY%{O2S8cQ!%n/GvO2S8d!tB&e!#:R0p+01BO2S8!#ol'm!s\&zO2S8g!sr,7H!sh&h!ycH!sk%wO2S8i!uP%!yj<p+01DO2S8j!t<-g!t<&k!y~;j!y~%!sh+AO2S8l!sG&7A!tO&yO2S8m!wB-w!s~&nO!#ZW-!#3@,l!#@T,1YQ1Z!#7V,!#dk'!%zr3>f=f<!%Ob+!%7U&!uQ$!&Y{+f6f5!$wo+!$_s'!$H4'!$0H'!#q6+!%{NN4f3f2f1!%{N%!uJ-0!|p-3!&Cl10O3S8o!&@]1!s;$p!s;$VQ1If0O2S8q!&HH+0!#MX+S8r!s>$?f0p,1Lp+01!&Dg&h!s9&!&>L%S8sQ1@!s:'!#:L$Q1A!sX%1O!&Yc1i2@2m'!~m$@O2i2A2t6!s4$AO2i2B2t5!s4$BO2i2C2t!#OQ$CO2i2D2t!#=e$DO2i2E2a7!s4$EO2i2F2a!sl%FO2i2G2a!sl%GO2i2H2a!sl%HO2i2I2a!sl%IO2i2J2a!#4I$JO2i2K2a!#Z3$KO2i2L2t!sB%LO2i2M2t!sB%MO2i2N2t!#TL$NfrQ!#4f&!#4X~!#4Xp0!|<&tQ!}|'!|e%~O2S8u!#4K48g!#4AB8\!sy&!#x-+!}l+6mQ8mQ!}Q'!#3g88e!#3O@CO2S8wQ!#4T$!#3>6w!#:>%b!s:&7AQ8aQ8`!~n;k!~nWp+01A!~q=C!~q~!~q[!~b%!~S%!~I%!~75!&PR%!}~=D!}~5!}x'!}r'!}l'!}f'!}`'!}Z'!}T'!}N'!}H'!}B'!}<'!}6'!}0'!}&%fq!|t~!|t9!|k[5!$n~%8xQ!#=4%!|k&}O2S8y!|k6m!|kD!#=:&z!|k,!{N'6m!{N/!|k:!$@t88f!}K&!|^7f!|^&u!s:&7AQ8iQ8t!|^;j!|^[@f~!|^;B!|^~!|^~1C!|^CC!|^~!|^@fp!|V~!|V0!|M\!$6L%8{!#9J&!|M&|O2S8|!|M6a!|MD:!sy&!$bO'!{=,6m!{=/!|M:z!|M9l!},&!|M7l!|M&!&'x&7AQ8dQ8x!|M;i!#EuW~f}f|!|J9A!|J~!|J~1B!|JCB!|J~!|J8fl!|B~!|9V8[!#8_&Q8c!{v6i!{vDE!{v&~!{v,!zf'6m!zf/!{v:}!{v9b!|V&!{v7b!{v&|!s:&7AQ8\Q8{!{v;h!{vX}f|f{!{v9@fw!{v~!{v}A!{vCA!{v~!{v0ft!{ny!{eSG!#7w&Q8!#lE58d!{eD7!{e%90!{e,!zU'6m!zU/!{e:~!{e9u!|E&!{e7u!{e&c!s:&7AQ8HQ8[!{e;g!{eX|f{fz!{e5f~fvf~!{b~!{b{@!{bC@!{b~!{b$fk!{Zp!{QS9!#7R&Q8m!{Q6\!#gY:k!{@,c!{@-!z0,!{@990!{@9y!{x&!{@7!${y%8!#|U,8:Q8G!{@;f!{@X{fzfy!{@6}fuf}ft!{@~!{@uf~!{=?f~!{:{fj!{2g!{%S6!#6n&Q8a!{%6H!{%;h!{%,g!{%-!yq,!#7C9k!{%9|!{a&!{%7|!{%&m!{%-EQ89!{%;e!{%Xzfyfx!{%6|ftf|fsfr!{%~!{%t}!{%@}!{%sfi!zy^!#Q@Z!$K]%S91!#nu&Q8i!{%6:!{%;n!{%,!yq'6m!yq/!{%:h!{%9c!{a&!{%7c!{%&!s@'7AQ87Q86!{%;d!{%Xyfxfw!{%6{fsf{frfqfp!{%~!{%r|!{%@|!{%kfh!zyU!zpR7f!#wl&Q8d!z_6E!z_;`!z_,a!z_-!yO,!z_:n!z_9g!{?&!z_7g!z_&i!z_,7gQ91!z_;c!z_Xxfwfv!z_6zfrfz!z]$ofn!z_~!z_p{!z_@{!z_cfg!zWL!zNSG!#|~&Q8\!zN67!zN;t!zN,i!zN,!y>-!zN:`!zN9m!{-&!zN7m!zN&d!zN-HQ7f!zN;b!zNXwfvfu!zN6yfqfy!zL&mfl!zN~!zNnz!zN@z!zN[fa!zFC!z=R6v!$0Y&Q8!$K_57!#zj:8x!z=,d!z=-!y,,!z=:t!z=9a!zu&!z=7a!z=&\!z=,6wQ7!#ML;a!z=Xvfuft!z=6xfpfx!z;'fk!z=~e!z=my!z=@y!z=Sf`!z5:!z+SS!$&,&Q8:!z+6!#LO;{!z+,\!z+,!xt-!z+:x!z+9i!zd&!z+7i!z+&H!z+-U!$=B%!z+7`!z+Xuftfs!z+6wfofw!z&'fj!z+~dfc!z+kx!z+@x!z+Kf_!y|1!ysR5}!$#5&Q8E!$Cz5w!ys;[!ys,H!ys-!xc,!ys:{!ys9d!zS&!ys7d!ys&:!ys-!$E2+!ys5_!ysXtfsfr!ys6vfnfv!yq'fi!ys~!'9Q$!yshw!ys@w!ysCf^!yk$!yb4!$Gh$!ti/^!w2Xsfrfq!w26ufmfu!w0'fh!w2~!'=[%!w2gv!w2@v!w2;f]g02T?S92!v~&8X!v`Nrfqfp!v`6tflft!v^'fg!v`~!'A;$^!v`5!$R`-93!v;%!$C},]O3S9!'aZ$!$C}+!s;$5!s;$VQ1If]O2S96!s6$R!s6$!$C},97!wE&]!wE$uO3S98!s9$h!s9%!$C}'99Q1@!s:'!wY,uO1O4S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2Q2JQ44Q93O2Q92Q94Q9?fE!s1$5Q9>fA!s1$6Q9=f@!s1$7Q9<f!sR%8Q9;fY!s1$9Q9:f?fU!#4X&!s$G!$YcRQ8XO;eO4OBi2O3sfEpB212OOB!s-%i2P3STK!s3$P!%1f$i2Q2FR!s2$Q!sM'!s-ci2R4LOs!$yE$Ri2S3DIN!s3$S!'bs=efd!'HW>YQ1ZfcQ1!'HZ6!'HT&!'HR$d!'f;1TfSfR!{6Q!'ff%!{6&!'bs,M!~p/ei2T2MI!}y$Ti2U2WM!s2$U!$v^$n20010000!%M6%000!$HT$5i2V2MU!s2$V!sRC!s+$P!sLHQ!sL+1!tF;W2_H!s2$W!sREX4DOUT!s4$X!sTEY2DR!s2$Y!sRC!#5I$i2Z3y3!$Kk$Zi2[3y3!sF%[i2\3y!$w6%\i2]3y!'OW%]i2^3y2!#62$^i2_3y2!sg%_i2`3y2!sg%`i2a3y1!sg%ai2b3y1!sg%bi2c3y1!$NH$ci2d3y1!$NG$di2e3y1!tj%ei2f3y1!$NE$fi2g3y1!$ND$gi2h3y1!tC%hi2i3y1!tC%ii2j2y!tB%ji2k2y!tA%ki2l2y!t@%li2m2y!t?%mi2n2y!t>%ni2o2y!s{%oi2p3w1!uZ%pi2q2dF!s2$qo").
Qed.
End DKIT.

Definition Z_GOT_ERRMSG : Z := 0x29438.
Definition Z_ERRMSG : Z := 0x29320.

Lemma errmsg_cells : forall m, relro_clean m ->
  rw_cells psegs m Z_GOT_ERRMSG [C8 (wz Z_ERRMSG)]
  /\ rw_cells psegs m Z_ERRMSG (map (fun p => C8 (wz p)) Z_ERRMSG_PTRS).
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold Z_GOT_ERRMSG, Z_ERRMSG, Z_ERRMSG_PTRS. cbn [map].
  split.
  - pose (cs := [C8 (wz 0x29320)]).
    apply (InitMem.rw_cells_recast psegs m 0x29438 [CB 8 (cells_bytes cs)] cs).
    + apply (InitMem.rw_cells_image0 psegs m 0x29438 (cells_bytes cs)).
      * intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
      * vm_compute. reflexivity.
      * lia.
      * change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
    + cbn. repeat split; exact I.
    + vm_compute. reflexivity.
    + reflexivity.
  - pose (cs := [C8 (wz 66651); C8 (wz 67163); C8 (wz 66447); C8 (wz 66797); C8 (wz 66568); C8 (wz 66304); C8 (wz 66880); C8 (wz 66867); C8 (wz 67058); C8 (wz 66447)]).
    apply (InitMem.rw_cells_recast psegs m 0x29320 [CB 80 (cells_bytes cs)] cs).
    + apply (InitMem.rw_cells_image0 psegs m 0x29320 (cells_bytes cs)).
      * intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 80 in Ha. lia.
      * vm_compute. reflexivity.
      * lia.
      * change (Z.of_nat (length (cells_bytes cs))) with 80. lia.
    + cbn. repeat split; exact I.
    + vm_compute. reflexivity.
    + reflexivity.
Qed.

Definition Z_CFG6_FUNC : Z := 0x292e8.

