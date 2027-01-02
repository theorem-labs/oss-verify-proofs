(*                       the MACHINE WALK of target_run segment U_A03 = ARM 3 (def_new) on the r2 UBSAN pin (api r2
           ,             ubsan         , lps         ). In r2 UBSan dsl_step is inlined in target_run (       , UBSan), so
   the arm has the plain shape; its callees are out of line as in the 11-15 UBSan dsl_step, so the walk follows the 11-15
   UBSan arm-3 head (        D17b/DU/Sp/A3_head.v: a3_ch, a3_fl, a3_ns_enter, a3_ns_null, a3_ns_fill) with the r2 offsets,
   the r2 frame (D17b/DU/Tr2/PSpFrame: V = SPF+504) and the r2 register roles. Symbol + offset only.
   The r2 code (read off the r2 UBSan listing,              +                ):
     +0xce0  sd s5,144(sp) ; dsl_u8 x5 (s3 = level byte, s5 = 171, s2 = ml byte, s7 = st byte, s1 = b4 & 7, s0 = s1 + 8),
             the wrap byte mod 3 (mul 171, srl 9), the switch (+0xd44 / +0xd54 / +0x1d4c), +0x1d50 jal dsl_flag     (ua3_ch)
     +0x1d58 s4 = plain ; jal new_stream                                                                               (ua3_fl)
     +0x1d64 beqz a0 -> +0x1e0c li s10,2 ; j +0x2934                                                                  (ua3_null)
             else the byte mods, plain -> jal deflateInit_ (+0x1dfc) / jal deflateInit2_ (+0x20d4)                   (ua3_args)
     ... the note, note_msg / dsl_hput, and the accounting tail +0x2930 .. P_ARM_EXIT (later sections). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A03_walk () := KReplay.lz_vm "#%E9I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z2le!tt>Z!tOI1!t,<3addC;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU3Tr28PSpFrame:P_TR_FRAME!t?=powC9!t?U3Lib4Step8rw_cellsC:!u,]5DUImg5psegsK!wc;4list02I!t|Z5Cells4cell00K!skf1!txB1!vvW7DslSpec7Vm!t9$3VAT!y#l7P_V_OFF!x_[3Arr4u8ro!uPg7mv_prog!t[\Mem7mem_inv!v@_2Sp4U_u86u8_pre!uQg;!uQ&_len!uU[5!wx$5munch!#4^;4prod00I!#4@>0K!sdA1!tpbwmonoC=!zaa3Seg:U_A03_walk8Choices36ua3_v5!#4P[Exec3evt!sg[6MState2MS!vDa3mkRC!#;G?7Z_to_bvC<!vhp<UA3_RET_FLAG!wl{7ua3_wb0!xt~3_bs!t,~3_b2!t,~3_b1!t,~3_b3!yNr:U_DSL!yL$K!#AdB2!|&[8PropExec7seg_rom!#5?15Logic3and00I!#7>e6vmc_wf!#6/-!t6-2eq!#D#=6modulo!#D'?!#C^<2lt!#9Of5VSIZ!#CS<6of_natC!ww<length!tXhmv_pc!spg<mv_frame_end!w_9or00!#>e^>bytes_at_bound!#7q`:munch_refl!sobwmono!so`8StepFast;sf_evt_stepK!#N#C1!#:%@D!#:%%_obligation_1K!#Ol95Riscv5Instr5instr07!sRHmsize04!sRA7Prelude4tree02!sSO1!#4fC1C!#R8X<write_to_mem!zV_2wa!ts<3nat!#Bz\3Mem3le8K!#5?:!ur[:fetch_word!#El<bool!#EN>!sF$2!tPZ8is_ecallI!zPM0C!yOADecodeC:d!s-$_any!}Hd@sf_install_store!}&A6bv_addC!{GIsext!yPA!v|L6BvBase=!~R$le_bytes!tzA;bv_unsignedK!x3Y>!#[c&result01!x;A3Sem4core00K!sOJ1!x0h!x$$8_directI!w8@0!t?d=sf_addr_ztobvC!}q78eq_trans!#BQc9b_addsex!#M2[4StepD!xw'_!#9'&add!v$d6!v$$!x1e7sf!#<N_!uY$>!#]x&!#>|aCells:!sp%size!w>a!#XH%!z`%_c!}m$!#8<74Tru!{u^!t<$A!uy+!t=%ok!u|a5c!uw_!sj%7cell_at!sla6!vX%!y7jwrit!uMb8!uM$up!y~\3TacA!wm%lb_of!zt%!#<{A1!t<fu!t<,!#4j76eq_sym!#L+;9add_assoc!t[_5dfact!sh_?!|a&tx_introK!sr^4ibnd!#Ea3!#R6,1I!}j=0!ve87f_equal!vC`ib!}z^3Tac9!vC+!sl_@!|H+!#Oh$!#QQg9mv_op_off!stg6mv_cfg!sqg:!sq%_len!#n>f2!tbkrepeats!sug8mv_ters!#jekstep_max!y/kbudget!uakstep!vVh7mv_n!}IZ!vU7n_liberr!vUkn_skip!stg=mv_saw!tnn:mv_last_rc!xFkn_chk!vZmfail!stkfailed!wPkalloc_ba!}gi<mv_out_!#B1[!sw3>!sw&writt!#vJX!vb7diges!~ch6mv_rng!z6karena!#3Vjlive!#9^f5!vGhh!y'l4mv!#>gh7mv_bi!#;?ln!ssk:mv_scratch!#U\;ind_rC4!#Gr%9micromega;ZifyClasses7rew_iff!sMB5mkrel!t89if!#SH%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#K]14Znat5Nat2Z9is_nonnegI!sq5:ZM!s|,!s`$!xc$!#sj3!$2<20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula06!sh6=Ring!t}+7!sQ'0C!su;5eKin!#fg=uni!t\?4ki!#Ll$!t|D4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!ym@CZ!sT$Checker_s!#Sg$!sX?=!sX0C!ya<4fi!#]f\3Mem:!#yG$_le8!sm\Tac<u8ro!#Oi&K!uQ@!|r02!whD5Psatz06!sOK2!tLN1!}x@3!sD@!{zG8!z>I!sqG3!wd_6wds_okI!si^5wdesc!$Am\!sj-!#]@_>!#}R$!#wf$w!#~Ga;!#}V$!ss$!#{dM8!sRHaluop!#o'e8sf_congTC!#pFC5alu64!t@\!#mo&8alu_addi!sp[!$;z%;lit_add_lit!v}N3!vQd:sf!#pr$MR!wEl!#o1hbtg!$1S<3app!t4[4Exec7evt_cut!$G3f;dsl_u8_pos!svpspe!#gD[6ExElim9ex_elim_4!$Iljv!#ec\!{R&6ret!$5ei6s!sq%!uRf5u8!tcZ!#6n'call!#jh+!#99^!#jh$0!#:g_ibs!#ima8!uG'!#91`B!#in'transport!#=\E5!sJF!$NLa=disjoint_fro!$4J\Arr>u8ro!uU,!tea;!#=N$!$%0_!sp%<!#>@%eaken!#RQ73not!#GY59SatDivModCZ_mod!#Ox%!s,&!#u';>pow_pos!sNC:pow!sJC7div_mod!$_s<mul!sC=div!sC<=mod!tu$!#we$!sM@neg!sM25!v@$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!xDZ9LiaTuning9zify_done!|5F7!#H&H5!#wD75False!#4:\!zH%7outside!sla6sub_fp!|mb!#FH$!|m$!$[R=N00!$8#@5bv_eq!#~;;ind!#>Jg!$_O$_n!ys/!|:4ad!yr$!v7[!#FM'6v!#FK$!#GeC2w!v<B9bv_!$5B$!#>lbw0_lit!$^r~_v!$Vn~3_v!$X|~3_v3!xfhndi!$Yl~_b4!z~<4la!#Z9\7ZBridgeA!$<K'lit_!sx$!$az@bv_wrap!#QXM:!w/d!#P>$!w1~!w1$v4!x8~3_b5!u~d5v_mul!xacBinr64_!xg/!syc;zr!yR$!#T7$!#;}3!#dd17!#6$D7mul_div!$U=Hul!#XW_!v}+m_mul!#VGMB!#3Ifsrli!$_U<shiftr!||N7!$OFIz!#B0]!}O1srli!vSN9!vShl!vSD!|6d9zr_!wET3!vrjlli!vFhubw!#7w@8bv_swrap!#J4<sub!#aQH32!vHN2!szFlow3!$lid6w!u~$!zbN=!#E[f<!#[>$_range!%-9V!sr%6USpTac:byte_cases!wp=eqb!t7d8zforallb!|n=eqb_eq!#@#<on!ts>9land_!sIAmod_smal!#73N5!sRG;branch_cond02!#dW;4negb!#6GH6bv_eqb!zc\!#f;&<sf_!tk&pc!wA?_dec!#Q&16Specif7sum!$dF$!#Mv79False_i!$MR95proj!#z$+4Bool!s'$=negb_true!$%;6!#Me+eqb_neq!sh6>!sh$f!tM%ff!#hn<s!tj4!sC-fs!#O2<3opp!#CDz8ua3_wrap!#9Gb:zr_mod_any!zjT!#@lev_sub!u:c6zr!#D_^!$|}+alu_sub!~?N:!#E0D6!%$1q9UA3_ENTRY".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the arm's labels (symbol + offset) and its callees *)
Definition UA3_ENTRY : Z := (addr! (AddrU.f_target_run + 0xce0)).
Definition UA3_RET_FLAG : Z := (addr! (AddrU.f_target_run + 0x1d58)).   (** ra of [jal dsl_flag] (+0x1d54) *)
Definition UA3_RET_NS : Z := (addr! (AddrU.f_target_run + 0x1d64)).     (** ra of [jal new_stream] (+0x1d60) *)
Definition UA3_RET_INIT_ : Z := (addr! (AddrU.f_target_run + 0x1e00)).  (** ra of [jal deflateInit_] (+0x1dfc) *)
Definition UA3_RET_INIT2 : Z := (addr! (AddrU.f_target_run + 0x20d8)).  (** ra of [jal deflateInit2_] (+0x20d4) *)
Definition UA3_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2104)).   (** ra of [jal dsl_note] (+0x2100) *)
Definition UA3_RET_NMSG : Z := (addr! (AddrU.f_target_run + 0x2114)).   (** ra of [jal note_msg] (+0x2110) *)
Definition UA3_RET_HPUT : Z := (addr! (AddrU.f_target_run + 0x2130)).   (** ra of [jal dsl_hput] (+0x212c) *)
Definition UA3_TAIL0 : Z := (addr! (AddrU.f_target_run + 0x2930)).      (** add s6,sp,696 (rc 0 / 1 come here) *)
Definition UA3_TAIL2 : Z := (addr! (AddrU.f_target_run + 0x2934)).      (** li s7,255 (rc 2 comes here) *)
Definition U_DSL_FLAG : Z := AddrU.f_dsl_flag.
Definition U_NEW_STREAM : Z := AddrU.f_new_stream.
Definition U_DEFLATEINIT_ : Z := AddrU.f_deflateInit_.
Definition U_DEFLATEINIT2 : Z := AddrU.f_deflateInit2_.
Definition U_DSL_NOTE : Z := AddrU.f_dsl_note.
Definition U_NOTE_MSG : Z := AddrU.f_note_msg.
Definition U_DSL_HPUT : Z := AddrU.f_dsl_hput.
Definition U_ZLIB_VERSION : Z := AddrU.a_target_run_24.   (** zlib's version string (deflateInit_ / deflateInit2_'s version) *)
Definition U_A3_FMT : Z := AddrU.a_target_run_66.         (** "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n" *)

Lemma UA3_ENTRY_arm : P_ARM_ENTRY 3 = UA3_ENTRY.
Proof. vm_compute. reflexivity. Qed.

(** rewrite the first register value [Z_to_bv 64 e] that is, as a function of the byte [b], equal to [f b] on all 256
    bytes (11-15 UBSan A3_head.v rw_byte, verbatim) *)
Ltac rw_byte b f :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    let Fb := (eval pattern b in e) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?g _ =>
      let E := fresh "EB" in
      pose proof (byte_cases (fun r => Z.eqb (g r) (f r)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

(** one [jal dsl_u8] at V = [vA] over the record [v0] (pre [PRE0]): the call, then the closed V at the next record [v1]
    (= [set_pc v0 (u8_pc v0)]) and its pre [PRE1]; [b] = the byte read, folded *)
Ltac u8call vA v0 PRE0 v1 b PRE1 :=
  let V1 := fresh "V1" in
  lazymatch goal with
  | H : VAT psegs ?mx vA v0 |- _ => rename H into V1
  | |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v0) by (vat_close; assumption)
  end;
  call (dsl_u8_spec vA v0 _); [exact V1| eassumption| assumption| exact PRE0|];
  clear V1;
  match goal with H : VAT psegs _ vA (set_pc v0 (u8_pc v0)) |- _ => fold v1 in H end;
  try fold b;
  pose proof (u8_pre_next _ _ _ PRE0) as PRE1; fold v1 in PRE1.

(** the wrap: windowBits of base [b] and wrap [w] (dsl.c: wrap == 0 ? base : (wrap == 1 ? -base : base + 16)) *)
Definition wbZ (b w : Z) : Z := if w =? 0 then b else if w =? 1 then - b else b + 16.

Section Choices3.
  Variables (F : bvmap 5 word) (fc : bv 32) (SP : Z) (v : vmc) (payload : list byte).

  (** the V records and the operand bytes along the five reads (op_def_new: level / ml / st / bs / wrap) *)
  Definition ua3_v1 : vmc := set_pc v (u8_pc v).
  Definition ua3_v2 : vmc := set_pc ua3_v1 (u8_pc ua3_v1).
  Definition ua3_v3 : vmc := set_pc ua3_v2 (u8_pc ua3_v2).
  Definition ua3_v4 : vmc := set_pc ua3_v3 (u8_pc ua3_v3).
  Definition ua3_v5 : vmc := set_pc ua3_v4 (u8_pc ua3_v4).
  Definition ua3_b1 : Z := u8_val v payload.
  Definition ua3_b2 : Z := u8_val ua3_v1 payload.
  Definition ua3_b3 : Z := u8_val ua3_v2 payload.
  Definition ua3_b4 : Z := u8_val ua3_v3 payload.
  Definition ua3_b5 : Z := u8_val ua3_v4 payload.
  Definition ua3_bs : Z := ua3_b4 mod 8.
  Definition ua3_wrap : Z := ua3_b5 mod 3.
  Definition ua3_wb0 : Z := wbZ (8 + ua3_bs) ua3_wrap.

  (** [ua3_ch]: the arm's entry .. dsl_u8 x5, the wrap switch; ends having entered dsl_flag *)
  Lemma ua3_ch : forall (Q : machine_state -> Prop) (m : word -> option byte) (w144 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    rw_cells psegs m (SP + 144) [C8 w144] ->
    VAT psegs m (SP + P_V_OFF) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre (SP + P_V_OFF) v payload ->
    mv_prog v + mv_prog_len v <= SP ->
    (forall (m' : word -> option byte) (z11 z12 z13 : word),
       munch [(SP + 144, SP + 152); (SP + P_V_OFF + 16, SP + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SP + 144) [C8 x21] ->
       VAT psegs m' (SP + P_V_OFF) ua3_v5 -> u8ro psegs m' (mv_prog v) payload ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 UA3_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 ua3_wb0) (Z_to_bv 64 ua3_bs)
                  (Z_to_bv 64 (SP + P_V_OFF)) z11 z12 z13 x14 x15 x16 x17
                  (Z_to_bv 64 ua3_b2) (Z_to_bv 64 ua3_b1) x20 (Z_to_bv 64 171) x22 (Z_to_bv 64 ua3_b3)
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DSL_FLAG) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U_A03_walk ()) [] "#3P|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q16!s\%=O1!tB%S1>Q1;!s%}g003dS1?g004@S1@Q!uE4!s%Ag004^S1AQ1AQ!ui'BO1S1CO1!s$Ap,2SPO2Q!tJ$5CS1D!s8$g005`O2g0074S1EQ!ta&!t%&F!s6$!v^$GO2S1H!sP%QS1Ig008WS1JfQQ!sq&Q!uE3AQ!wU%KO1S1L!tW'S1MO2S1Ng009_S1Og00:?S1Pg00;DS1QfPO1g00<IS1RQ1PO1O3O4g00<iS1SQ1JfRQ!u2,>1O2S1Tp,1v!sK$?BS1UQ1JfSg00@CS1V!sA$1p,7payload!sM$AOS1WQ1JfT!uG$BSS1XQ!sm%!sP-3Q1?Q1DQ!sk'g00C^S1Y!s4%O2S1Z!vt+>!xQ/DnS1[Q!uQ$F2S1\g00FRS1]Q1]O2S1^g00G0S1_Q!s9$Q1N!va9AQ!vY%`!vY,aO2S1bO4S1cQ1OQ1^Q!sl,DQ1T!sg$!{`$dO2!s9-!sz/!xJ&eO1S1fO1S1gO1S1hO2O4Q1RQ1^O1S1iO3O3f[f3O3g00GPS1jQ1Jf\f4O3Q!vZ%5O2S1kQ1IQ1Jf6!u<$OQ1PQ1QfIO1Q!x+-Q!x#%7Q1Tg00HTO4Q!wl%8Q!wg7S1lg00J3S1mQ1Jfbg00K4S1ng00L6S1og00M8S1pQ1:g00M^O2Q!s3$!wS&S1qf^f]f\f[fZQ!sM'O:S1r!sP'g00PZS1sO2S1t!s9%Q1TO2f8f7f6fSfRfQfP!sR+R9S1uO2S1v!s9+SXS1wO2S1xfM!sg'@Q!}O&3!s+1!w7&yO1S1zO1S1{!x='|O1S1}O2S1~fK!t&+U7S20O2S21fIfHfGfFfEfDfCfBOOp,1F!sO+VVO2p,2fcg00X0S22Q1;O1S23f9g00XRS24Q1JO1O7O3!#56$!s+Ai203z13pB1120i213z12!s3$1i223z11!s3$2i232m'!s2$3f2Q1X!z}<!s%%B!ue&25!s/'6O1S27O2S28!}&3g00Y[S29g00Z6S2:!y5%Q!s7$[CS2;Q1]g00[]S2<Q28!tA$!su$=O2S2>g00\=S2?O3S2@!s\%\[S2AQ2?Q28O2S2BQ29!~7&28g00]!tV$CQ1HO2S2DQ29Q!t3'^AS2Eg00^aS2FQ1=!tv-2S2GO1S2HQ!~n+3S2I!t&%g00_AS2J!#3='`KS2K!#3='2L!tQ&!s:'!sj,2S2M!tP$!u#$!|''O2S2Ng00a\S2O!u2$Z!uC$!sj$C!sM-O2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WQ!|h%[Q1nQ1ofXQ1qfWfVfUfT!{c'fOfNfMfLfKfJ!zE3fAf@f?f>f=f<f;!zS/!#8R6!s58gO1S2XO1S2Y!y%%ZO1S2[O1S2\!s7%]O1S2^!#5Q&O2S2_!{R$Q23fZQ!{@-f0Q!y=,W!v\$@Q2V!uZ&_!uZ&\Q1qf[fZfYfX!ubU!uZ&!tQ-^!tQ3!tB$29Q2BQ2U!tK&c!tK&`Q1qf_!#4D+!tSQ!tK5b!tK3!tB$29Q2DQ2T!tK&g!tK&dQ1qfcfbfaf`!tSU!tK5f!tK3!tB$29Q2IQ2S!tK&k!tK&hQ1qfgfffefd!tSU!tK5j!tK3!tB$29Q2LQ2R!tK&o!tK&lQ1qfkfjfifh!tSU!tK5n!tK3!tB$29Q2MQ2Q!tK&s!tK&pQ1qfofnfmfl!tSU!tK5r!tK3!tB$29Q2NQ2P!tK&w!tK&tQ1qfsfrfqfp!tSU!tK5v!tK3NQ2Pg00b6Q1Jfy!#=]5fUO5!#5=&!#4x-!#B21Q2HO2S2`Q1HO2O2g00cA!#@h&!#@q628Q1dO2S2a!s4'hO2S2bO4Q1iO3S2cO3S2dfzO2Q1[Q2dfzfzO3g00dJQ1Jf{O2Q!#@Y${f{!s>$eSS2eQ1Jf}Q1ofzQ1qfyfxfwfvfuft!vcQ!vW5|!vW'g00f`S2fQ12Q18O1S2g!#>p0!#6-7!#<5-!sG5!#?K'!#H'%S2h!#6-'1S2i!s3,!s$9S2jg00gCS2kQ2gQ2jO2O3S2lg00h6g00hbQ!u#&yO1S2mQ1FQ2kQ2mQ1@Q!t,$2O3Q2f!s8&1{O1S2n!sI-h!sI,12Q1fO1S2oQ1M!sI$oQ1M!t?%pO4S2q!si$5O1S2rQ1ng00iNS2sQ1;Q!s+@g00j;!#A/%tg00jhS2uQ1;f]O2Q2tO4Q!s5%mO2S2v!s8/uO2S2w!sr't!s<&eO2S2x!sN$S2y!sS+yO2S2z!tM1!sY'i!t81qO2S2{!sK3aO2S2|!sN$O4S2}!sU+zO2S2~!uU7!sa'kO2S30!t1/sO2S31!sN3cO2S3!tY%!sP+wO2S33!s~9g!u-1oO2S34!sK3_O2S35!s{&O4S36O4Q23!w[=!s_'lO2S37!vg%38!s;&tO2S39!sQ3dO!u+2xO2S3:!s~9h!u+1pO2S3!sK4`O2S3<!u+-=!s?%Q1qO2S3>!u/?j!t/1rO2S3?!sK3b!u%+S3@!s:&vO2S3A!s{9fO2S3B!v+&C!s;&nO2S3D!sQ3^O2S3E!sQ&F!u7%O4!#BC7AQ!#AY/3G!#4#&g00kJS3Hf|g00lNQ1DQ1NQ2Eg00mMS3I!sU%JO1S3Kg00mlS3LfgO1O3S3M!#8;+S3Ng00nlS3OQ!#Y+$2gO1S3PO1S3QQ2uQ3PQ2!xX$RO2Q2;Q3Qg00oFS3SQ1JQ2_O2Q3RO3dQ3Og010HS3Tg010hS3UO2S3V!sZ$Tg011HS3WQ2lO1Q3U!sW%!tA$\g012HS3X!#SD$3YO1S3Z!tI$YQ1_Q!s?$Q2qQ2rO4O2S3[!tW&Zg0134S3\!s{&[O3dg013e!tg$!uX%f|g0157S3]!vv$qg015\S3^Q2oQ1:Q2pO3O3S3_g016GS3`Q!s%9IO1O1S3a!#6[/3bg016fQ!s-$7cS3cQ1:fgO2O2Q3MQ1>g018MS3d!uZ%9US3eQ1>O2!uL$e!sG%:>!|w=!s+$3FQ3D!zm%3AQ3CO4Q2~Q3@!z}+{O2S3fQ3=!}mE!#5t$S3gQ2wQ!#5R$zQ2}O4Q3>Q36!zD+!vL%2_!zM&2!|0$hO3!z;'O5f0O4O2i241xpB0124Q3dQ10Q3NO2S3ig01:gQ1Jf|!#V5/{!#V5-S3jQ3I!s='3_fgfZ!y&'PO1!uT$!s\'!vr%Og01<9S3kQ3bO2g01<XQ3_Q1NQ3Jg01=gS3l!vQ$!u/'1DQ!w[$!~s&m!#:/$!#Uz%Q1N!sk$>EQ1qQ2o!x{$g01?PS3n!#RM%MO2O6g01@b!s7'Q1MQ3I!tv$]!sF%5O5O<g01AjQ3iO1O;g01C3!us+3jfZ!#A`/!v@$o!#A]&!}j%1D?S3pQ3j!~F%!#Ac'1EH!#@H$3KQ1QfhO1fXg01FZS3qg01G6!#@f%!w&-|!w&1r!w&&|O1g01HES3s!sp&O1f[!w68|!#3B$t!|u%!sE&g01IIS3uQ!sx$O2Q3tO3eQ3OQ3kQ!sz%|!u3%O:O7!#\0$Q3H!u1$g01JOS3v!tG+O3!uS$KTQ1Jf~!u50}!u51w!u5&!s=$QfiO1f\!u'8}!u'%x!u'0Q3uQ!si$O2Q3x!t~3}!w3&3qO;!#]|$Q3Hf~Q3KQ!tz%!#B>$3Q1Ng01L`Q!t\+i!#c;&1Mg!x1%Q3bO1S3y!s1$IO1Q2EQ2FQ1=!sq&!xG&O1f2!tR$Tg01O5S3zO2S3{O6!y3&3JO2S3|g01OU!yS$!sw<k!sw'S3}f3Q!sj'1DQ3JQ3}!yZ&g01PcS3~!#H'$!{&&DQ1M!s}'!|g%Jg01Q?S40!{L+!sE'!u\%Qb!#Y%$Q3JQ1NO3S41O1Q22!#b&$42!w6$!s1$3g01RdQ3J!t~3n!t~+44!#f[%1T0S45!x1$!|Y%S46!s4'aO2S47!t1$]!t9&]O1Q42O5S48f3f2g01U3S49Q41!#Zq'!uu&44O2S4:Q1bO3S4;Q29g01UNS4<Q29Q4<Q4<O2S4=O2S4>O2f1Q49Q4;Q4>Q3l!sm,2=!#e9%N!s1$S4?!vb3=O2O2S4@g01UjS4A!#L5&]Q1Df0!s\&Bi251tpB0125!v_%f1O6Q!w[%4@Q4?Q!w?/=O3O4O6!ta$<Q4=Q3q!s2'<Q3qQ3qO4S4CO4S4DO4!we$VG!se%3JQ4:Q48O4eO7g01WI!v+%!sD%48!sS$XOQ1Jp+01E!y@$!wc$oO1O1S4E!sO'Q28!}H+!#6'&!#\r+1S4F!sE4Y!sE/G!sE3!#^i&!sE%H!sE2g01Y\!sG/I!sf4K!sE/J!sf5Zj!sG/K!sG5\5!sG/L!sG%g01]DS4M!sL+^I!sL/!#4E&!sG-_X!sG/O!t65`e!sG/P!sG5b!tW0Q!sG5cC!sG/R!sG5dP!sG/S!sG5e!vk0T!sG5fl!sG/U!u]5h:!sG/V!sG5iL!sG/W!t15j[!sG/X!sG5kh!sG/Y!t15m6!sG/Z!sG5nD!sG/[!t15o!zr0\!sG420g!sG/]!sG52!u~0^!sG53H!sG/_!sG54S!sG/`!sG55`!sG/a!sG%g026lS4bQ!#Eh;!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%/b!#R9-!s$~!s$+S4c!sKE!s$~!s$~!s$~!s$pS4d!sKE!s$~!s$~!s$KS4eg0281g029<!#<w%1O2!#?S32:E!#==+!sD5;Q!sD5bQ4cg02<^!sA'!$/X,!s$$S4f!s1'!s$QS4gf0fag02=mS4hQ3kQ3bQ3kQ!#~{%DQ28Q2E!~cU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%24e!~uC!s$~!s$~!s$~!s$~!s$~!s$O2!#_c$4i!#_,+2Ef0O1O2S4jQ28O2O2i261npB0126g02>KS4k!sU/!#^0%4E!#O3$lO2S4mQ1H!$%L+!#\<$?O2S4nQ4l!#`5%S4og02?2S4p!#\-&?Q1]f0!#jz%!s4$Q1]g02?WQ1?f1f0O2O1i271y!sJ$7!sP%S4qQ4m!t8,!sj-2?O1S4rO2S4s!s>/4lO1S4tO2g02@5S4u!#][,!#]d+!t\0!s19D!sS&3O!tx%@[!u'+A>Q1D!u'&4O2i281m!s]$8!vj%S4vQ3JQ4sQ!tM_4v!ui$N!#kc&NO2S4w!#do'4rg02AbS4xQ3k!t',2EQ2E!s{:3k!sr&!xx'!w+'yQ3IQ2?!sD'!x>$zO<OBS4{Q4lQ4t!sA&4!#jd&]!s=%O3eOBQ1HQ1H!tu'H!sH+!s=$O3eS4|O<f3O4Q4oQ4kQ3|!#gE%4nO2S4}Q!y==4qQ2!sQ%z!vp'{O<S4~f5O4Q4}Q4kQ29Q!#n>-3yO2S50!zG%51O2S52!sJ,4?!#nK%S53g02BGQ3oQ51!sh0!y|/=O1S54O2S55!#hP%2C0Q3o!s%$Op-0Q3o!ug$!s1%Q3oO3eO3!uIA50Q55!y2i4wQ3yQ54Q!xuN4yQ3bQ2=!x]'=O2O<!x5+4|O<O6S56f9O4Q!vD$CVS57!#iu/rO1O1S58O2S59O1!x>&2EQ59O1O2Q57Q2GO1S5:!sA'!wT$!y,%Rg02D;S5<O1g02DgS5=Q!s3&EGS5>Q1]f!w~$?g02EeS5@Q1]!sE$FCS5Ag02FgS5B!s;'GRS5Cg02H1S5DQ5Dg02HQS5Eg02I1S5FQ!sQ&Q5CQ!sG$Q!sB%US5G!~-%J@S5HQ1]Q!s+$g02JcS5I!tz$!xi$Jg02KFS5K!vM$7O2S5LO3S5MQ!s9%!$I}2!s/%zO1S5NO1S5O!vL%P!#7A$S5QO2O3g02KiS5RQ!tI-Q5J!sy'MO2S5SO3S5T!s9&!}M$5UO3S5VO4g02LPS5WO7Q!uY9Q!uT$!s~'V!sk'=O2S5XO3Q5RQ5MO4Q5WO7O7g02M0!sm,EO2S5Yg02MRf0f2Q3{!$%-&2NDf0f2O2Q3zO3dg02O0!tl%f1O3O4S5Zi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!z\$<!sr$!#In&!#n5$!w7$[Q5Q!#n~%Df0!v>&\!v3&]!#:0'5!uY%Q5[O2O!$O3$<f!#nM$O1i2=7__arith!tI$=i2>5cstr0!s5$>i2?4cstr!s4$?i2@3HB!sA%@i2A4dHa!s4%Ai2B4dHl!s4%BQ2OQ!#<V-!#40$^!#<R%e!|G'LfoO1O2g02OOS5_!s4$6!#LR3pQ4g!#=W,Q1?Q4m!sq'!#x#,!#oY%KQ4EO3Q28Q4g!y'$PV!#ov%F!#ov+p!z5%`!#ov'!$@M51faQ!#N:42`!#?,$5a!tW$j!$N:/!#;3$Q!#>r75`O2O1S5bO2S5c!#>r-4nQ5b!#>g&5d!#6$Ac!sY$!#=x/5bO1S5eO2!#6@b!#9G&Q5bQ5e!#5d%!t#$!#:^$!s=$!#;$-4|O<f4O4Q5d!#:f%4}Q4~f6!#:&'52Q53Q56f:O4!s0$!#650s!wO%fO2S5g!#65/g!#65$:Q5;p-0!uG1OQ5<g02Q_g02RKS5h!#4S$S4S5iQ1]Q3aO2Q!s<$Q!s7&!$1Y%2!s6'IO2O3O3g02S!|9$RQ5<O1O3S5jQ!#6{+TIS5k!sl$!s+%>Q1]f4O2f2g02TgS5l!~|$O4f1!sC&3O2O4S5mQ!#7I+UES5n!#4>8!#4U?!#6m$!$\+%2S5og02UiS5p!sA'5O2S5q!#4_%S5rQ22Q5DO1Q!t=X!#6l'q!#5a%!t3%A!tN+s!t8+t!t8,A!t8_oO3S5uQ!#8@2sQ5SO3Q5UO3!tA&g02VPS5v!s|7f6O6S5wO7O8O8Q5YQ5Z!#6e$!#6Y$!#6P$!#6H$i2C4__x!}]%Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__p!#7$$F!z>3!{s$f1f3O3S5x!}|%f1!y/$3O2S5y!#4r'f!s8&z!#7M%4Q1MO2Q2?O2O2f6O2!$_i112<!s+$C!s+$D!s+$E!s+$Ff0!#35+!$$G$!$Mh,!#}3%!#4}$2H!sB+fOfdO7!#8%$!#7x$!#7p$!#7i$!#7a$!#7Y+!#5&$5^!#5&/!#7T,p!|P%_!s/$6!sX-c!sX1O;!$f\$!#7;%FQ3KQ5`O3!$fj7Q49!$'e,N!$,U$5{!s:-b!$'n$5|Q4=O2S5}O2!sD$!$%j$>O2S5~Q4<O2Q49Q5{Q5}Q4w!s2$|Q4!#CZ&1bO2Q4CO4!t@%!sX$!$&U&>Q3qQ4DO4S60Q3q!$&S$2W!$&5%2dQ1Og02X7S61g02Y;S62Q46Q!$-=4O4Q1OQ61Q62!$-X3!sQ6RQ61!#ad$S6!s'$4eQ64g02Z?Q2dp+01!v^$HQ3JQ58!#:J'63f3f0f<Q3{O<!$RB$!sM&!sU'KQ58!#55%[J!#;D%I!s'$!sB$ff<O6!$Rc$!s;&H!sC-O3O3!s8&J!$5A+tO!ty$Q1>!vo$>f0!#8d%>f0!sT&K!sT,u!sT%O3Q2e!t4&M!$@UB!$J?&|O2S65!$HN,p+01EO2S66!$@8+39!$@8$67!sL/IO2S68!$@d23:!ss2AO2!sD-;!$I<&69!sK/JO2S6:!$A^9~!tL&;!sV,C!s{0?!sG&<O4S6=!sL,GO2S6>!tp4A!sU&?!uz&~O2S6@!sG-!$Cg$S6AO4S6B!t}%C!$CTA3f!s[&D!tN,D!tt01!sG&E!uo/HO2S6F!ss43!vc2@!sp04!vc+GO4S6HQ!$Mw;z!tB&I!sq,B!sq/2{!sG&JO4S6K!sL,FO2S6L!sv4w!sU&M!vY&}O2S6NQ3gO4S6O!$MP,!$M1+f1!$It&Q2fQ!$Y}5!$YY7!$Z44!s2'26!#\U+S6PO!#\h1S6Q!s95RQ!$Yi$6RO2O3S6Sg02\TS6Tg02]@S6U!$YL,zO1S6V!$YL+!sv$!$Yo,!$Z2,!tL$!sA'oQ27!$Y_%27!t5%WO4S6XQ2rQ1n!vc&!y^/!x#5!wn'!#op$!$pP$6YO2S6ZQ6JO4Q6LQ!w,0!sN%!#Og12]O1S6[!uu,\O2S6]!wW5O7Q3OQ!$Pg'6SO2S6^O2S6_!$Pj$Q!$Pe$3GO2Q6^O3dQ!$PP&Q3WQ6S!$PK&S6`!sp$!$P63!ut$O4O2S6a!$P6&Q3\!sa%6a!sa$bg02]lS6c!uo$;!$L%%!vP+!s+;3gQ6N!|5%6LQ6MO4Q6:Q6KO4S6d!{/,KO2S6eQ6HO4S6f!}{B!#5`&66Q67O4Q68Q69O4S6g!wp4!#4;%f0O2S6hQ6<O4Q6>Q!#35$!wd&!w:-2!$fP,!#AI$5g02_6S6iQ6UQ1qQ!$Rd'6W!#:C$jQ6YQ!$MY$6j!xX'DQ3m!yv%2Q6Yg02_^S6k!$MI%6WO3S6lQ!$MG&!sN$6S6mO5Q4h!yn,1DQ6\Q2r!$N<$;Q2;!u@$!yd4AQ!y\/nO2S6oO3i2G1b!u9$GQ3O!tm$oO2!$Q\%6]Q3hO3S6pg02`hS6q!t9+6!t6%Q6pQ6oQ1;e!#:O-N!vv'!wi-!w<86Z!w22S6r!w5>!#3z3!$~q-A!#3qA!s%2!$v:$!v'%s!#3k2!s?'t!s95u!#4+&u!~u%vg02b3S6w!#3|,4O1!#3^,t!#3^+12!$fg$6xQ1!%4-:!u>%7O1S6y!tb7zQ2kQ6xQ6z!tO%{O2S6|!#4F/!v~&!|G&!x@$S6}!|E$Q23Q6rO4S6~!#3z<!#7u/!$k'4eO1S70O1S7!tm4!tw-72O2S73!|C7S74!#4Z0vO2S75!#3Z%!#4W&6]O2Q75!#4W3v!$]|-!#4T5|!#4T&76!#4T/vO1Q76!#\V$b_S77!#4K8!vU,pO2!vR0!$Z^,6]Q3^Q6x!s2${!~A$78!~~9!t4,!w9&!sOB74O2Q!#6>R6AQ6@!#5E%>Q6?O4Q6eQ6=O4S79Q6hQ6g!$]YC!#7#9!}m4D!}m$EO4Q6FQ6G!}m$7:!v=&!uS-3!#5|4!#35$f0O5g02ckS7!uZ=79Q6}!u,+7:O4S7<p,1Ff0!t0>7Q78Q73g02e5S7=Q6\Q72!|<${!#L<%!zU%>O5O4O5f7!%6A%2Q28g02f>Q1!$Jv&!$NG'!$N1'!$Ms'!$M['!$ME'!$M,'!$Lm&Q!$LP+!$L8&!$Kx'!$K`'!$KH'!$K0'!$Jp'!$JX+!$J@'!$J$&!$Ih'!$IP+!$I8'!$Hx&!$H`'!$HH'!$H0'!$Gp'!$GX'4a!$0M2!s$QQ4fO3O4e!%9a%2Q!%3`$O4S7?eQ7?g02f[S7@Q1Jg02g`S7AQ6oQ1qp+01Kp+0!#M},Hp+01Gp+01Fp+01Ep+01@f~f}f|f{fz!$yU:p,1F!y,&!%5+1f3OQp+01OQ1nQ!yX%Q!#4D,!yY-g02i0S7B!si6!t,,!u-OCp+01Bp+01A!u=Jf0f7f?fgOX!~h$!vE-L!tBE!t3I!vH>4f0ORg02j@S7CQ!%G`+!%He->!#V\&0f5!%%f$!tr,!w-$Pp+01Op+01Np+01M!u3,!$7x'kIS7D!tJ1O!}L$Ef3f2f1p!vd0Dp!viL!%#%$g02lTS7FQ6oO1S7!#L&+0!%&g-Q29Q1[Q2cf9f0!s5&jQ1J!s5-WQ1Jf0O2S7H!s6$!{D$0!#30$mZS7Ip,1vg02neS7!$Y{'S7K!%BA'0!#ZU7O2!s$'S7LpB0123i2H3x1!#_6$Hi2I3x1!#4~$Ii2J3x1!#_4$J!%-#$!w1$f1O3f0!w_07L!wb,6!wb3R!wgAQ7Ef4f3f2p!{,5!wGL!%'H%7!#P<5!w81:f1!w8/!s5,!w8$!vc$M!w8,1Q28Q!vt-1!vt@!vB,Wf!%0>%!v0$8!v03Tp+01Sp!v:;Q7Ef6f5f4p!~A?!v:H!v653!v69=f4!v6/!s5,!v6$4O2S7N!v6,4!v624!v6A!t4+>f5!t4/!s5,k!t&,5!t&25!t&>!w8,[f;!zT%!t6$@f7!t6/Af8!uD/8O2S7O!t@,8!t@,l!u$-!sa$Bf9!sa/9O2S7P!sa,9!t{29!t{<!ty,_f?!ty%!t/$Df;!t//<O2S7Q!t/,<!t/2<!t/=!sj+=O2S7R!sj,=!sj2=!sj:!tq,cfC!tq%!sv$?O2S7S!sv,@!sv2@!sv;4h!#B<%!{c/bp+01ap+01`!v+$p+01^p+01]p+01\Q7!%B`%p+01Wp+01Vp+01Up!|FEp!#8C0p!#:P:!{{5A!#Wp,10!u~,gf0O3i2K3ms'pB012KQ42Q43g02ooS7TQ1JQ2cfKfB!$lX%Og031:S7UQ45!#gsBQ42O5Q1RQ7UO1O3S7Vf:f6!#jx%4<Q5~O2!#if+5~Q3qQ60O4Q3qO4g032=!#TL%cQ7VO3eS7WO9g033@S7XQ1J!te,7VO5g034ES7Y!u%&LfC!$wG-!vr$!$wJ/7ZfWf;f7!#ws$Q1]!#vm&!#vh&Q5?!#v-+35VS7[!#sF8!#st\TQ!$'i'!s7%!$-$'dO2S7\O3S7]!#st%!swH!sf+hO2S7^O3S7_!t,$T!$+p,36:!sp7O5S7`O7!#t[@Q1]Q29!$%D+5\!$sv'5[!u,&a!$'l+[!tX&bQ5\!}z$4<!$'t3!#rf,?!t&,50Q2!so&2b!$;[$7c!sg&eS7d!tT0!$zj%pQ7Z!#R~$eO2!se%!sZ,g036^S7fQ2cQ1NQ7eO3eO:!#Kj%!yB$7Z!z5$7jS7g!y\&MfD!$&c6Qf<!#~B8!#}>+Q!#|\+!#{@;!#{bD!#zr+!z;o!#z{7LO3Q7\!#z{'Q5wO7Q7`!#z`F!#zX$!#zP$!#zH$!#z@$S7h!v?4xQ5y!xT-!#yy+27O2!yW$!#yy$!y@'!#y~IS7i!#z%$2b!#xD,S7j!#y|=mp+01C!#z#/!z?-2`!yX&j!t[&S7keQ!s&$!yZ%!sm&Q2HO3S7leO9!#8}%!yI7O4S7mg0395S7n!#uq%ifNfEfPg03:?S7oQ2cQ2dfNfE!|s%g03;JS7pQ2!%Zv$N!#u3$Af0Q1bO2O2O1Q29Q!sG+2a!sG,2!sG'4<!},$!zk$g03;cS7qQ28!$8n$7r!$-X&!%Yk&?!~+&!s1%>O2S7s!wK/S7tg03<TQ1FQ1GO2S7u!%Zr&F!s^+!s?%v!s?'H!x61S7w!sN'FO2S7xQ4<g03=<!sz%f1O3pB0000i2L2Ha!y`$LS7yQ!sP$!sa'!s{/!sF$zg03=`S7{!uT,|!v:$;!vl$=Q2?O3S7}O1!s9'8Q1Dg03>AS7~Q2=g03>^S80!sf+81O2!uz$!%bC&S82g03?;S83!sK,4!u]&!s4%5!wX$s!s:$>!%&G%!sc'6g03?bS87!sc,8!sO$!tj$!#~{$!s4%>!vi&>!$&q%!sh'9g03@IS8:!sh,;Q7}!uG&81!uZ$!sS'<g03@oS8=!sS,>!sS,2>Q28!sS,?Q3qg03AUS8@!sV,AeS8BQ8Ap-0!}~-!#;l2!$3K,2O2f1Q!$3F'!#5WB!#5&:!$/x84O6S8C!s[:g03BaS8D!t6P!#5{>7]Q5RQ5o!#<lHog03CES8EQ7_!#<X'O6S8F!uD;5O6O7O7!#8-B8F!#7&%!#7$KFi2M4__p!#RC$M!x&029f!$,{&1?Q7af!{I$Af1Q7bO2O2g03ClS8G!y,%f3!#HE&!#40%DQ1Df1!$C/$8HQ1dO2f!sH$Af2Q1DQ8HQ1h!#K#%!sk'!#7n0!#7h0F!s+$Mf0Q4<Q!#5?-<!s{%<!#5?'f<p,2SPf;O5!#7T$!#5P2;!sX%;!#5P0ei2N2H!sY%Ni2O2H4!s2$Oi2P2H3!s2$Pi2Q2H2!s2$Qi2R2H!#?x$Ri2S2H!$D%$Si2T8__sat14!st%Ti2U!s8'6!s8$Ui2V!s8'!#9I$V!#9I$!#4|$!wT$4Q1]g03DIS8IQ2df0O2Q8IQ2cf1!vC04eg03EO!#8`$O2eS8Jf=O6O6!$/~+ifEO3g03FTS8K!#ID%jfOfFfPf:!$/n-jfF!#N>%SQ1JfG!#LJ1G!$4m8!#J@'m!#LM2ip+01hp+01gp+01fp+01ep+01!te$cQ7E!%e;$p!#Le0p+01[p+01Zp+01Yp+01Xp!#LpX!#LM4H!#UJ-f6!ua&I!ua2J!ua8g03G^S8LQ11f0O1Q11f1O!%<J'1f2O1f1!#]N$!%>J$cf3!$M-$cf3f1O2O3S8M!{S&!sI+2!|i$!s/$0!#tP$!ss$3O1!sA$!#6w'NQ8M!sB&4O1!t$$!sB&g03H<f2!tJ%f0n20010!s#$12!s-%0i2W2b!~F%Wi2X2b!#]b$X!s+$6S8OQ!uM48N!yw$W!s+$X!s+$6S8Pf0Q1:Q6oQ7!#zI$]Q6nO!$GF&!%Jj$!#zZ$!s1$7GO2O3dO4i2Y1H!{L$YQ!#zR%oQ7G!zW$H`S8Q!s9&1;!yg+22!yg3np+01mp+01lp+01kp+01jp!z$+Q7E!%jY$p+01cp!#SgDp!z$T!yg%!#oc,!%V$,O!#ap$Gg03I<S8R!#fY3p+01JO4Q1X!z,%!yr-!#}M+22!uiP1x!ui~!ui-Q6o!uj5!$3DB!s;4!$XF$O1S8S!s,%TO1S8U!#zT38!$2K$gQ8V!|D%WQ6TQ!$2r/`!#}t-!si$!$2o+!$32'6!se&X!$2m&?!$2m&?!s?%YO4S8Z!#}M5!#wH=!$/-'RO2!$8b1bO2S8[!s;2jO2S8\!sf6Z!sf&S8]!sV/nO2S8^!tD8Q1xO2S8_!s]&`!$/W%PO2S8a!t06V!t0+bO4O4Q6}!uIB`!sW+c!s;,hO2!sQ6X!sQ+d!u4/lO2S8e!t/<\!s\+f!u3&N!t+8T!sN+g!$1t$!%eGFp+01a!s_+h!s;,i!t28Y!sQ+iO4S8j!s@,mO2S8k!t2<!%jv&S8l!u;&OO2S8m!sQ6U!sQ+nO4O4S8oQ!%eQ?p+01_!sZ+pQ8_!sG6W!sG+q!wA/kO2S8r!s}<[!s\+s!s;,cO2S8t!sT6S!sT+uO4!$:}@!~?'2\O1S8vO1S8wO1S8x!~0+2S8y!#616!$,V/8WO2S8zO!$,V1oO2Q8z!$,V28W!$,V@!~3$O4O2S8{O!$,V,!s^$8{O3d!$'dS8uQ8t!~:%8rQ8sO4S8|!vO,oO2S8!|n2tQ6h!vd&~!y@&QO2S90Q8q!}G'8o!{CD!#3Y%S91Q8\Q8]O4S92Q!#3&9p+01^!x''93Q8aQ!~\%S9!$+t38cQ8_Q!}w$!}j+!}O'p+01dO2S95Q8gO4S96!sk%7!xw&!x@-N!$,:6!$<3$x!$<3+8YO3S98O3S99!s?$lQ1;Q99!$;H+1w!$f<$9:O2S9;!sK9!%c6%xO!$VE&Q9;Q6kQ1xQ2o!t3$Q3n!sq'O6Q!%Vs%!$<W%O1S9<Q9:Q1wg03JLS9=Q1wO1O6O6!$=%&g03JmS9>g03L5S9?g03LZS9@Q2o!#9>%1}!%wf&}O2O3S9AO2S9B!$=Q1~!#>P&S9C!$>'/!u[%D!sS+Q9>f0Q!sf%!s[+!$>]22?!sH$O2Q9C!$={%1~O2!v739DO2S9E!sR&S9FQ3n!sb+!$>-&9F!t7$e!tM+Q9D!tN,eQ!uj$MBS9GO6!x8&9?!x8,9AO3O3S9HQ6kQ9?Q2o!s9%!t,+HQ1~!$?51!{H88|Q!|A+8`Q!{~+S9I!|%/!z2@!#?kE!s+2!s%8|!#?e,9J!#?x39K!s95L!#@3%9L!xs%M!#@3/!%~E-!sd$!#@-+!#?m%!sA%J!sA&9AO4S9N!#?r5!v'%!vD&jQ!#:79!x|%!~T%OQ8mQ!#9h$O4S9P!vc'S9Q!#7k7AQ!#7S/9R!~97!#7S/9MO2S9S!#7S18yO2Q9S!#7S29M!#7S@!ul$O4O2S9T!#7S-!s^$9T!#7SWgQ9!$JX%8eQ8f!#;n,20O2S9U!z5,!#7?$RO2S9VQ8d!vR%W!w:,!#6j-8~!#6O+!#7^D!#8}19X!{U-p!{U/Y!#7@3hQ8_Q8iO4!x^,!#?T&p+01eO2S9Z!xR$S9[!#=6,!x&-O!#7=5!}Q$f0O5!}O/!y+&!xe7Q6SQ!$S61!ye%!s2&!#9I66Z!#9I'!#9'$!$Rx>8wO1S9\!|d,]O2S9^!z?8!$Rb19R!$Rb'6`Q6b!y;B!xA;9O!#;j-_O4S9`!uX-!wa76h!wa+!wC1^!wC@!$PN$!$Ob69]!$ObG!vF/aO2S9b!#8|'!#8`$9b!$O]'9^!$O]$9cQ6q!t/+!#7I'cQ9b!#7I2!&-x&!uvEZ!uv2S9d!uy>!$OXn!sG,A!&6S$9eO1S9f!#7E2!s$5S9g!s95h!#7j&h!#7j$iQ!$Oj<!sf$!#7l%!$Ob5!uB-6!tg$jO1S9kO1S9l!tC1m!$Oc%9m!tC%nO2S9o!#8H6W!#8&%9bO2S9pQ9_!#;X%dO4S9qp!$A>1!z3-S9r!#7W0iO2S9s!#7W19^O2Q9s!#7W3i!#7WAo!#7W't!#7W/iO1Q9tO3dQ!$NW:!uI,cO2!uF0!uC$!zz,!$NW&9n!#?S$u!|i9!t4,!v,&!sOB9r!$NWU8nQ9Z!#7r%kQ8l!#9D-1O!#Pj&!#9A'SO2S9v!|1$O4S9wQ6h!ut'!#8P,9O!#8P-x!#9DC!#:n2!#:a+cQ!#:W'!}c391!}c$]O4!#5G,3!#9>+fO2!#:l'S9y!}{'!vb,P!#9;6cQ9bf0O5Q!$Oa=9wQ9pQ!uN'!t%'!#^y,!t$57Q9uQ73Q7=Q9]!$OY%9nQ!$ON&Q7@Q1JQ7AQ9b!#^]$20p+01op!#^g>!#h@,p!#^^'Q1xp+01_Q1~p!#^ZT!$HK,g03NHS9z!$'y,OOQ!#6K$9rQ7BQ28Q!sE1!se,!u=K!&Mf$p!uCxf5f4f?f2!$Ks'!tc+1!thE!#lA2p+01b!t]&`!t]&!#b[Q!vz-!vV1Pf0ORQ!$LAN!u@+6p+025!w[$p+023p+022!uY,!#<W%7D!t?0!#MU${!$L;+!#eR2p+01g!uc&e!uc&!#eYP!#n]&FQ9bO1S9|!|&+!$LS9Uf0O3S9}Q!$B3'!s8&~Q29Q!$LO2Q7IQ9zQ7JQ9zO1O2S:0!$LC/!s=$!$E<6O2S:!#m7$!$L;%!s+$I!s+$!$L,+26!$L,5:!#ov'!$L,+!wN+7!wSAQ9{!$L,+!#ie:p+01f!w4&!{o3p!w9@!w4&!w+-!$LG9Vf1O3S:!$F9,!s8&!sJ$!$LC3!vt-1!vt?!vW,<!$LB7!vE+9p+028!vO<Q9{!$LB+!#367!vE&h!vE&!}\8p!vO;!vE5!$LV9Yf4O3S:4!vE,!s8&!$-Y$!$LR2!vE-4!vE@!t/+Zf5O3S:6!t/,!s8&7!s8$!$LW2!t/-5!t/=!wL,@!$LV/\f7O3S:8!t;,]f8O3S:9!uD$!$LR2!t;-8!t;>!ss+^f9O3S::!ss$!$Ld2!ss-9!ss;!u-,D!$Lc/`f;O3S:;!t#$!$L\2!t#-<!t#<29Q!$LQ3!s_-=!s_9!t^,H!$LP%!$LF3!sk-@!sk:!$LE-!{f+Gp+02Fp+02E!uf$p+02Cp+02Bp+02AQ9{!$LE'2<p+02;p+02:p!|I+!{f%26!{f%!#8C8p!#:v:!{f5!$LA92Lf0!#N=%!$L:%Q!$L5'g!$JN+f:f6Q7WO9S:<Q!$Jl$!sD-O5S:=Q!$Jj'h!$Jj327!$Jj/:>fTf;f7Q!$En::>O1O1S:?O!$En3!$?5&NQ:?!$Ei3:>O4Q!$Ed'i!$Ed8N!$Ed&Q7hQ7if0Q!$A,>p!#y:&h!$A01!$@m'leO9Q7m!tF,jfE!tF7Uf=!tFRTp+01i!tF@!zX%E!$Ay8:@Q!$At&2OfkfFfUQ!$Ao'kfFQ8Jf>O6S:A!$09,2OfFO3Q!$04&2PflfGfUf;!$04,2PfG!$04-H!|82H!|87!z2,S!|;3Op+02Np+02M!zR$p+02Kp+02!sU$IQ9{!&nJ$p!|X6p+02@!|;&>!|;&!|_8p!#:&:!|;5I!#8{-f7!u\&J!u\2K!u\88OQ!$,7&9bQ9|!$,7%9!%,~%!$,7'!#X4$!s1%|!$,7%!$,2/!sd$O3Q!$,,$9bQ1!$,,,X!va3Tp+02Sp+02Rp+02!}+$Pp!vz+Q9{!&o5$p+02Ip+02Hp!#4T0!va&C!va&!vv%p+02?p+02>p+02=p!vz;!$,%3!#p\-!#Z|&8R!#G63U!$+x':0!vd-!#Zm,X!u\P1v!u\~!u\&Q9b!u]5!#l/B3Q8TO1S:B!#Z\3:C!#Z\%:CO2O3S:D!$+U3L!#Z_-!si$2O3Q8XQ8YO4S:E!$+%X28!#k1%!s8,HO2S:F!s;2PO2S:G!sf6@!#kq&:H!sV/TO2S:I!#U,&`Q90!sb6<!sb+JO4O4Q9p!t{BF!t{4!$&R72>!t#+K!sS/RO2S:!%>v&!#mq$!sb5:!sb+M!#VK%:N!$'9I2G!tn4O!tn8?!t2+OO4S:P!s@,SO2S:Q!t/<C!s_+RQ!$/N62;!sG+S!u2%T!$'+@Q1vO2S:U!s[&VQ:U!s|6=!s|+W!uS/QO2S:X!t{<A!s\+Y!s;,IO2S:Z!sT69!sT+[O4S:\!wC']p,!',$=8vO1S:^O1S:_!|^+2S:`!#436!#a}/:DO2S:!%>7&!#a}'bO2Q:a!#a}2:D!#a}@!}5$O4O2S:bO!#a},!s^$:b!#rVV:[Q:!#`8%:XQ:Y!w?/UO2S:c!sO&8`Q9VQ:W!vM%d!|T,:PQ!ya+!#m1$!y''eO4S:!%?VB!~b':GQ:HO4S:gQ!~0+!x,5D!{a'90Q!~,%S:h!#k73~Q:UQ!}K$:L!sq<B!xx+i!s;,JO2S:jQ:MO4S:kO!#nh+!xY-!#nh7!$'D$vQ98O3S:lQ1v!$&i%:l!$'6,u!$$Y$:mO2S:n!sK9!$'6%vO!$'6':nQ6kQ1v!$'6/u!$'639<Q:mQ1uQ9=Q1u!$'%'!#:},!{L&!zu7!#tf5!#4?-!~?5:VQ6Z!x~$!yO$\O!&s9>!|D,S:oO2S:p!|G8!#t^1:`!#t^I!y{/!x}5:VQ6h!x}+!xD1p!xDA!#t-;:o!#t-E!uq%^O1S:q!uv,rO2S:s!#t61:s!#t6':p!#t6$:tQ6q!t7+!#t6&:tQ:s!#t62Y!u~LZ!u~2S:u!v%>!#t6o!sA'9eO1S:v!#@'2!s$5S:w!s95x!#@P&x!#@P$y!#t-=!sf$!#t-6!tY+!#sn0:!%DS&:!%DS$:{O2S:!%DS6:!%@|&:sO2S:}Q:e!#k}$:uO4S:!%@@%!#sn8;0!#8o0yO2S;1!#8o1:pO2Q;1!#8o3y!#8oA!%CL';2!#8o/yO1Q;2!#sn>!uI,tO2!uF0p!#sn+:p!#sn+:!%CG$;!u\8!#sn-!v,&!sOB;0!#snU:MQ:j!#96%LQ:i!#:\-VO!#sn,9v!{_$O4S;4!#sd+!#9b-!#sd$!#9J%;5!#sdC!#;|2!#;o'!sH+!tX+E!#:S'!#</&!}Q:OO4!#<:+:R!sh,KO2!#<D%O4S;6!wZ&!vp-!#s|6:tQ:s!#s|B;4Q:}Q!uf'!t%'!#s|A;3!#s|%:o!#s|%:{!#s|5:s!#Ma%Up!#MfC!#T+$p!#M]'Q1v!#MV%D!#MV%!#T1,p!#M[E!#sz0OgS;7!#Os,!#sz%YQ;0!#sz%!sE1!se,!u;K!#sz'!uAtf4f3f?f1!#sx'!ta+Vp!tfD!#X%,p+02H!t[,E!t[&!#X-2p!t`A!#sv-!vR0!#svT!u>+[p+02Zp+02Yp+02Xp+02Wp!uW+!#sv+!t?/O2O2S;8!#sv'!#TK-p+02M!ua,J!ua&!#TP2p!#[&:p+02?!#st+:sO1S;9!{z+!#st3!#sh$!#s\<;7Q7JQ;7O1O2S;:!#s\0;7!#s\;;;!#s\D[!#s\5;;Q!#s\3!w4+\p!w9@Q;8!#s\'!#XD6!vr&K!vr&!#XI7p!vw;!vr&!vj-!#sZ3!#sN$!#sB9!vZ-1!vZ?!v=,a!#sB7!v'+^p+02]p!v5;Q;8!#sB'!|n4!v',M!v'&!||3p!v5@!v'5!#s@3!#s4$!#s$9!v'-4!v'@29Q!#rt$!#rh9!so-5!so=!vr,e!#rh%!#r\$!#rP9!s{-8!s{>29Q!#rD9!sg-9!sg;!tb,i!#rD%!#r89!ss-<!ss<!#r86!s_-=!s_9!tR,m!#r8:!sk-@!sk:!#r8-!z\+lp+02kp+02j!uZ$p+02hp+02gp+02fQ;8!#r8+ap+02`p+02_p+02^!z\,[!z\&!#6[7p!#94:!z\5!#r6931!#r63:<Q!#q\A\!#q\/;<!#q\A;<O1O1S;=O!#q\=;=!#q\3;<!#q\ET!#q\R!#lO$M!#q\bT!#q\R!#gB$N!tF@!#q?,34fkfFfTQ!#q'/34!#q'/35flfGfT!#q'/35!#q'5!{'-H!{'7!y#,!#6d234p+033p+032!yG$p+030p+02op+02nQ;8!#q'+!{K4!{-+c!{-&!{P3p!#7i?!{-5!#q%=!uZ-K!uZ8!#q%,:sQ;9!#q%%:rO!#q%0!#U#$!s1$;9!#q%6!sd$!#q%':sQ!#q%,3=!v_39!vu$p+037p+036!wj$!vx,Q;8!#nK+np+02mp!#3E'!v_,!$-_%2fp+02ep+0!#w+$cp+02bp!vx;!#q#M!#D?/T!#q#';:!vb-!#W^+3=!uZP21!uZ~!uZ$Q:s!u[5!$vsHAQ!$va$O1S;>!#W]3;!$\o$gQ;!$u^$;@!#q/29f!#W`-!si$!#q/-;A!#q/Y!'\A0!vT$O2S;B!s;135O2S;C!sf2Q21O2S;!&2%%;!&1'-39O2S;!&1'&!#q0:!$rz';GO4O4Q:!$ueA2k!t|333O!#o@6c!t#+!#rm-37O2S;!#U#,!#q07!$rL';J!#SW&K!#q0Jl!tn44!tn8!'[d&S;LO4S;M!sV,8O2S;N!t/<!'[p&S;O!#q08!$y#';P!u2%Q!#VJ5;D!s`6!'[E&S;R!u7/6O2S;S!t_<f!s\+T!s;,nO2S;!#qx6!$on';VO4S;W!w#'Xp!#g>9!#dF'O2S;Y!#3h6!#^k/;@O2S;ZO!#^k1sO2Q;Z!#^k2;@!#^k@!|b$!#^k$!'Yw'Q3\!s^%;[!#p\V;VQ;!#u;%;\Q;SQ8~!w2/:O2S;]!sR&!#p_$;RO4S;^!|'/;MQ!y8+!#p_$!xZ'_!#]+C!~7'!~&4p+02e!wd&O4S;`Q;F!xc<!'gD'90Q!}q%S;a!y~9!}7$;!#qg<g!|@32oO2S;bQ;JO4S;cO!#kS+!xn-!#pq<21!#pq$;dQ21!#pL%;d!$ql,0!#pq$;eO2S;f!sK9!#=-$!$VH$!#pq$;fQ6kQ21!#pq-!sq&!#pq1;eQ20Q9=Q20!#pq33=Q!{Q&!{27!#pq5!#4$-!~$86Z!y8$Q;SQ!|\'!|Y8!#k/02[O1S;gO1S;hO1S;iO1S;j!#:++kO2S;l!||8!#q91;Y!$fqO!s+/!{g%;EO4Q;]Q;^O4S;mQ:}Q;_O4S;n!up-a!#qi8!yr'!y<1l!y<A!#qi;;k!$fqG!vF/!zi$p!#qa1;p!#qa';l!#qa$;qQ6q!t/+!#qa&;qQ;p!#qa1!u^+!uvEZ!uv2S;r!uy>!$fqrA!&61$;!&^-$;!&793!s$/S;u!s95v!#A$&v!#A$$w!#q_=!sf$!$fg9!u2'9kO1S;x!t31y!#qg%;y!t3%zO2S;{!#Aa5;m!#4/$!x+$S;|Q!#6J&;rO4S;}p!#qg>~!#9z0wO2S<0!#9z1;lO2Q<0!#9z3w!#9zA{!#9z&<1!#9z/wO1Q<1!#qg>!uI,qO2!uF0p!#qg+;l!#qg+;zO3O3S<2!|O9!t4,!v,&!sOB;~!#qgU;JQ;b!#:A%IQ!#E%0;O!#qg0;H!{]$<3!#qg+!#:U-!#qg$!#:=%<!$xkD!#=/%Q;SQ;T!#4C$!sH2!#:A'!'vM'!#=7%!#qg:;LO4!#=B+;O!uB,0O2!#=L%O4S<5!wZ&!vp-!#qg6;qQ;p!#qgB<3Q;|Q!uf'!t%'!#qgA<2!#qg%;k!#qg%;z!#qg5;p!#NI%:p!#NNB!#Th%p!#NE'!#N@+i!#N@%gQ!$Oa$!#NCG!#qe0QFS<6!#PY,!#qe$3>Q;~!#qe%!sE1!se,!u9K!#qe+!u?q!#qc3!t_+;!tdE0!t^2!tY,j!tY&h!tY&!#R<G!#qa-!vN0!#qaT!u<+@p+03?p+03>p+03=p+03<!uU,!#qa+!t?/O2S<7O2S<!#qd+!#U0-p+032!ub,o!ub&m!ub&!#d-<!u{,!#qb+;pO1S<!#qb]<6Q7JQ<6O1O2S<!#qb1<6!#qb;<!#qbD3@!#qb5<!#qb5!w5+A!w:AQ<!#qb+!#Y#4!vp'30!vp&n!vp&l!vuF!vp&<!#q`Z<!#q`1!vX;!v;,F!#q`7!v%+Cp+03B!v3<Q<!#q`+!|k4!v%,2!v%%30!v%&!#\72!v37!v%5!#q^P<!#q^1!v%<!#q^B<!#q^1!so9!vp,J!#q^F<!#q^1!s{:!#q^<<!#q^1!sg7!tb,N!#q^@<!#q^1!ss8!#q^6<!#q^1!s_5!tR,R!#q^:<!#q^1!sk6!#q^-!zZ+Qp+03Pp+03O!uZ$p+03Mp+03Lp+03KQ<!#q^+3Fp+03Ep+03Dp+03C!zZ,@!zZ&>!zZ%!#6V-p!#9,:!zZ5!#q\:V!#q\T3A!#q\/<!#q\B<!#q\$<!#q\?<!#q\4<!#q\x]p+032!#q\~!#q\8^p+033!#q\KY!#q\7Y!#q\0Z!#q\6Z!#q\5<!#q\1!{%3!y#,]!{+3Yp+03Xp+03W!yG$p+03Up+03Tp+03SQ<!#q\+!{I5!{++H!{+&F!{+&!{L%p!#7c?!{+5!#qZ=<!#qZ1!uX4!#qZ,;pQ<!#qZ&;!'C,$!#qZ+!#Tx$!s1$<!#qZ7!sd$!#qZ';pQ!#qZ-b!v]3!xe$!z2$\p+03[p+03Zp!vv+Q<!#qZ+3Sp+03Rp!#3A'!v],!$+y%3K!v]&Ip+03Hp+03Gp!#3D5p+03B!#qXM!#D6/!#qX+<!#qX0!%S]&ReS<>!#CZ$g03SmS<?O2S<@Q!%Sc/@Q1BO1S<AQ!%Sk$<AO2O3S<BO2S<CO2S<!%SA+!#Yj&g03ULS<EQ<EQ<?!#W^3!s%~!s%i!+fX$S<FO1S<GO1S<H!#XR2!s$~!tI$IO2S<J!w4$S<KO2S<L!%W2/]Q<JQ!'1t%!#^F&<Ef0!sX&MO2Q<LO3i2Z1z!s]$!+?S$;Q<L!{~,@O2S<Ng03UjS<OQ<?!'/p$!sy0Q<N!xb%!sw%e!sE5g03W<S<P!s7$C!#?8%!sR/<D!s5&6ig03WbS<QQ<@!%Wh+<B!#Wb$Rg03XNS<SQ<!z@$!s>$!t^'<RQ<L!#_W2c!}Z0_p!}_@Q<@!#P#'!#5L%p!}_+!}Z,N!}Z&L!}Z&!t7$!}_B!$#m&!$S,F!#`/1!s/2A!sM-!s++!+{T'S<T!yA5!%qh4<!%qh&<!%q%$<WQ6TQ<Q!#`1,KO1S<X!#`4+<!%qk91@Q!tB$2O3Q<BO4S<Y!#zKX3C!#mC23SO2S<Z!s;2[O2S<[!#\+1_O2S<!%ql&!#pj$!t/5!$ip&S<]O4O4Q;|!t`BQ!t`0!|$$S<^!sO6I!t$+_!td/]O2S<`!sV&9!#wz83!$OF&S<a!#[x&b!#z0I3!%u&&S<!%r_+3ZO!#z353J!sQ+!%r_-3^O2S<!%r_;3N!s\+f!#}{73!$oT&S<gO4S<h!#^k7!v]&@O2S<i!sk6H!sk+j!tj/\O2S<!%r6;3L!s\+!%Y`+3TO2S<!#~753!$fz&S<nO4S<oO4S<p!w5%!%KP$!$_f7;iO1S<r!|I+2S<s!#dF6!#gJ/<WO2S<!%N%&!#gJ'pO2Q<t!#gJ2<!%p%A!|]$!#gJ$uO!#gJ,!s^$<u!#zFV<nQ<m!{?%<k!|W2`O2S<v!sO&!#e`$<j!vE%w!|?3<cQ6hQ!yf$!yY+!#en$!x{%xO!#enD!~=&S<yQ<[!w}6K!w}+zO4Q!~A+!sO5OO!#f4+<]O4S<{!zJ8<iQ!}[$!}N+!sq5MO!#472UO2S<|Q<aO4S<}O4S<~!#tA'!y#-!#fU6<RQ<L!%`Q/3cQ!z1&!yb7!$}6D!s89!#p5$jO1O1S=0!#8@3=1!s952!#8S%=2O2O3S=3!%j00=!#80+!sd$!#8K+!#8f-!t:$!'7%,!s\%o!&Fb$3S=4O4S=5!#8a/!#56:!#4s&!#w\+<K!&GR%S=6O2S=7!z++<hO4S=8Q3>Q!}}&=9!}}8AQ!}u0=:!}uD=3O2S=;!}u2<sO2Q=;!}u3=3!}uA!uq$!}u$=<!}u/!s^$=<!}uE!},8<^!v#,xO4S==O4S=>!vu:y!}]$!|N&!{}'!{$-!v2-!{$7!$&Y$<L!#Bn+=4O3O3S=?Q=6!$&?%=?!$&?2<LO2!x+&Q=6Q6kQ<LQ2o!sc$Q3n!xJ+!$%y/cQ!x5&!wn7!$%y5!ya/!x|%!up/!#q^$<j!#5?$<oO!$%yBAQ;hO1S=@O1S=A!|8,BO2S=C!yP8!$%i1=:!$%iI!wt>=7!wt0S=D!$%X8!#4v&<}!uO-!tu-!x;8!$%X;=B!$%XG!v5/EO2S=F!$%X1=F!$%X'=C!$%X$=GQ6q!t/+!#I#&=GQ=F!#I#2d!v=6!uv9Z!uv2S=H!uy>!$%Xt5N!#6P2!s$5S=I!s95J!#6u&J!#5x$K!$%R=!sf$!$%R<3Q!$%J1=L!$%J%=!%{+$=MO2S=!%zE6<w!#6k%=FO2S=OQ=!+jO%=HO4S=P!#p`$!$m:7S=Q!#6/0KO2S=R!#6/1=CO2Q=R!#6/3K!#6/A!%yT'=S!#6//KO1Q=S!$%J>!uI,GO2!uF0!uC$!zR,!$%J&=M!#4v$T!|A9!t4,!v,&!sOB=Q!$%JU<aQ<!+{l$Q<`!#Bk1aO!%h{3TO2S=U!{a$O4S=V!$%T+!su&yQ<^Q!#Ac09O!#AK&O4S=W!#BrD!#DK%=7Q<lO4Q!#D>'!sH+!tp+P!#BT'!#DV&!}a:!#DS/<!&3{+3VO2Q<!&>4%S=X!}y'!w0,Q!#4t5=GQ=F!$%bB=VQ=OQ!uf'!t%'!#^f,!t$57Q=T!$%b%=B!$%b%=M!$%b5=F!#VQ%`p!#VV5Q=6Q<Lp!#do0p+03R!#VD+O!#VD%M!#VD%Kp!#VIE!$%^0YXS=Y!#`_,P!$%^$dQ=Q!$%^%!sE1!se,!u5G!,8#$p!u;tf5f4f@!%i9,!t[+ap!t`6!vj,!#h`3!tU+P!tU&N!tU&!#hc$p!tZA!$%V-!vF0Q!$%VS!u8+fp+03ep+03dp+03cp+03b!u8%!$%R+!t;/O2S=ZO2S=[!$%R+!#ga3!u^+U!u^&S!u^&!#t#Ap+03J!$%R+=FO1S=\!{e+!%i+9V!'6Y0!s5+!$%d6=YQ7JQ=Y!#H%$]!$%d0=Y!$%d;=^!$%dDf!$%d5=^Q!$%d3!wC+gp!wH6!wC&=[!$%`+!#a,3!v~+V!v~&T!v~&!#ki,p!w';!v~&!vv-!%hv9W!'6?0!s5+!$%r3!vf-1!vf?!vI,l!$%r7!v7+ip+03hp!vA1!v7,!$%n'!#dH2!v7,X!v7&V!v7&!#dK2p!vA6!v75!%hh9Z!'6@0!s5+!$&$3!v7-4!v7@!t%+[!'650[!'65;!t%-5!t%=!w8+40!%h\/]!'640^!'64&!$&L3!t5-8!t5>!sp+_!'6C&!$&U3!sp-9!sp;!t},4!%hS/a!'68&!$&^3!s|-<!s|<!$&^6!s_-=!s_9!t[,8!$&^:!sk-@!sk:!$&^-!{F'47p+046p+045!uc$p+043!{F,!$&Z'lp+03kp+03jp+03i!{F,!%tQ%3d!{F&bp!#:,:p!|++!{F5!$&Z94<!%hH<h!%hH5!%hE%!sA-O5!$'-+i!$'-4g!$'-/=_fU!$'-?=_!#JI$`O!$'-==`!$'-3=_!$'--j!$'-8U!$'-R!#zc$X!$'-Kk!%hBi!#qO$Y!$'-J4?fl!%g}0l!%g}'!$'?,4?!$'?/4@fm!%gz34@!$'?5!{b-H!{b7!yd,C!{e3?p+04>p+04=!z+$p+04;!{e,!$';&!{~&p+042p+041!{e,n!{e&l!{e&!|,%p!#9+5p!#<G'!{e5!$';=!uT-K!uT8!$';,=FQ=!,4B$]Q=EO!$';0!#V[$!s1%\!$';6!sd$!$';'=FQ1!$';+4H!vY3D!vo$p+04Bp+04A!wd$!vY,!$'7&49p+048p!#3r'!vY+43!vY%41!vY&o!vn$p+03mp!#3y5!vr$!$'7M!#Eo/!%gj+=]!v\-!$'7%Q!$'2,[7S=aO2S=b!$'22<FO1S=c!#e{%=c!#U|$dO2S=eO2S=fQ1!#[D2!$',$=aQ<IO2S=g!s\$S=hO2S=i!$#Z1=g!$#Z7!t6$2S=jQ!sX+!$#U&=i!x@,bO2S=kQ<OQ=a!$#P6=k!sp&!sm$e!sE6!$#K$!uA%l!sP4=f!s5&6iQ<QQ=b!#cY,dO3S=mO3S=nQ<SQ=b!v>$d!$#G,=nQ=i!#]F14I!yf0E!yk7!yf'b!$#C'4:!yk2!yf,4!yf&2!yf%40!ykF!}A'!#L>&!$#CP!$#11!s853!yK&o!#\T+p!#]j2qO1S=r!s<1O1S=s!#^&&s!z#%t!$#N29eO1S=u!#^0,r!$#N;!tE$!sm$vQ=dO4S=w!$#QYi!#r@249O2S=x!s;2AO2S=y!#Z304EO2S=!,X#&!#Z6&!{,$S={!t:6m!#tp&=|O4O4Q=O!tkA47!sW+}Q!$#T7o!sG+!$r~-4CO2S>!#}:&!$#T:!${j&S>1!#Yj$!$#QI4!%pR&S>2Q=7!sG60!sG+3!td/DO2S>4!s}<4!s\+5!$#G8!${{&S>6!#\M9!wG&bO2S>!tg63n!sh+8!tg/BO2S>9!tg<2!s\+:!s;,:O2S>!yg7!$a&&S><!vu%!#m}<AQ=@O1S>=!|6+2S>>!}q5!#tD2tO2S>?O!#e;1FO2Q>?!#e;3t!#e;Aw!#e;&>@O!#e;-tO1Q>@!$#;V><Q>;!|N%>9!|A$S>A!vX,FO2S>B!sR&8`Q6hQ>8!{v7>2Q<^Q!yZ$!yM+!$#;$!xo%S>C!zsD!~#&S>D!zi91!wt+EO4Q=!,c+8p+045!sO+FQ9VQ!}x&!zA5>7Q!}B$!}5+!sq53!sq+G!s;,;O2S>HQ!}B'S>I!yN&!y#-!#q|6=nQ=if0!&o%,\VQ=iQ1~O2S>J!tJ$!#=Z/7~Q=hQ1}O2S>KO2S>!$>'2=h!#=O27~f0!&oX$2Q!sU+!#=L&>!$={+=iO2S>Mg03]]S>NQ=hg03_0S>OQ=gQ=c!'XV&!'Ce2!'CS$!'CQ'!'B&V5UQ5R!'W@%=cO2S>P!'B5G>PQ8Eg03`<!sl$!'X$$FO2Q1:O3S>Q!'BH'!'AS:Q2!,V}&=cO2Q2AQ=!+WJ$O2f0!#Jo-O3!#uG,!wQ+>M!vw/e!sE6!%q=%~!#Ug%!sM/>J!s5%g03`_!#Cu$aIS>R!xn&4S>Sg03b5!x~'!tM+>SQ>!$@o24J!|P6>AQ!}a/={!}a-!}4'!zh@!#?\<A!#?\63!#?t;71O1S>!$?y,S>!$?s4>V!s95W!#?^%>WO2O3S>Xg03c<Q>R!#?=%!#?X-!sf$!#?X+!sA0!$@C0!&rC->!$@C%O4S>!$@@<!vi2!#:I$>LO2S>Z!vt?!#|f4!#8~0[!~}7!#8~/>XO2S>\!#8~1>>O2Q>\!#8~2>X!#8~@>!$9;'>]!#8~-!s^$>]!#8~W1Q>H!#8~%0!#8~%^!#5p+GO2S>_!vX,6hQ=~!#8~7DQ<^Q!#7o0!#uG$!#7T$S>`!#8~C!#:W%S>aQ=7Q>:O4!w|,!sK+!ti+6!#7p'bQ9v!x4'!#8c7!#:e0>5!sk,<O2S>c!#:r%O4S>!&dA&!xI-!#uP6!}{$!#8H/chQ>LQ3cQ12!+7M$>eQ2fQ>e!$6e%!s/$!{l%fO2S>gO2S>h!tx$;!$SY0e0S>iQ<EQ>K!#OR$>j!sa$S>kO2S>l!#9%1>j!#9%2>if0!t;%2Q!sU+!#9%'l!#9%'!{g%mQ<OQ>K!#OO3>iQ>m!sm/e!sE6>g!sE4>h!s5&6ig03ePS>nQ>Lg03f<S>oQ>e!sd$fO3O3S>pg03fgQ>LQ>f!#5z-pQ>l!#5z2K!z}7^Q!z]/>Z!z]-!z0'!xB@!#NXT!s;'2hO1S>q!#5K4!#N>4>!#N>&>!#N>$>tg03h1S>uQ>n!#5F6r!#5a<q!sA&>fO4S>v!#5I<!v81!#5I%lO2S>w!vC?!#GQ5!v$';gO1S>xO1S>yO1S>zO!#5a,{!|>7!#5a0tO2S>|!#5a2[O2Q>|!#5a3!#GaA!up$!#5a$}!#5a/tO1Q>}!#5aW6Q>c!#5a%4!#5a%~!#31+HO2S?0!vp,6hQ>3!#5a7aQ<^!#4m19O!#4R+S?1!#5aD!#7:$S?2Q=7Q>GO4S?3!x?,=}Q=U!x4'!#5I8!#70/>F!u>,=O2S?4!#7=&?5O4S?!%yC&!x4-R!#5L6pQ>l!#5L/h]Q>lQ3cQ!#5D'!$5R,!s4,!{\$?7O2S?8O2S?9Q!#5N5ieS?:Q>k!s[,S?;O2S?<!#5H2k!#5H2?:f0!t:-2Q!sZ+!#5M&?<!#5M+lO2S?=Q>NQ>kg03jEQ>jQ<XQ>O!#6q$!#GQ~!#GQ,<IO2S?>!#GQG?>Q8EQ!#G9O<I!#G9$<I!#G99!u]J!uFMXO2!uC+!tl:!ti&X!t\44O2S??!#9y1?:Q?=!xF4e!sJ6?8!sE4?9!s5&6ig03kOS?@Q>lQ!#9y'?7O3O3S?Ag03l;Q>lQ?7!#9y,?AQ?<!#9y2L!#3=6~Q!~u/>w!~u-?1O4S?BQ23Q!|r@!#9|B!#:&3!%Bj0S?!-^F3S?D!#9j%?D!}4%EQ>uQ?@!$@1,fO1S?!+_m,!sl$!#9m8;s!sA&?7O4S?G!#9m/!uW%!v2/!#4Z1!#9s$?<O2S?H!#4e,?5O!&>,<!#9U/?I!#4G6!#9U/?EO2S?J!#9U2{O2Q?J!#9U2?E!#9U@!uX$!zS%K!#9U-!s^$?K!#9UV=|Q?!+h?$Q=z!#cS1!~h$L!y[1E!#9R6?!#Z5$GO4!w#,9O!#8[+O4S?M!#9RB!#;'$S?NQ=7Q>5O4S?O!{&,>2!#:y,!#9R8!#:y/>b!u>,>O2S?PQ>8O4S?QO4S?R!xP+!x1-S!#9R5!|~$!#9R/mES?SQ=b!#7W%TQ!#9&5nMS?UQ2gg03o4S?VQ=gQ>kO2O2S?WO2S?X!#p$C!sf$Q?Vf0Q?=!#U?%!s]+Z!#9i<!s]&Q=gf0!s]5!#9l%XO2Q?=Q??O6Q!#pa;!sq,k!tQ1S?YeQ?Y!#5$'T!s<$eQ3^Q2g!uw%oQS?Zg0409S?[g040eS?\Q=bO1Q?\Q>l!+wP%?]g041MS?^!vo'!#5?+]Q?X!#5?2!+uN&!yc5!yA2?H!yA&S?_!~1$!x_A!#5?6A!#5K6!#5Q1!#HO6!s/&9O1S?`O1S?a!#5O$!,fr,S?!,ed3S?!,aT3S?e!#6&&e!#6&$fg042US?gQ?[!#oh5!si$!#p'8!t?$!#6B8!tg$!#WQ$?h!#6?0!w+-!ve%!}'2!#6?%XO2S?i!}6+?QO!#iYA>yO1S?!%Ws'O2S?k!}<7!#6G0fO2S?l!#6G1?IO2Q?l!#6G3f!#6GAh!#6G'm!#6G/fO1Q?m!#HvW8Q?P!#Hv%B!#6G1JO2S?!sg'!#6G%:!#6G7NQ<^Q>5O4!{5,9!%Nz%fUO2!{<&O4S?o!#6NA!#7|%S?pQ=7Q>FO4Q!#7r'>D!|0$E!sp%q!$[G8!#7u0!#;v&p+04?O2S?rQ=~O4S?s!x\-!x5-T!#6K6]Q?X!#6K+Q?SQ?X!#<o%tQ!#6F2!#4/+<EQ?W!#Eo%u!s4$;!s4&v!#6R$wO2S?x!#6R1?u!#6R=!#HB$!tI%y!#52&x!#6]1?v!#6];?u!#6]+x!#6]2xO2Q?yQ<OQ?;O1O6!t<'!|7$z!s>$W!#6m<?zQ!ta0S?{eQ?{!#6m't!s<$!#6m+Q?ZQ?[Q?\Q?X!#6^$?<!#6^&|Q?^!w&'!#6Y+|Q?x!#6Y2!%V$&!yn/!y08?i!y0+!xjD!#6Vi!s8'?!-vz%S?}!#5}-~!#683@!$na4@!$^6$gQ@!#O]$@2Q!#6F:@0!#6F<~!sA0!#E}/}!#6F'@3!#6F0!vqC!#6F%xO2S@4!v|9!#E_4!#6>/@5!}/7!#6>/@2O2S@6!#6>2kO2Q@6!#6>2@2!#6>@!uX$O4O2S@7!#6>-!s^$@7!#E_W~Q?r!#6>%_!#6>1KO2S@!,3R&!#6>%G!#6>7pQ<^!#5C1!#6>'VO2!#5J%O4S@9!#6>B!#7s$S@:Q=7Q>bO4Q!#7i'>aQ?H!#7i%S@;!#6>9!#7l/>2!uE,@O2S@<Q>!yB$=!xT-!x5-U!#6>6|Q?x!#6>,<>Q?x!$4>$@>Q1!$6Y8?w!#6&$@!#t=$S@!tL$A!#6'1@?!#5A+=jQ!sF+!#5&&@A!#WO'!zf%BQ<OQ?w!$6G6@B!$6G&@A!$6G5@BQ!$6<%!sE/@>!s5&!$6<$?xQ=mO3S@CQ<SQ?x!$6-3@CQ@A!#4s2!x{'!xK/!we8@4!we+!wGD!#RdD=qO1S@D!#3z4E!#3z&E!#3z$F!$4O/!#3z/D!#3_%!$4+&@!#R'0!uHD!#3J$!wm$!uP8!#Bg5!#Bj$xO1S@HO1S@!$md'S@JO2S@K!zK7!#3Z0FO2S@L!#3Z1@5O2Q@L!#3Z3F!#3ZA!#R;'@M!#3Z/FO1Q@M!#BrW3Q@!-bU$Q?0!#3Z1LO2S@!#;<&!#3Z%5!#3Z6@:Q<^!~_2!#3Z'WO2!~f&!#dkC!#54%S@OQ=7Q=}O4Q!#5&'?!#Ky$!#5&$!#3T8!#CG2=y!#4{'!z{'!ww,V!#3D5!|@$!+|X$43AS@P!$ab1!$$E,Z!$$E%Z!yG-9!y0%QO1S@R!}u%P!%dx1!#`t,7!#`t%7Q!sS%g044RQ1]g045^S@SQ1]!#4N&!#Cl-!s2,f0!#4e%TQ!#s}$7~Q<EQ@T!$&3$1}O2!#b&$<XO2S@U!t`$!s7%EQ?:Q@UQ!#`0'!s>$!sG,=c!v2&Z!+9Z$]Q2<!#f#%!/6O'@VO2i2[1r!sO$[!,nO,[S@W!,bP,46;Q4dQ2?Q@WO3!,bU$Q=a!$P=&rQ7tQ7uQ7wQ7yQ7zQ!+`@?!+K9R!#d2EJ!,V$&@X!sVBJQ8E!#db%!wz$!#fR&S@Y!+If'@Y!+IJB!vm$!xu&f0O2S@Z!+U3$!xv%S@[!sE,1O2S@\!+IA$!sE%!+HA-f0Q=a!,TF$!#eh'T!s+$U!s+$!+F#%O4!#3i%@WQ=aO1!wI$Q!+JX&!sB'S!,ug$S@]!sF%2;Q1]!+@c$S@^!+@f%@_!s>&1f0O3S@`!sd,2!t{%a!sd$S@b!+Ap%@!-Yb%!+A9$S@c!+A<&47E!t@%f1!+A:6!vJ$!,w6&@d!t}&@_!up$8!+@o%@ef0Q@@Q2<Q=aQ@VO2S@f!$fW$;!sU$@Q@f!$N_%]Q@f!sl$!$QD&U!#5tEFQ=!,Ix$!#5l+MO2S@g!#6%1QO2S@!$xX&!#6%%D!#6%6!#5B'>!-uv$S@iQ<^Q?2!st/OO2S@j!sR&!#6G'\O2Q=}!#6GG>!#R8%@kQ=7Q?N!t'/PO2S@l!sX3!#8S%S@mQ?HQ>2!#6e9!#<2$1pQ1:!yC%nO2S@oQ>a!t1/NO2S@!'+P&@:Q>BQ>b!#7/:[!#7/,!#B0&83!x>%!#oJc!}f,!y2$!,b]'@r!#q><AQ2?!sV&s!#oS&O3!#7`+@fO2S@tQ2AQ@f!sO&uO2S@v!y~&2<Q<!+]a$S@wQ!#Dc%!s='2=O2S@xQ<M!ud'S@y!s_&<?Q!s2+!sk&EQ1F!t2$O2S@z!ss,@x!$c['!#EW$]Q@z!#8%$<?g047eS@{Q@VO1O2g048CS@|!t-$V!#s>f!vg+!#s6A!v;%}!vd,O6Q@wg048f!vA%!#8S0q!}|,~!#<W&aO2Q@}Q@t!#5O'000SA0!#9%d!#7[,!#949!#8_H!#x',!#8IF!#8,$!#7{&!#x0$!#7{1<?f:!#7{<i2\!+W6&8!s8$\!s+$?!v|$!%_w$@{Q1GO1O2Q!xd%1G!#x|l1G!#x|D7v!xa0!zq%1sQ<KO3SA1eQA1Q8Q!s;&!#7:-W!#RdE}Q>!+Gy$Q@j!#7,1SO2SA!%1&,>wQ?2!#7,?!#8,%SA3Q@oQ?pO4Q!#7n'9OQ3E!#7n%!#6qD!/%b%A4!#5{-Q4!+8S$@:!tu/RO2SA5!sh4!,a[%A6Q?HQ>a!#7%D!#49$A7O2SA8!#85$!#8$'@mQ?0!#7o%!#6u6]!#6u8<?Q2=!#6ugX!y;C85!#6\7x!#G>$@x!%ES&!#Se$!#N\%DQ1s!#6B$A9O2SA:!#Lv$1;QA:QA:O3eSA;!s8/!#R_$SA<!#Rb+X!x6=!s+$>2Q?!/4+%@l!yx2TO2SA=!sO&!yx&N!yx7!xv,tO2SA>!xq%!xd+9OQ35!xS&!yrE!+PQ%A!,eG%QA:O2SA@Q@OO4Q!{W+@iQ?H!{W'!yO5A8!{F2!t-+=y!t-&AQ?L!{W+O4SAB!yM3^!#UJA3!s565!,bB3!#SM'A!'Pb&A!'Pb$ADg049ISAEg04:5Q!+Ub%!+<s,!+Ub$Q!,U/$70O1SAF!%Ql%!s/$!sm%GO4SAH!#Uv%!u<&3TQ1;g04:gSAIg04;ESAJQ1:QA7Q9DO3O1SAK!#qE8@HO1SA!/`a+AMO2SAN!#bR5!#Uy,AOO2SAPn!#FY&20000SAQ!vj5O7SAR!#V5/ADO2SA!+=G2@KO2QA!+=G3A!'IoA!v#$O4O2SA!+=G/!s^$ATO!%Bq1!vM/QAIQ!vC,?O3O1!%Bf%@KQ3^QAF!sB$GO3SAUO3!sB-hO3!up-101SAV!up7O2SAWQAW!tN&AR!%BbU>DQ?L!}g&h!}g2UO2SA!~P'!}g&p!}g8?QA>!|`29OQ3<!|`&O4SAY!#WgB!#IK%AZQ6hQ@mO4Q!#33'@k!}T$NO4SA[!}W;!#3'0A6Q?n!#3'%SA\!#7m'!vh-_!#Wm5A:QA:!%B<<!u<;AZQA@!u'+!tr'!tE,!$v/,!tD57QAVQAQg04<2SA]QAKQ@JQAMQAOQ2rQAFQA!+hP&AM!#7{%]QAOO2O9O4O5g04=@SA^Q@f!~A$g04=`SA!#P}%!s<&3SA`Q7pQA`O1SAaO2QA_QA`QAa!#?$+Z!yEFaQ?n!yE%A5!yE2VO2SAb!sO&!yE%@!#y~7AZ!yE$!xQ09OQ2|!#8^%!#^'D!zp%SAcQA@QAAO4Q!zf+A3!yB$p!#7p<!#8H3@8!zf+!y<'!#3p+`!#>'-f0QA`!#K+&?!#B]/\!v[E?NQ@!,]K%A=!v[2XO2SA!%UX&!v[&mO!#B]>!wN&SAeQA>QA6O4Q!wD+9OQ3!#Ap$!vlF@8!so&f!{'$!'CR-4WO2SAg!sR&A?Q?H!v]$!vy8@o!wQ5@g!wQ&!vy+!#5r1@n!#97%QANQ!#8@2!wK+b!#BP5!si+9D!#9z'hQ3TQ3OQ3Tf0O2SAi!#88%Ahf0O3SAj!s3$j!w|,_!w|E@OQ@!'Fi%A!#Wb2[O2SA!+K|'!w|%i!w|@@g!w3&l!w|$!$sv/YO2SA!%qw&9OQ3B!vo$O4O4SAn!x4Cp!t#&o!{z$4!t#/ZO2SA!#VS&AeQ?H!yF$O4SA!#y$<9DO2SArQ@kO4Q!zY+AZQ@l!zY$SAs!xE3f!x48SAt!x7+e!x7/i2]2B!#Ny$]f1!wq+Q3zO3g04>@SAu!wq,^!wqF:!u}'QAb!wq%!um+!wd%!um%!wd=!}U%SAvQA>!up29OQ2x!}K&O4SAw!#8Y9l!wF$3O4Q!x:+Ac!w9$!x:$SAx!#4E6r!}/%!|z/@j!|z$SAy!w--AN!vj+d!vj/Q4z!#Xz&?Q9EO3SAzdSA{QAz!#4^%9!,;J$!w'%IQ@Sf0!|3%|O1SA}!w<$!#i/%1!#e5$6!sT/Q2?!&m7$A~O1SB0!#c2$B1g04>_SB2QB!x0+~Q3UO3SB!+}L%QB3QB1!#cB'?:SB4QA~O1f0O4QB!#d}4]!sf$Q7pQ@^O1SB5!#W`%B6!s:$`O!t8'@a!t8&7!sH'8QB7!sK$cO!t@-[!#ev%B9!#d_=!-^v&B:!t_&B6!zY$7!,,U$SB;f0!u{%f1O3SB<!,;Q,!v9$3SB=O1!#Z5/@~Q!#Ye17{!#ZG'B>!sh,@V!sh&?O!,<;&=aQ1DQ7~Q@VQ80!s\,@O2Q@fO!,<1+BA!#a''O2SBBQ@sQ@v!sC'CQ87!sC,DQ2A!t;&2!w8$!s4$@fO2Q1?!#?#&!#YK&SBEQ8:!sc,FQB?!tk&B@Q!,;_,BGQ8=!sN,H!sN,@fQ=a!sN,IQ3qQ8@!sQ,JeSBKQBJQ7|Q82Q84Q86Q88Q89Q8;Q8<Q8>Q8?Q!,;y&!#SdD!#]F8!,:c9!#ZWCpQ5U!#]8&6!,Jx+!,9u82O6SBL!#]^AFp-0QB=!,7r'f1!#]W,Ff0Q8GfBO2SBM!#U6$Q8Gei2^3H1!#UG$^i2_2H!s~%_i2`2H!#]_$`i2a2H!%CX$ai2b2H!,6A$b!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$Y!s+$!#oj4!#^a%!s+$]!sP-]!s8/!#FI%]!#7k,UO3Q!#4-;}!sF$!#3u8B0!~4&NQB2QBN!#3],zO3SBO!#3]&OQBN!~C+@<SBP!#3],OQ@dQ@eQB<QB=QA;Q!#Wm-d!#99;!s+%@kQA=!#9?$!#<3'\O2SBQ!#>?1`O2SBR!s\&!#9Y%Z!#9Y?A!+R;$SBSQA>QAe!st/^O2SBT!sR&9OQ30QA!#Ar%!#><AA!$r6%BUQA@QA!+g+-4_O2SBV!sX3!#@b%SBWQ?HQA?O!#GV9rQAc!st/]O2SB!#Ch'lQAXQA!$C}%O4SBY!#:D$P!#:D'j!#XD;!$<c13!s%1AQ!--f0SBZO!#XQ2B[!#XQ%B[O2O3SB\!%sV+!+n9-!sa$!%sQ6!tH$@!-<c,SB]Q!%sL$B]!sy%!wZ$_!#X]%!uU&!$-m8!#Zd-!$19-A!$[|$B!06Z+B!/a4'SBbO1SB!$N0'SBdO2SBe!v]5O7SBf!#X7/B!zP$g!#X71APO2QBg!#X72B\!#X7@!uY$O4O2SBh!#X7-!s^$Bh!#X72!v#&!#WZ$AP!%s^+B^O3O3SBi!u87O2SBjQBj!sn&Bf!#WWUA3QAX!}Q%BX!$n0$Bk!z],aO2SB!#fG&!}G&c!}G7BU!}6$fO4Q!|'+9OQ37!{r&SBmO4SB!#HEB!#3,%SBoQ6hQAvO4Q!~n+!sK+@l!sK&p!|z$ZO4SBq!|}<eO4Q!~d+AoQAb!~d$SBrO4SBs!#D9'!w&-k!#WqT!uP;B!#J^$!u?&BqO4SBtQ3>Q!tH%SBu!#Ww1!tJ57QBiQBeQ7=QAOQBd!|]$^!#W^%!{G%v!%s\%!$>i$9>Q1q!%Nm%6WO2SBwO2SBx!td$;Q1\Q!y9$O2SByQ1_!s4%f0QA:O4SBz!s9+Q6Y!s:&{!$?$&SB|!t3&!#i|&!%X`$BwO2O2SB}QB|Q3OQByQB!,/f%!s1$QB{O3e!#jY+3m!sY+~!-@2'!tu$C!#:X%!ti-QB~!tV$!sk&!sC3x!sC/6jQ6l!sh56j!u@%C1!t[$y!$?0/eQ!wL%Q!#3/,!wM+!&2I5!xZ/!x;%!z526Z!z5+Br!#K4,!#e{4!#4Y,C2O2SC3!xw7!&292Be!&29&SC4!&2<+ByQBy!~WL!#X-$!~W$T!~W%C!%,l,bO2SC!-UN&!~W&e!zp$C7!~Z4o!~Z$!}c09OQ2v!#=S%SC8O4SC!$HSB!#46%SC!%GM%g04@^Q!z[&O3O2SC;QAlO4QB!$+c4!,5E%C<!~q$cO4SC=O4SC>!#T?:g04A;!t+1?!#4n1BWQAgQA?O4SC@!x5-!wk-l!#305!yz$!$I0,!{[+C2!&5-%SCA!t_$!|'%!}#-!#la7B!/Ix-2SCB!{1&C!$IM'!}#%CC!}#+CCQCCO3e!#9H%C3!&5T$CDQ6q!tU'SCE!|65CD!t'&FQCC!|63f!v6&!x8;C:QA@!wh+!wF%G!|,:!w/&!vv%SCH!vy>!#@xBA!#>m6!#?,:!s2'7!$V43!s$7SC!&644C!&64&C!&64$C!&64>C!&64=!#C1-AQ!#@^+!t:/!&6C&C!&6C$CMO2SC!&6C6C7!#\V%CBO2SCOQC8!#Fd$CHO4SCP!#4-91!#D^7AQ>!&Z[3!tb,QO2SCR!{i7SCS!#B1/CKO2SCT!#B11C3O2QCTO3dSCU!#B4/C!&78'SCV!#B78C!&7;'CW!#B7-!sa$CW!sa$X!&7>;!vD,DO2SCY!vD0!#Ba,C3!#Ba+C!&7A$CZ!~S9!t7,!w'&!sOBCS!#C+$!#7SP?QA!#cp$QBV!#7S%[!#7S+cO2SC!&\b,>w!|o$O4SC]QC?!}[4>!#6E19OQ3D!#C_%SC^!#M5D!#9/$SC_QC;QAoO4Q!#8z'BSQ?HQAeO4SC`!$LO8Z!#8z1BpQAd!#CN$CaO4SCb!#6i+!vk,m!#6i6FQCC!&6|BC]QCOQ!uM=C_QA@!u<+C`O4SCcQ3>Q!tV,!#B~,!tU57QCZQCRQ7=QC2QCQ!}f$M!#B~%CQO2O5SCd!#B~'!#oQ&!#Zp$3TQ1]Q@Sf!'OV%CeQ1DQ2=Q1sO2SCf!sG/!$LR'SCgg04AXSChQCfO1SCiQ1DQCf!-$m$Cj!#gX1Ck!s71QA9!#lf'!$9gA!#Zq?!,}0$XQ5JO3SClQ5p!-y[,XO3SCm!$0IA!tS$<!v,,!ur$f0O2SCnQ4BO3!$9@'1s!-&f&!vX0A~Q!vC-!vy$!$Op'CiQ!v%3!u~6eQ@ff;!$8&'!sq'g04B5SC!,ZQ$!t20Co!t2OSCp!t5$SCqeQCqe!u_'r!s<&reQCr!$99&rQ!#uZ-h!~wFZQAd!~w&R!~w&!,Sl+4!x|$!,Sl&!~w&vO4O4QCO!{j4>!~$29OQ34!#C|'u!~tE!#qB%CvQ@oQBWO4Q!#4C'BU!~t$fO4SCw!~t<!#4C/C<QAm!#CQ%x!#B\-!#9q+!0O</!{6%p+04>fmQ>lQ?<fnfVfUf]fYfRfQO:QA9f0O!#`X$YOBi2c3sfE!s5$cOB!s-1!#`/@!#`,$n0112G01!$,,$f0!z`&!sJ%GQ@ff0O6i2d3WR!#j3$df0O1QAaQAKQ3TQ!#vO+Kf0O3SCyQ3TQCy!#vO7!#ta-!#sn7A8!#pq'!#sR/!#s6:!#s02K!$S4$!#oK?!$g=%A7O2SCz!}_%{O1SC|!#oWCCz!#j+$1SC!#p+$!{[&Cz!t20CeO1SC~!su/0Q@fQ>NQ@fg04CV!$MgI!$G0:r!#5'@@qQ5R!%@5J@sQ1!$KP$!%@,/O3O2SD!uw3!#l}%SD1O1SD!/?\$SD3QB2QD3!sP&D!#A6$SD4!#el%D4QD!#rW'4QD1!#eg%D4QB:QB;!v;%!#pS%D5QAa!#U[+9?!'%V3!#Es&!#4q,O3SD6O2SD7!&Yg'!#K\;!#9t$D8!#JC$D!#9<&GSD:!tE'D!sj,!sg+9>f0Q!t-$A:O4Q!s^,!#M822?!sM$O2QD:!#LD%D9!#LD'D9!sa$!#VE,9E!sV&SD;!,Vn%D!%A8'!tP/D;!tI,!#V@3!,W,$!tn1e!v\$!,W,8D6O3O3SD<!,W,+!s9$!tD5<!vG&=QD9!#Vt4!#5q%!#VLBA8!#VL1SD>!#z]4k!#ME;!#Lm1!#MT-3!#f+0D?!#Id3D@!#L\%D@!yA%A!&ka/!%2{-!sd$!%ci,!#gX,18!sA&D6O4SDB!%UI;BkQ!#bM-!#H{$D8O2SDC!#bX,Bm!#:+$!v#+!#LH4!$@r,DDO2SDE!#YP7!#Ku-DAO2SDF!#g$2NO2QDF!#g$2DA!#g$@!u[$O4O2SDG!#Ko-!s^$DG!$oH%!#I|CC5Q!#Y}-C?!#=#%Q=!#OI+!sP&>!yR:!#Sq,SDH!#8e'!v/-!#Wl6!zr$f0O5!#rK2f!ttEDC!tt=GQ3>Q!tU%SDI!tX<!$HcM13!s%1!{D'!+YR+SDJ!{?3!s$3SDK!{O'K!{O%LQAEg04Da!$wh5!sv$!%;i5=u!s<$AGO4SDM!{L&!u\&!$6h%!$EY&D8O3SDN!#TB9!uC-2!#q_'SDOO1SD!$KJ'SDQO2SDR!#[}5!sK/SO2SDT!#El1DU!#To7DV!{x1LO2SDW!{x2DEO2QDW!{x4L!{xBM!{x+X!{x0LO1QDX!#oz2!vU0DN!#TH%DEQ!$Hm,DE!$Hm6DY!{@9SDZQDZ!t0&DV!#p<IC[Q!#Sb-DC!#Sb%!{B$^O4SD[!#Pf;6h!#Pf/!}W:!#Rk%CaO4SD!$GB+!u=-!#RZ6!#nOA!td/!#R,$D\!#R,IDYQDUQA]QDNQDDQDQQDS!$Fy2DQ!$Fy'DS!$Fy&Q!$Ft$!#M4+!$Ft-!s<'3SD]Q7pQD]O1SD^!sL%D]QD^!#LhCCsQ!#L<-DC!#L<&=OQ!#Kg<CvQA@!#KV'!#KE9A8!#c?+!#K4-!|6-!0sJ2D]!#GL%!#B7&!#Nz-j!#NzEeQA!$;e%C6!$%?1fO2SD_!ua1oO!$%??!#Om$SD`QA>QBpO4!vJ,9OQ2{!vJ&!#O,D!&k:$SDaQA@QC<!te/eO2SD!$FT&C:Q?H!vT$!$EV:!#Oj3Ak!|K&O!$EV1!$ES&D8O3QDRQ!#4^2!wK+p!#OY4!sd&D8!#6R%c!#Mq/Dcf0O3SDd!s3$d!wh,m!whFlQB!#{c%Db!wh2iO2SD!,zZ'!wh$C<!whAk!vw&f!wh$U!st/gO2SD!$?S&9OQ39!v[$!#;l$h!wxBBQ!t#&i!{O$o!t#/hO2SD!$w#&D`Q?H!y2$O4SDk!w{6DCQBSO4Q!z:+C_QBT!z:$SDlO!$E74!wr6SDm!wu+s!wu/i2e2B!13P$e!#Q,'Dc!#Os$!#3R$!#3A+!#Xu%!|i&!#Q,$!#D7$nO3SDodSDpQDo!}9&Dn!#PS,!#QB1!sj&!#QG,@S!}j,!#LD+q!tW%@dQ@e!#_T+!se+1O3SDr!tf2!#5',s!#L;$g04ESSDtQ9?QA:!'$R7DQ2?QChQA9!tG%uO2SDv!#Mb+w!#Mb21;QDt!#}7$2Q!sP,!#MT5Ch!#TP&:O2SDxO1SDy!#M7$zQ!t#&]QA9!vL&!sd4!%-z$!t4/!%=k&DvO2QDxQ>NQA9g04FZQA9!$B<A1!%-~m!%-QIX!#Tf+!-b6B!$s,D!#cE,!sS?Cm!$v;U29Q!%/T&!$m4%!$mO'!-Q9$=O2SD{O2Q2AQD{!$v]81sfO!%/ZA!$vQ&2!%O;,Dz!xN$!#SO1!y>$!#SL&y!&8|3?V!sL$x!y5+!%Bl&DtQ9D!zZ,!#S@/?[!{n&3SD|g04Ga!{~'!t[,|QDv!%B{151!#5F<!#4E$<QB!$1|$QDe!#7@1mO2SD!-'d,DCQC:!#7@?BV!#6?%~QA>QCv!st/kO2SE!%YU,3:QBU!#7@%E1!#7@BR!t#%E2QA@QD`!t#/lO2SE!sd'DiQ?HQBoO4SE!#<=8DCQC!'NQ-4jO2SE!$vy3!#?8%SE6QC6QBSO4SE7O4SE8!#7a'D!#do+w!#V3D!#|LI!s%-!%cK%E9!#Mt,E:O!#N/2E;!s95<!#NB%E<O2O3SE=g04Hj!%T$+!'CP-!sf$!#Vm8!t<$!sA-!s\/9O!%T$&E>!#W,/!x;;E!%NK%QDvO2SE?!x5%E3QE!xq$@Q3>Q!v|%SEA!#W37!vU$DO!u_/BO2SEC!wN5!#W81E=O2SED!#N>2RO2QED!#N>2E=!#N>@!uf$O4O2SEE!#N>-!s^$EE!%GZVBSQC6!}=%E!$hN2nO2SE!+Rx,!{#&O4SEG!}@3E2QA>!vw+!s:%9OQ2z!{y$O4SEHO4SEI!|}C!$=o%EJQ6hQDaO4QD!-@h3!#CX%SEKQ?H!~x$SEL!}%<vO4Q!~]+DfQC\!~]$SEMO4SEN!|c+!x;-x!#YD6|QDv!'MR/51Q!yE&!xv7Q!$HlP!s%;!sP$!&^m+!s$9SEO!s95P!}@'P!}@%Q!$IA8!sa$!$-^8<GO1SER!sw'S!$-H%ES!sw%TO2SEU!}8&!v$&!$<-,!{x<QO2SEV!{x2ECO2QEV!{x4Q!{xBU!{x+!$+{/!s^$EWO3d!#Sb8!zG;EJQE?!z6+ELO4SEX!~~$!y?+!#T%,!y>57!#W}%E!'=p,ETO3O3!$CF%EB!$CF%ETQ!$C;$!yf6!vd7!$?l5!#5F-!#4t$!{e26Z!#9h$E5QE7O!$:]7!wl/!$?0-1!vTC!v5%!t?3h!|~+EM!t?9!|j7!'J#3!$;d'1;f0QCB!$;--1!$58$QCDQ!$:^&1;!s4$B!#?j22!u-LZ!u-2SEY!u1>QCKQ!$7&7EGQCOQE!/UJ%EYO4SEZ!sm%R!ux7SE[QCUQCVQ!$4a=EGQCY!s{0!sx%Z!vr9!sk,!tI'!sOAE[!$PCUBUQC\!#9,%!%Ya2oO2SE!#_V0Cv!vs%]!'DQ2EJQA>!#8619OQ2~!#Cw%SE!$4:D!#:^%SE_QE?QE6O4QE!+[X3BT!sK&`Q?H!{|$SEa!$$U:!#:e0DiQCt!#C`%bO4SEcO4SEd!wM5y!{A6!zV$!$4NBE]!yM$!ua&!t%'!#3o,!t$5!$3y&!$3]%3~!#yr'Q!$ll'B6QB8QB5!#6M%@S!-m'&UO!#z/'9!-k|8!t2%!s+$4SEe!sz&B8!$l//Ef!#zZ'HO!-tW$YO!%TN&3UQD1O3SEgQ8Q!s7&3TQ!$0q,f0!$0c/!#bU-SEh!$0fEEiQDu!#SQ/!#`X/!t9%Ck!sK,!$5B^g04IVSEj!sz$lO2!$5A,UQ!s=&m!#En$!$5FOChQCnO1!#UT+4!,bI%!$5NBDq!vA7!uc$eQ@ff:O6QD1!$/T+!t>'p!sI$SEkeQEk!$4;,!s<%leQEl!$4;754!~uFoQC!-K@%E3!~u150O2SE!$wg&!~u%D`!~B%n!$4;2E_QA>!~%29OQ3f!#EW'!}D$p!~xC!#4Q$SEqQ@oQDfO4Q!#4G'D~!~g$vO4SEr!~g<!#4G/EKQDb!#EF%sO4SEtO!$4A5z!#^o-!z5%p+04JfyQD8Q?<fzfbfafifef^f]O:QDu!$4A-!s-$cOBOB!$46/e!sF%!s21012eQ!#_k+UO3Q!$}w-l!#dNEv!#bZ&QCt!ww%!#bJ'!wj%B!%9W7E6QA>!#bG19OQ31!#i[%O4SEu!wd9DfQA@!#dk$!#d^'CvQ?H!#d^%SEv!#I@9<!#fD$!sY&:QBXQAlO4SEw!#?Q,D!'T\+!1_\/Q!#bK>U!#bK?Dq!vz%B:QB;QDrQ7pQDsO!$z8BB>QBAQBBQBCQBDQBEQBFQBGQBHQBIQ!$wL~!$wL_!0Ol'!#70%xQ5pQEx!$w\4!$wAHDs!$wA9Q!$w8-!s0$^!s+$_!s+$`!s+$a!s+$!$vqp!|X6!#<B%e!$=d9!sL%!$=d+f3WR!-:C$ff0O1QD^QDNQ!#nq/Nf0O3SEyQ3TQEy!#nq7!#m'-!#l87A8!|o+!#l#/!#kc:!#k]2N!$=d%!~p9!}U/!}$8A8!}$+!|o1R!|oRC{!#l<ECz!z2/z!$>]:Cg!$>U3!$<T,Eh!#lo0!#?9+f1O3SE{QD]!}k~!}k1!/:0&!/?18!s+%!}}%f!s<+?!/?@-!0Kb$!s4'SE|!~MC!~6A!0J3$zO2SE}!~10SE~!/NbB!#3O9E~!~m-!#42m!to%!%+X'SF0!t6E!#m:\E}!#C9'!%,^83O6!#nK,8CO8O8SF1!/PBIF!s+$!/@2,2;!#F{$!#t$'!s8&!#t:,!/?@+!sA%2Q2?!s<0!%vR&3O2f4O2f6!#6X'!s+5!/?v&!/?p+8GQ@uQ@ffBfJfXf^!'K?&!#70~!#70G!#761!#4x,U!#3gA!#=X@Ez!sh%!#3W8U!#3W?!#>8+E{QD^!$;S1!#Vb7!s+/EJQA@!#\@/!#6j9!#V~,SF2O4O4SF3!#@a2x!#b=s!#`n&!s$9SF4!s955!#b8%F5O2O3SF6!#b88F4!#b88!+J~&SF7!#b0%F!0@q$F8O2SF9!#YN%!us&!$;d5!ug1BaO!u,6:O2SF;!#Yj7F<!#bn/F6O2SF=!#kh2TO2QF=!#bn2F6!#bn@!u4$O4O2SF>!#bn-!s^$F>!$;$2!uZ&!$:i%T!#aj+F8O3O3SF?!#ZY8SF@QF@!sn&F<!#Z_CE]Q=!#V_$SFA!zf:_Q6h!#N1'!#Xj9A8!#pJ+bO4SF!0;{$FC!u=$!t|-!#XY6!$:MA!tg>A@!tg4!tH%!#XuEF?QF;Q7=QDSQF:!z+$8!$-%%F:O2!%%m%!~,-!wZ&!yS7!$MoB3!s8:!sP-2X!zb,!&>A4FE!s95F!||'F!|3%G!+:x;!sd$!#v3+!+:x-FD!sA-oQ1!-n;$o!/R%$3SFHO4SFI!#h+0!#5#<!#vL$!$#a'1s!/ix$FJO2SFKO2SFL!#5H3!#5%$!vy$!#iU,!{<-!}K1GO2SFM!}K2F;O2QFM!}K4G!}KBI!}K+N!}K0GO1QFN!#v58!{:&!tz-!{:7!--l%t!$Uq+FH!}p%OQFK!+9F%FO!vJ,!'<;%tO2!/VE%QFKQ6kQ1tQ2o!sc$Q3n!vp'!/27+Q!%12'!%1#0FKO4SFP!%-e,Y!s:&Q!$3T'FR!sj'}QFRQ!$YK$FQ!$YK'FQQFQO3eQB~Q!%0J9FKO4!sK&!%0J4!sC-!%0J<!tc%SQFQ!$XT153!~^EFL!~^0SFT!~a1!wl8!#p?5!t1/!sj%EcO!#nb5!xX-Q!%0,IEnQ=OQEoO4SFU!u?:qQC;!#\t'!#\c9C!#t+,!$fA-!tl-z!zF6!vx$!%,H,!%,5-!y5/CB!wP&V!#pa-ByQFV!x~,VQFVO3e!#pp-!%+P1!sj%WQFV!x<3!'9V&!u{>FL!u{4EtO4SFX!ub>!#q%5!#a5$FXO4SFY!#_l=SFZ!#psEnQCY!x-$!s{'!sx%Z!w=9!#3-,Y!sOGFZ!$~2UC:QD!%6_%D}!#d|11O2SF!+Ps&!#d|%!%pj$F\!$~/2EqQA>!#d,19OQ65!#qN&F]!#psD!#fU$SF^!{'$iO4Q!#fK'E2Q?HQD`O4SF_!#dy:!#fK0E`QD_!#fK&F`!{M,!ve,{!{M7WQFV!#p\BF\QCOQ!uJ=F^!zA$!u9&!u$'!tS,!#?7,!tR5!#q-=EeQ!#ox,J!#ox,!#oj7EiQFJ!}<,~!#K6'!so/!#L9&=!#pn6Eh!#LA$!#pk:!#m45!t@-1!$~5bClQ7\O3!$~2/7^!#ogS1DQCnQ!2]J%f0!#?y%!#od6Eh!#o4,!#oA8FJO3SFaeQFa!#oA,!s<%beQFb!#oA86!}CF_QD!&6i%EF!}C22O!&6f,DC!{R$!$|P4F^!}=$!|I09OQ6N!#on%!}:D!~k'@oQEKO4Q!~^+EJ!}7$!&5|:6Z!#ob4Dg!~[&O!#o%5|!{]-!#o%,Lf{!#o%%|fdfcfkfgf`f_O:QFJ!#o%6!s-'!#o/A!#o5/!#eY@!sJ$ff0O1i2g1si2h1en200112g01021112h1112!tZ%g!$}iO!$}o/!|t&AK!#pe4!%o^,!%n2-!%m]88!%m]'!%mL0!%Z-+!%mL0!$|j:C!#nd1!$|M/C}!#X,;~!#X,>D!#~J$SFcQB2QFc!s='!&Rt$SFd!#\]%FdQF!&Qb%QBP!$yy+Fd!%`b%D5QA`!#e0~!#e0F!#dODF0!#`T'F1!#`K`2?!#`F,!#`'92!1,+$f5!#_}TKfQ!|^&!#_{~!#_{6!|+B!#;M%!%-wA!sJ$df0O1!}TGi2i2B!tp%iQ<K!#3Q+i2j2W!#;?$jQ@@!#q4$k2E!s^%k!tx-ki2l2B!+&]$li2m2B!/za$m!#4<4!s-Ii2n4PRE!sl%n!~[,GQ!+'=1!+'82p+04?!+'=+!/oI&!+'8-p+04!,Bg+4!,Bg%4!,Bg%!+'8Bp+03g!'|U4!/r,/eQ=\!ve/o5POST!#tb$oi2p2P!0%~$p!%w-$!$1x'1012!#>n%i2q2W!#wH$qi2r2M!yG%ri2s2P!vC%si2t4POS!yg%ti2u4W14!wK%ui2v3dCC!s3$vi2w9diet_hull!s9$wfFf=O6!t`'x3MI!$3;$x!ta20!ta,!sS'y3WMc!s3$y!sSBYi2z3MU!sS%z!sS'1!sS<{1!0=+${!sQ+1!tS;|3x4!&_y$|i2}3x4!$5D$}i2~3x4!uO%~i303x45pB0130O!sU%o!s+$KO6!$'r6i314PRE!vb$31!z5+3aQ!,6a1!,6\<p+03WQ<8!z9+!+FV3!+6'+L!+6'%J!z9&!,6\Ap+03A!,+,4!z92<!%;i,i32!z9$!vU$3!#3B$!z3>!z,%!z#%!yy%!yq%!yi%!yb%!yU332i332MI!s2$3!y#A!tP&!yMDp!yFHp!yAF32i343x44!s3$4i353x43!s3$5i363x4!ta$36i373x4!}Y$37!yA%!t|&!yA2i384PRE3!y9$8!y9,<Q!-/P1!-+o<p+032Q;!y9,!,O^3!y9+2g!y9%!-+oLp+02\!y;&!-+t,!y;2;!y;-p!{},!y2r!s|&!#3ZCp!y+~!y+72oi393x4!y9%9i3:3x39!s3$:i3;3x3!xo%;i3<3x37!s3$<!#3G>i3=4PRE2!y+$=!y++2W!y+&!-|{'!-|v<p+02MQ9{!y+,!-HD7!y-&B!y-&!-|vKp+027!y-&!-|{,!y-29|!y-1!#3:zp!#34~!#34_>3x3!ts%>i3?3x3!#95$?i3@3x3!#3N$@i3A3x3!#3N$A!#34>!s0'i3B4PRE1!y6$B!y6,1!y6&!01,'!01$<p+01gQ7E!2wI$p!01$vp+01Q!y:&!01,,L!y:17G!#3B1!2MX$!y:U!#3<:!sv%!#3<B!sL%!#3<~!#3<2ti3C3x!z{&Ci3D2!1R0$3Di3E2x!yY%!#@P$4!#33%!ts%KO6i3F2V!xm%F!y,/G4Heqm!s>$Gi3H2m!vK$3H!vQ/i3I3dWD!s?$I!v^%i3J1V!s7$Ji3K3dSC!s3$K!vj%i3L3dHd!s9$Li3M3dHl!s3$Mi3N3dHa!s3$Ni3O2C!t8$3O!s+$3i3P2H!tl$3P!tt&!tR+Q3PB!sA%!2|]&z!z{%fwQ1q!2wYV!2{>$!z-&!2w_,!#rH-3ei3R3SEP!v{$Ri3S2P!s2%S!xh+1!z-5012Yi3T4FEPL!sT$T!sTEU4PCF!x,$3U!sTEV2!t$&V!sREW2VB!sR$W!sREX2V!uV%X!sREY2A!tR%Y!sREZ2WF!sR$Z!sR?212Y!xL&Y!xL&VQ1q!33dXf:f9!xL&1pQ1:g04J9O!,yq+X!xV2[1K!tp$[i3\3PLO!s3$\i3]3PR!w^%]!s+$!#YF$s!s2$J!s2$ui3^3SP!w'%^i3_3SP!}E%_i3`3x3!#C_$`i3a3x3!s@%ai3b3x2!#>5$bi3c3x!''k$3ci3d3x!$Y6$3di3e3x2!#8a$ei3f3x2!#8a$fi3g3x2!#8a$gi3h3x!+nE$3hi3i3x2!~{%ii3j3x2!tP%ji3k3x2!tP%ki3l3x1!tP%li3m3x1!tP%mi3n3x1!tP%ni3o3x1!tP%oi3p3x1!tP%pi3q3x1!tP%qpB!+oh2i3r3x1!t;%ri3s2x!t:%si3t2x!t9%ti3u2x!t8%ui3v2x!t7%vi3w2x!t6%wi3x2!1`0$3xi3y2!1`J$3yi3z2!1p<$3zi3{4w1!#H8%{!tO$8i3|1Q!s7$|o").
Qed.
End Choices3.

Definition U_NS_RET_ZALLOC : Z := (addr! (AddrU.f_new_stream + 0x10)).   (** ra of new_stream's [jal dsl_zalloc] (+0xc) *)
Definition U_DSL_ZALLOC : Z := AddrU.f_dsl_zalloc.

Section Body3.
  Variables (F : bvmap 5 word) (fc : bv 32) (SP lo : Z).

  (** [ua3_fl]: back from dsl_flag (+0x1d58, a0 = the flag): s4 = the flag ; a0 = V ; jal new_stream (11-15 a3_fl's tail) *)
  Lemma ua3_fl : forall (Q : machine_state -> Prop) (m : word -> option byte) (fl : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 fl) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_NEW_STREAM) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_FLAG, UA3_RET_NS, U_NEW_STREAM, P_TR_FRAME, P_V_OFF in *.
    (* mv s4,a0 ; addi a0,sp,504 ; jal new_stream *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [ua3_ns_enter]: new_stream's prologue (called from target_run's frame); dsl_zalloc(V, 112) (11-15 a3_ns_enter) *)
  Lemma ua3_ns_enter : forall (Q : machine_state -> Prop) (m : word -> option byte) (vA : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 16 <= SP -> SP + 8 <= 2^64 -> AddrU.img_hi <= lo ->
    stk psegs m lo SP -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (j8 : list byte),
       munch [(SP - 16, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (SP + -16) ->
       rw_cells psegs m' (SP + -16) [CB 8 j8; C8 x1] ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_NS_RET_ZALLOC) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_ZALLOC) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_NEW_STREAM) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LOSP SPB IMG ST MI K.
    unfold U_NEW_STREAM, U_NS_RET_ZALLOC, U_DSL_ZALLOC in *.
    pose proof (munch_refl [(SP - 16, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 16%nat ST.
    (* addi sp,sp,-16 ; sd ra,8(sp) ; li a1,112 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [ua3_ns_null]: dsl_zalloc refused (a0 = 0): new_stream's epilogue; back in target_run (+0x1d64): beqz -> +0x1e0c
      li s10,2 ; j +0x2934 (the accounting tail with rc = DSL_SKIP) (11-15 a3_ns_null, r2 continuation) *)
  Lemma ua3_ns_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (j8 : list byte)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 16 <= SP -> SP + 8 <= 2^64 ->
    stk psegs m lo (SP + -16) -> mem_inv psegs m -> rw_cells psegs m (SP + -16) [CB 8 j8; C8 (Z_to_bv 64 UA3_RET_NS)] ->
    (stk psegs m lo SP ->
     evt psegs Q (MS (mkR (Z_to_bv 64 UA3_RET_NS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31) F (Z_to_bv 64 UA3_TAIL2) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_NS_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LOSP SPB ST MI FR K.
    unfold U_NS_RET_ZALLOC, UA3_RET_NS, UA3_TAIL2 in *.
    (* +0x10 beqz a0 -> +0x4c ld ra,8(sp) ; addi sp,sp,16 ; ret *)
    zstep. br_t B0. clear B0.
    zstep. zstep. zstep.
    release_frame FR ST SP.
    (* +0x1d64 beqz a0 -> +0x1e0c li s10,2 ; j +0x2934 *)
    zstep. br_t B1. clear B1.
    zstep. zstep.
    apply K. exact ST.
  Qed.

  (** [ua3_ns_fill]: dsl_zalloc granted q: the hooks, opaque = 0 (new_stream+0x14 .. +0x54); back in target_run (+0x1d64):
      s1 = q ; the three byte mods (s3 = level, s2 = ml, s6 = st) ; plain ? jal deflateInit_ (tail-calling deflateInit2_
      with 8 / 15 / 8 / 0) : jal deflateInit2_ ; ends at deflateInit2_'s entry (11-15 a3_ns_fill, r2 registers) *)
  Lemma ua3_ns_fill : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (q : Z) (j8 : list byte) (b1 b2 b3 wb0 bs pl : Z)
      (x3 x4 x5 x6 x7 x9 y11 y12 y13 y14 y15 y16 y17 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 16 <= SP -> SP + 8 <= 2^64 -> AddrU.img_hi <= lo ->
    1 <= q -> q + 112 <= 2^64 -> q mod 8 = 0 ->
    (q + 112 <= lo \/ SP <= q) -> (q + 112 <= AddrU.d_fa_ready \/ AddrU.d_fa_ready + 1 <= q) ->
    0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> (pl = 0 \/ pl = 1) ->
    stk psegs m lo (SP + -16) -> mem_inv psegs m ->
    rw_cells psegs m (SP + -16) [CB 8 j8; C8 (Z_to_bv 64 UA3_RET_NS)] ->
    rw_cells psegs m q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                        CB 24 (repeat (Z_to_bv 8 0) 24)] ->
    rw_cells psegs m AddrU.d_fa_ready [CB 1 [Z_to_bv 8 1]] ->
    (* plain: deflateInit_ -> deflateInit2_(q, level, 8, 15, 8, 0, version, 112), ra = after [jal deflateInit_] *)
    (pl = 1 -> forall (m' : word -> option byte) (elv eml est : Z),
       elv = b1 mod 12 - 2 -> eml = b2 mod 11 -> est = b3 mod 6 ->
       munch [(q + 64, q + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SP ->
       rw_cells psegs m' q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook);
                            C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)] ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 UA3_RET_INIT_) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb0) (Z_to_bv 64 q)
                  (Z_to_bv 64 q) (Z_to_bv 64 elv) (Z_to_bv 64 8) (Z_to_bv 64 15) (Z_to_bv 64 8) (Z_to_bv 64 0) (Z_to_bv 64 U_ZLIB_VERSION) (Z_to_bv 64 112)
                  (Z_to_bv 64 eml) (Z_to_bv 64 elv) (Z_to_bv 64 pl) (Z_to_bv 64 171) (Z_to_bv 64 est) (Z_to_bv 64 b3)
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DEFLATEINIT2) fc None m' (seg_rom psegs))) ->
    (* otherwise: deflateInit2_(q, level, 8, wb0, ml, st, version, 112), ra = after [jal deflateInit2_] *)
    (pl = 0 -> forall (m' : word -> option byte) (elv eml est : Z),
       elv = b1 mod 12 - 2 -> eml = b2 mod 11 -> est = b3 mod 6 ->
       munch [(q + 64, q + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SP ->
       rw_cells psegs m' q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook);
                            C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)] ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 UA3_RET_INIT2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb0) (Z_to_bv 64 q)
                  (Z_to_bv 64 q) (Z_to_bv 64 elv) (Z_to_bv 64 8) (Z_to_bv 64 wb0) (Z_to_bv 64 eml) (Z_to_bv 64 est) (Z_to_bv 64 U_ZLIB_VERSION) (Z_to_bv 64 112)
                  (Z_to_bv 64 eml) (Z_to_bv 64 elv) (Z_to_bv 64 pl) (Z_to_bv 64 171) (Z_to_bv 64 est) (Z_to_bv 64 b3)
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DEFLATEINIT2) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 (Z_to_bv 64 wb0) (Z_to_bv 64 bs) (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 b2) (Z_to_bv 64 b1) (Z_to_bv 64 pl) (Z_to_bv 64 171) x22 (Z_to_bv 64 b3)
               x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_NS_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LOSP SPB IMG Q1 Q2 Q8 QLO QFA B1 B2 B3 PL ST MI FR ZS FAR K1 K0.
    unfold U_NS_RET_ZALLOC, UA3_RET_NS, UA3_RET_INIT_, UA3_RET_INIT2, U_DEFLATEINIT2, U_ZLIB_VERSION in *.
    pose proof (munch_refl [(q + 64, q + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* +0x10 beqz a0 ; +0x14 andi a1,a0,7 ; bnez a1 *)
    zstep. br_f B0. clear B0.
    zstep. rewrite (land7_mod8 q) by lia. zstep. br_f B0. clear B0.
    (* auipc ; auipc ; lbu fa_ready ; auipc ; addi ; addi ; neg ; and ; and ; sd ; sd ; sd *)
    do 12 zstep.
    (* the two hook words: a closed mask of a closed address, computed (no address literal in this text) *)
    repeat match goal with H : context [Z.land (Z.land (0 + - (1)) 18446744073709551615) ?h] |- _ =>
      replace (Z.land (Z.land (0 + - (1)) 18446744073709551615) h) with h in H by reflexivity end.
    repeat match goal with |- context [Z.land (Z.land (0 + - (1)) 18446744073709551615) ?h] =>
      replace (Z.land (Z.land (0 + - (1)) 18446744073709551615) h) with h by reflexivity end.
    (* +0x4c ld ra,8(sp) ; addi sp,sp,16 ; ret *)
    zstep. zstep. zstep.
    release_frame FR ST SP.
    (* +0x1d64 beqz a0 ; mv s1,a0 *)
    zstep. br_f B0. clear B0.
    zstep.
    (* +0x1d6c .. +0x1de0: the three byte mods (30 instructions) *)
    do 15 zstep. do 15 zstep.
    rw_byte b1 (fun r => r mod 12 - 2).
    rw_byte b2 (fun r => r mod 11).
    rw_byte b3 (fun r => r mod 6).
    pose proof (Z.mod_pos_bound b3 6 ltac:(lia)) as M6.
    replace (Z.land (Z.land (b3 mod 6) 18446744073709551615) 255) with (b3 mod 6)
      by (change 18446744073709551615 with (Z.ones 64); change 255 with (Z.ones 8); rewrite !Z.land_ones by lia;
          rewrite (Z.mod_small (b3 mod 6) (2^64)) by lia; rewrite (Z.mod_small (b3 mod 6) (2^8)) by lia; reflexivity).
    (* +0x1de4 beqz s4 *)
    zstep.
    destruct PL as [-> | ->].
    - br_t B0. clear B0.
      (* +0x20b0 auipc ; li a2,8 ; addi a6 ; li a7,112 ; mv a0,s1 ; mv a1,s3 ; mv a3,s0 ; mv a4,s2 ; mv a5,s6 ; jal deflateInit2_ *)
      do 10 zstep.
      eapply (K0 eq_refl _ (b1 mod 12 - 2) (b2 mod 11) (b3 mod 6) eq_refl eq_refl eq_refl); eassumption.
    - br_f B0. clear B0.
      (* +0x1de8 auipc ; addi a2 ; li a3,112 ; mv a0,s1 ; mv a1,s3 ; jal deflateInit_ ;
         deflateInit_: mv a7,a3 ; mv a6,a2 ; li a2,8 ; li a3,15 ; li a4,8 ; li a5,0 ; j deflateInit2_ *)
      do 13 zstep.
      eapply (K1 eq_refl _ (b1 mod 12 - 2) (b2 mod 11) (b3 mod 6) eq_refl eq_refl eq_refl); eassumption.
  Qed.

  (** [ua3_note_args]: +0x20dc, the note's arguments (fmt, V, level, wb, ml, st, plain, rc) ; jal dsl_note *)
  Lemma ua3_note_args : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb q ml elv pl est r0 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 U_A3_FMT)
               elv wb ml est pl r0 ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q x10 x11 x12 x13 x14 x15 x16 x17
               ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x20dc))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_NOTE, U_A3_FMT, U_DSL_NOTE, P_TR_FRAME, P_V_OFF in *.
    (* auipc a0 ; addi a1,a0,.. ; addi a0,sp,504 ; mv a2,s3 ; mv a3,s0 ; mv a4,s2 ; mv a5,s6 ; mv a6,s4 ; mv a7,s7 ; jal dsl_note *)
    do 10 zstep. exact K.
  Qed.

  (** [ua3_ret_init_]: back from deflateInit_ / deflateInit2_ on the plain path (+0x1e00): s7 = rc ; s0 = 15 ; j +0x20dc *)
  Lemma ua3_ret_init_ : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb q ml elv pl est r0 : word)
      (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 15) q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 U_A3_FMT)
               elv (Z_to_bv 64 15) ml est pl r0 ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q r0 x11 x12 x13 x14 x15 x16 x17
               ml elv pl x21 est x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_INIT_) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_INIT_ in *.
    (* mv s7,a0 ; li s0,15 ; j +0x20dc *)
    zstep. zstep. zstep.
    eapply ua3_note_args; [exact SP0| exact SPB| exact K].
  Qed.

  (** [ua3_ret_init2]: back from deflateInit2_ on the other path (+0x20d8): s7 = rc ; then +0x20dc *)
  Lemma ua3_ret_init2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb q ml elv pl est r0 : word)
      (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 UA3_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 U_A3_FMT)
               elv wb ml est pl r0 ml elv pl x21 est r0 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 wb q r0 x11 x12 x13 x14 x15 x16 x17
               ml elv pl x21 est x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_INIT2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB K.
    unfold UA3_RET_INIT2 in *.
    (* mv s7,a0 *)
    zstep.
    eapply ua3_note_args; [exact SP0| exact SPB| exact K].
  Qed.

  (** [ua3_ret_note]: back from the note (+0x2104): rc = 0 -> dsl_hput(V, K_DEF, q, wb + 64) ; else note_msg(V, q) *)
  Lemma ua3_ret_note : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb rcv : Z) (q : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> -2^31 <= rcv < 2^31 -> -2^31 <= wb < 2^31 ->
    (rcv = 0 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 UA3_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) q (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 3)
                q (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DSL_HPUT) fc None m (seg_rom psegs))) ->
    (rcv <> 0 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 UA3_RET_NMSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) q (Z_to_bv 64 (SP + P_V_OFF)) q
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_NOTE_MSG) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) q x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB RR WR K0 K1.
    unfold UA3_RET_NOTE, UA3_RET_HPUT, UA3_RET_NMSG, U_DSL_HPUT, U_NOTE_MSG, P_TR_FRAME, P_V_OFF in *.
    (* beqz s7 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R0].
    - subst rcv. br_t B0. clear B0.
      (* +0x211c addi a3,s0,64 ; addi a0,sp,504 ; li a1,3 ; mv a2,s1 ; jal dsl_hput *)
      do 5 zstep.
      exact (K0 eq_refl).
    - lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:B0 end.
      + exfalso. zify_cond B0. change 18446744073709551615 with (Z.ones 64) in B0.
        rewrite Z.land_ones in B0 by lia. change (2 ^ 64) with 18446744073709551616 in B0.
        apply R0. clear - B0 RR. Z.div_mod_to_equations. lia.
      + (* +0x2108 addi a0,sp,504 ; mv a1,s1 ; jal note_msg *)
        do 3 zstep.
        exact (K1 R0).
  Qed.

  (** [ua3_ret_rc]: back from note_msg (+0x2114: s10 = 1) or dsl_hput (+0x2130: s10 = 0) ; j +0x2930 *)
  Lemma ua3_ret_nmsg : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_TAIL0) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_NMSG) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold UA3_RET_NMSG, UA3_TAIL0 in *. zstep. zstep. exact K. Qed.

  Lemma ua3_ret_hput : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_TAIL0) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 UA3_RET_HPUT) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold UA3_RET_HPUT, UA3_TAIL0 in *. zstep. zstep. exact K. Qed.
End Body3.
