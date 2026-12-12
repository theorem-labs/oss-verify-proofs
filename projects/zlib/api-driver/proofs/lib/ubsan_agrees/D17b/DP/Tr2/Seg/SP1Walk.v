(*                      (api r2          PLAIN, pin            , lps         ): D17b/DP/Tr2/Seg/SP1Walk.v = the r2 machine
   walks of the frame loop (the 11-15 D17b/DP/Sp/P_tr_L.v tr_JN / tr_D / tr_LH and P_tr_U0.v tr_U0_entry,            Orig
   edition r0b) over the r2 frame: V at SPF+520, the r2 loop register file (Tr2/PSpFrame.plregs: s4 = SPF+712, s5 = 1,
   s6 = cfg, s7 = SPF+1096, s8 = statics, s9 = FNV basis, s10 = cfg_len), the r2 cut points (target_run+0x3b30 join,
   +0x39c loop head, +0x3c00 unreached, +0x400 dispatch). *)
(*                         (    's order,            size gate), edit of          's text md5                                  
   tr_D's proof only. Its 28-residue case split was ONE sentence of 7.6 s; now tr_D_tail_stmt + one lemma per residue
   (tr_D_r0 .. tr_D_r27: the 8 instructions from target_run+0x430 to the arm entry) + tr_D_tail + a short tr_D proof.
   Every statement of the old text, tr_D's included, is unchanged (byte-identical). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import H_frame_hdr2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SP1Walk () := KReplay.lz_vm "#$r8I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7VmCells3vmc00I45stdpp9bitvector;definitions2bv00K!tY=N02!sD=8positive!sKI3!ui,4Init9Datatypes6option00C!vz:5!vj$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=powC!x&gVATC:!snU4D17b2DP5DPImg5psegs!ybg6vmc_wf00!vo>t!uog8mv_steps!ssW3Lib3Mem7mem_invC<!v`]3Tr23Seg7SP1Walk9inc!tha5Frame5munchK!{q;4list02!|9<4prod!}i/!sF81!t-B1!u:bwmono!sj[4Exec3evt!sg[6MState2MSC;!xOa8PSp!uH$6plregsC!#6'?7Z_to_bv!tDl:P_OP_TABLE!szl;P_ARM_ENTRY!}c<4to_NK!#75B2!wg[8PropExec7seg_rom!z,a:!|A$_refl!sob!zv$!so\!#4Z3wf!~p]!ss34zu64C!wY15Logic8eq_ind_r!wUd6v_slli!{LA;bv_unsignedK!#>{C1!ssAD!|A&_obligation_1I!u\72eq!#5,3!s@,!#=_<6shiftl!#>x@3Sem5alu64K!sN@5Instr5aluop03!#?tH4zext!wad8alu!wc%!sp[StepFast;sf_evt!zX$!|=a3mkR!#?kd<PDSL_STATICS!wEHinstr09K!wEItree02!sSO1!#5PC1C!#I[X:fetch_word!#=X<bool!#=X>!sF$2!tPZ8is_ecallI!w0M!#HEBDecodeC:d!s-$_any!zcd8sf_congTK!u]Y>!#Md&resul!#@_]!}7+5v_add!#@b[!uO$!#65&_!#5L&ad!#7]]!sz$D!sz7!#4sM!v7e7alu!tCL!yg%:!#:Hfadd!#:HA9bv_!#:F&!#O1=1I!#G3@0!|yZ=ov_read_bytes!~-<3nat!#S#-!sE71!#9aIsext!v2A:bv_extract!#U,?!#58K6BvBase@le!u^%_to_wor!|8\5Image>ro_cells_image!#5cA1!t;a:ro!u2&bI4!#?,%9micromega:ZM!s1';!#?B$!t/$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!#9b=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!v#E3!sIE7!#FU<of_natC!#@8;length!#9R_8!};'I!|m[!#L$$cell00K!skf5C!sk`6c!~E$!sk[2FP9bv_lit_eq!vx`@!#55'read_at!uNa7cell_atI!#9;?0!t3a5csize!sj[3Mem2wa!#:;@6b!#BC_!#>\'9b_adds!#N6^!#E_&<sf_load_goal!#@qM6!sRHmsize03!ttd?sf_install!t|$!#IS@3Sem4core00K!sOJ!#?gI9bvmap_se!w?e7sf_refl!vfN4!vfhload8_direct!#4bf!#@'W!#[D27mv_prog!srg;!sr&_len!svg5mv_pc!spg9mv_op_off!stg<mv_frame_end!swg6mv_cf!wJh:!sq%_len!yzg2!tbkrepeat!#c7g8mv_terse!zrkstep_max!z$kbudget!}Tkn_ok!u`kn_liberr!u`kn_skip!stg=mv_saw!tnn:mv_last_rc!z4kn_chk!vZmfail!stkfailed!wPkalloc_ba!|ri<mv_out_!#GJ[!sw3>!sw&writt!#9bh9mv_diges!}nh6mv_rng!z6karena!#3Vjliv!xDh6h!x>l4mv_h!uVkbi!#9]ln!ssk:mv_scratc!#S@[!#Dz'=sf_addr_ztobv!#w`;trans!t;d6!t;$1!#KgM8!tB\!#tA/addi!tDN7!#dzY<write_to_me!#~l[3Mem3le8!w4d@!#N,,store!#d[Q=Z_to_!#d`&!t]h!tU$!#K}&!sx[4Step>rw!#WB%bou!#ar3!zw%3and!#VNb:!t3%!#VS^!#oh$!$73%!uy%_c!#k46!u+%4True!#gS\!t<$A!v<+!t=%!#C{X!w36!{G$!sr`8!sr'!w^a8cell_up!#Y}[3TacA!v<%lb_of!y^%!stfu!st-!xN76eq_sym!#db;9add_assoc!t[_5dfa!|q]3Tac?!zh&tx_introK!sr^4ibn!$<~4!}\-!$/t8!{q%0!ve87f_equal!vC`ib!|%^3Tac9!vC+!sl_6wds_okI!uA_wdesc!#i6\!sj-1!uA_>!$:D$!#;O$w!#v^\!$=\$!$:H$!#3{$!#ejDnd!sKEnot!$5{D2w!uz\!$Bt%6ret!#\]Y!sl-;!sl%_even!#w2E5!#tbH5!#4E;i!#5W\!u$2fol!sqc6w1_lit!#C=M4!#sn;3app!|$W!#HH23vmc01!$Mgn>tr_D_tail_stmt!#vH<modul!$K4[7ZBridgeBinr64!$@h'_lit!syc6zr!wn%!#y_:1t02!z|F8!#y_D!$HYev_auipc!$0aDconca!$@`d7b!t?%!{,N!u\e6v_srli!$D\Ar!}WbA!y\/_wrap!$78M7!u[d!$DZ$rli!$5M?3!#8<F0!#4Yc0!|X_!$<l-mul!$_=<mul!}dc9zr_!xla!sp':zr_mod_any!w&E7mul_div!#u~Hul!$=Jg5m_mu!#{UNB!x0gsub!x0=sub!|3N!#5Fe!|3$ub!#3Yfand!#3Y<4l!#B]C7bv!#3+R:!#3+h!u0@=mod_po!#VG%!$d[o!#=r'!s|o:op_mod28_P!$_inDISPATCH".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_JOIN, P_ARM_EXIT, P_LOOP_HEAD, P_UNREACHED,
  P_U0_BODY, P_TD_HEAD, P_VOP_HEAD, P_DISPATCH, P_OP_TABLE in *.

(** ** tr_JN: from the JOIN target_run+0x3b30 (x27 = 255): pc := frame_end; loop test on frame_end < prog_len *)
Lemma tr_JN : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_frame_end v)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_LOOP_HEAD) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_frame_end v)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_UNREACHED) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI K1 K2. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_prog_len v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
  (* ld fe ; ld pl ; sd pc := fe ; sltu ; bgeu fe,pl -> unreached ; j head *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v) (mv_prog_len v)) as [LT|GE].
  - try replace (mv_frame_end v <? mv_prog_len v) with true by (symmetry; apply Z.ltb_lt; exact LT). cbn [Z.b2z].
    zstep. br_f Br. clear Br. zstep.
    eapply K1; [exact LT| vat_close; exact V| exact MU| exact WM| exact MI].
  - try replace (mv_frame_end v <? mv_prog_len v) with false by (symmetry; apply Z.ltb_ge; exact GE). cbn [Z.b2z].
    zstep. br_t Br. clear Br.
    eapply K2; [exact GE| vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** ** tr_U0_entry: target_run+0x3c00: x19 := 16; nothing to walk (x10 = 0) -> teardown; else n := 0 and into the loop *)
Lemma tr_U0_entry : forall (Q : machine_state -> Prop) (SPF cfg cfgl flag : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  0 <= flag <= 1 ->
  (flag = 0 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) (Z_to_bv 64 255) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_HEAD) fc None m (seg_rom psegs))) ->
  (flag = 1 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 16) (Z_to_bv 64 255) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 flag) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FR K0 K1. unf.
  zstep. zstep. destruct (Z.eq_dec flag 0) as [E0|E1].
  - br_t Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_f Br. clear Br. zstep. replace flag with 1 by lia. apply K1. lia.
Qed.

(** the 28 residues *)
Lemma z28_cases : forall z, 0 <= z < 28 -> z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7 \/ z = 8 \/ z = 9 \/ z = 10 \/ z = 11 \/ z = 12 \/ z = 13 \/ z = 14 \/ z = 15 \/ z = 16 \/ z = 17 \/ z = 18 \/ z = 19 \/ z = 20 \/ z = 21 \/ z = 22 \/ z = 23 \/ z = 24 \/ z = 25 \/ z = 26 \/ z = 27.
Proof. intros z H. lia. Qed.

(** the op computation of the dispatch block (slli 56 / srli 58 / mul 37 / srli 8 / slli 5,2 / sub / add / zext.b = raw mod 28 for a byte) *)
Lemma op_mod28_P : forall raw, 0 <= raw < 256 ->
  Z.land ((raw + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 = raw mod 28.
Proof.
  intros raw H.
  pose proof (byte_cases (fun r => Z.land ((r + (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2 mod 18446744073709551616 - Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5 mod 18446744073709551616)) mod 18446744073709551616) 255 =? r mod 28) ltac:(vm_compute; reflexivity) raw H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Definition inc_steps (v : vmc) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v + 1) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** ** the dispatch tail target_run+0x430 .. the arm entry, one lemma per residue k (            , RULING      the 11-15
    single 28-way case split of tr_D was one 7.6 s sentence). From target_run+0x430 with s3 = k and a2 = the op table:
    slli 2 ; add ; lw table[k] ; ld steps ; add ; addi ; sd steps ; jr (a0 a1 clobbered, a3 kept). *)
Definition tr_D_tail_stmt (k : Z) : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y10 : word),
     VAT psegs m' (SPF + 520) (inc_steps v) -> munch [(SPF + 600, SPF + 608)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 (mv_steps v + 1)) (Z_to_bv 64 P_OP_TABLE) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 P_OP_TABLE) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x430))) fc None m (seg_rom psegs)).

Local Ltac tail_tac kv :=
  unfold tr_D_tail_stmt;
  intros Q SPF cfg cfgl v m F fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 SP0 SPB V WF SB MI K; unf;
  pose proof (munch_refl [(SPF + 600, SPF + 608)] m) as MU; pose proof (wmono_refl psegs m) as WM;
  pose proof (wf_steps v WF) as R1; unfold zu64 in R1;
  vat_open V;
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (P_ARM_ENTRY (Z.to_N kv)) in change (Z_to_bv 64 e) with (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N kv)));
  eapply K; [unfold inc_steps; vat_close; exact V| exact MU| exact WM| exact MI].

Lemma tr_D_r0 : tr_D_tail_stmt 0. Proof. tail_tac 0. Qed.
Lemma tr_D_r1 : tr_D_tail_stmt 1. Proof. ltac2:(KReplay.run1z (kr_t_SP1Walk ()) [] "#&=gp%1p%2p%3p%4p%5p%6p%7p'2g0000S10p-0pB1000g0017S11Q!s%$g001Ug002_S12g003BS13g003`S14Q!s%1g004ES15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;g004jS1<Q12Q13Q17O1S1=O1S1>O1!tU%S1?g005LQ!t=$68S1@!t4$!t+&AO1S1BQ1;O2!sk'!t3$CO1S1DQ1;!s%\g006]S1Eg0079S1FQ!u^4!s%7@!s+'!s/+!tw&GO1!s/%H!s/%!s$9fJO2Q!tB%WS1IfKQ!tG3!t%+4Q!us%JO1S1KO1S1LO1S1M!t4%N!sx&2g0084!sl'!tZ&O!s6$9O1O2S1P!sJ%QS1Qg009YS1RfHQ1IfL!tJ1@!vx$!s$'S1SO2fIO4g00:afJO1g00;nS1TQ1Ig00<JS1UfKO1!sk$5O1O2Q!t9&=WS1VQ1RfKO2Q1?!w4$QQ1Rf1Q1IfRQ1S!sM$>[S1WfOO1!t2$@1S1Xg00A5S1Yg00AUS1Z!zY%O2S1[g00B5S1\!s9%Q1IfS!u54!wY+!zQ$]O1S1^!uH/_O1S1`O2!sd6!sj+!s\$a!s\,O1S1bO2!tr$BUS1cQ1[O1S1dO3fOf2O3g00C5S1eQ1RfPf3O3Q!us%4!u[$D9S1fQ1RfWg00E:S1gg00F<S1hfVfUfTfOfNfMfLfKfJfIfHf4g00GLS1iQ1:Q1IQ1UfS!w'/O2Q!sB$g00H2O2S1jfEfDfCfBfAf@!sB%!sT,S1k!s9-@!s%75!ub/!s$$2S1lf?f>f=f<OJfQ!t?+IFg00J[!t,+!sS&mfPg00K9S1nQ1;O1S1of5g00K[S1pQ1RO1O7O3!~L%!s+5i203y10pB1120i212m'!s2$1g00LdQ1YQ1[Q!xf/QQ!x2'QQ!wa%Q1dO3S1qfMO2Q1XQ1qfMfM!wa$MmQ1RfNO2Q!wh%NfN!s>$O6fPf5!wi$PCQ1UfPO1!{I$QLS1r!~|%QjQ1kg00S2S1sQ13Q1GO1S1tg00S\S1uQ1tQ1Og00T?S1v!s4%O2O3S1wO2S1xO2S1y!sq%U2S1zQ1;f0!wU-!zd${O2S1|O3i221bpB0122g00ULS1}!|G$|O2Q!sa$!wL+UfQ1s!sj$kO2Q1x!y&%|O3e!sO'y!s5%g00VFS1~g00VnS20!uD%WZ!tx$:Q1wO3O3S!w/$XEQ1kQ1wO2O6!sl&21Q1|Q1;e!vN$YOS22Q1RfVg00Z\fN!t]%fUO2S23!{$0GfFfE!u]-!}X8@!}/47!||&24!zM1S2!z`+S26O2S27!{V,f?Q!{H,IfU!t?4!s/+AO1S28!t%39O2O2S2:!sl+fTO2S2;!sy>!tn/S2<!sg%=!wd+[^O2S2>!}+4!#3p4!s>8!#9X1@!sV:@!s}@!sG/!w284!sq44Q1KO1S2?!v@1!s$~!s$'2S2!#4e%fSO2S2AQ1l!#4&$f;OOfP!y`C!s8428O1S2B!t3/S2C!s/'D!tG/EfOQ1ofQQ!#4V%Q1uQ1C!w|4@!v\:@Q!#<u'!t+&F!s5/!s9%GQ1vQ1CQ2G!~z$2Hg00\mQ20!t;$B!t;$JO1S2I!sO$!s7$!sn$2O3!sI-aO1!sF,1M!sF'wO4S2JQ1{Q1gg00]YS2K!}t$!s+?g00^F!#7Q$2Lg00_3S2MQ1;f;O2Q2LO4Q!s5%BO2S2N!s8/IO2S2O!sr'L!s<%Q2=!s^&!sN+MO2S2P!tH1!sT'1k!sT&S2Q!sU&EO2S2R!sO4l!sO+S!t&-NO2S2T!uR7!s_&f@!s^+U!s8&GO2S2V!u-4!sO,W!t,+KO2S2X!sQ'!tp'DO2S2Y!t73!un'S2ZO4!tq$1o!wA=!s\'A!s\+[!s8&HO2S2\!tm4>!sO+]!tm+LO2S2^!vx92:!x-0Q27O2S2_!tN3!s},`!vu,Q23O2S2a!u/??!s_+b!s[&1|O2S2c!tW4A!y#3JO2S2d!u,:!z5'S2e!sU&CO2S2f!tN3<!sN+g!w5%O4!~~6@Q!~C1h!~C2O7Q1}Q1<Q1DO1S2i!t'$DQ2!wK$j!#<]$2ig00_US2kQ1RQ2EO2Q2jO3dQ1}g00`WS2lg00a7S2mO2S2n!sZ$!s9$WS2oQ2HO1Q2m!sW%!t9$Zg00bWS2p!#FN$2qO1S2rQ2MQ2qQ1\Q!s?$Q!~$$O4O2S2s!tW&rg00cCS2t!s{&sO3dg00d4S2uQ!#L6&e>S2vQ10Q1g!z==!s+%gQ2f!y:&d!wO3!#;;'VQ!#:w$!x4-!}#+!{x'FO2S2wQ!}Q0OO2S2x!t?1[Q2\Q!|n%^!sj-RQ!z<%O4S2y!|EC!#42$S2zQ2OQ!{s%!#3c:!u9-9!u9-Q2_Q2b!t=%{!sR/fV!#=X$|!sv1!#3?&0O2S2}Q2eO4Q!~t,!tB+a!tg&~Q2YQ2ZO4S30!zW&QQ2hfPQ1ofR!z8,O2i231tpB0123!#BA$f0O5Q!#EI&fFS31Q1|!}q%32!tu$!#Dg3!{N+!#AP+33O2S34O3!#Dq$S3!sz&!v/+Q1{!#De%!t%%6!um$37Q!sP82!sE$!sB$}Q1;Q34O2Q37g00gMS38Q26Q1{!#D[$!s\+!#Ej$|O2Q!t''9g00haS3:Q1{!s;%!#E3&39Q34!#F0+32!s5'~g00j3S3;!u{&3S3<g00j_S3=!v6'!sl,<Q34!#Ey$Q!#Et$W!wb'!yi/{Q!xL6c!xB+!wx?!#>O<@!#>O6!#BE=GO1S3>O1S3!#BA'S3@!#>m33A!s95B!#?$%3BO2O3S3Cg00khQ3;!#>]%!#>x-!sf$!#>x+!sA0@!#?;2!t^%D!sI&3DO2O3O4S3E!#?6$!vjLM!y9'S3F!vu7!#CH5!{%+CO1S3!v;$HO1S3I!uo+2S3J!|N4Q1}Q!#7X'3CO2S3KO2S3L!#7[$Q!#7V%hO2Q3KO3dQ!#7A&Q2oQ3C!#7<&S3M!sp$!#7#3!uq$O!u@$N!#7#&Q2t!sa%3N!sa$OQ!#6x&Q!#6sJZ!~}$L!#3J/!#4`3W!#6s2S3PQ!#6L+QQ2V!#6l0PO2S3Q!t81!#5x$W!#5x/QQ2w!#5S&3RO4S3S!#6oB!#8q$S3TQ2d!#6o%T!sK4!u54!#6o3U!tB%U!#6o/WO2S3VO2S3W!sy1[Q2}Q2~!#8x/!t;+|!t`&X!#91&S3Y!yw&RQ3JfQQ1ofS!#6h-!#6c%3<Q34!#6c/lTS3ZQ34g00m\Q13!{n&[Q1uQ3[g00nDS3\Q1vQ3[Q3\!}'%]O2S3^O2S3_Q!#7;%<!#Gi$3`Q1<g00nbS3aQ1!sr$bQ3`g00oBS3cQ1RfSf0g010GS3dQ!s%'g010fS3e!~G,f!xI'g011ES3gQ1CQ1:g0120S3h!s1&YS3iQ1Cg0137S3jf0O1O4O3S3kO2S3lQ1oi241xi252bsn10112400021112500!w~1!#b[=4Q1!}I$m!#4@2O1S3nO2S3oO2S3p!#9j+q!#9@233Q3^!#9@$qg0147Q1RfRQ33Q1YQ1>Q1uQ1=!tS&!#5n$S3rQ1vQ1=Q3r!#4[$!sO13mO1S3s!sJ's!sJ4!x#%!s/$!x#%t!sE&3tQ1c!we$O3!s$%S3uf6!~f$lg015DS3vO2S3w!#CS&15dQ1!t|$3uO3Q3vO3dQ1cg016mS3xO1Q3aQ3xO1g017YS3yQ11!s3$87S3z!s3+US3{g0199S3|!s;'9dS3}g01:CS3~Q3~g01:cS40g01;CS4!#kW$1;nS42Q11!uB$S43g01<QS44Q!s<&3O2S45O4g01=8S46O7g01=XQ!t6&Q40O2S47g01>:f0f2Q!uR->lf0f!w`$vO!zJ$?X!t8%f1O3O4S48i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q1EQ3\!tc$f0i297__arith!sD$9Q1cQ!vQ/Q!vL&Q!vG&Q3{!u,+3}Q!v3$Q40Q!v%'@7Q11Q45!uq&1{!xg$44g01@Z!sA$!s>%OO2Q1:O3S49O4Q46O7Q47Q48!u;%!u/%!t~,!za%1{!#i2%f0!t{'!sA&g01A=S4:g01A]S4;!y^$uO2!#id'eO8g01B=!{>-g01CCS4<g01DHS4=Q3f!sZ$S4>Q1cQ4<O1O3S4?O4!|<$<Q3bO1S4@Q2MQ3bg01EMS4AQ4>!t3$4@Q1zQ3`!sO%Q3`f0Q!~B$!~763pO3i2:1o!}F$:!t,$D!}C$CQ!}g$4B!s7$!sv$!#=K%!#3i%f0O3O2Q!~',!~$&3o!#5C%3`Q2}!sF0}Q3`Q3pO2!sk+Q4BO3S4Cg01FRS4D!s9$CQ3nQ1}!yr$!tR$EQ1z!wq$s!sF%O2Q3nO3dO4O6Q3hQ1:Q3!u%%jQ3uO1O4S4FQ4DQ1CQ4FQ3nQ!si0CQ4F!si1!#6o$Q34Q3f!|&$GW!s8&3Q4?Q3eQ4>!w[$4f0!#N]%4<O1Q2MQ4<Q4>O2S4G!#eL%!sA%g01HeS4H!se%O2Q4GO3eQ1}g01IkS4IQ3f!sW%!s1$g01JJS4J!x2%!sO$!#7z$KNS4K!z3&4:Q3eO1O2O1S4L!#fc'34Q4LO3eO<O6i2;5ROimg!zT$;!#H92!#Hb$^O2O2S4MQ3:!#6m'6!yJ2!v2&RQ4M!v2$!yX@e!sc;3_!scFg01LMS4N!to%Q3gQ3[!s2$]O3S4OO3S4Pg01M2S4Q!sG$[!sA$!u%'g01N!|[&4P!wk$bQ3k!z1$5S4RO5S4S!tt0!s5$Q3`!#Iy+!#B?&!#@s-3UQ!#?S43F!#?S'!#?1>!#Iy9!#Ia=L!#;q/4T!#<+34U!#IH%4UO2O3S4Vg01OKS4Wg01P7Q3v!#I55!sn$!sT$X!sD32I!s?%YQ3]O5S4Z!#I6/!v#Ep!v#2S4[O4S4\fR!#Q'5!#Hq/4]!#BW3S4^!#Ht/4VO2S4_!#YN&!#Hq%3JO2Q4_!#Hq24V!#Y/-!#Hn4!uQ$O4O2S4`!#Hn-!s^$4`!#:h$PcS4aQ1!#JU'fS!yc&4R!#5#%2vQ1Zg01R4S4bQ1?O2S4cQ1\Q!s4$g01R]S4dg01SFS4e!wG$;Q4Xf0!vY1!s+5`Q2R!#F}%^!#F;,!#GP0X!#I_34fQ!#I?+QQ2\!#I_0QO2S4!#K'0!#Hh%WO!#Z91V!#HC&4hO4S4i!#I_B!#K]$S4jQ2X!#I_%x!sK4!u54!#I_3[!tB%k!#I_/XO2S4lO2S4m!sy1zQ3FQ3XO!#Ze63W!t`&n!#K|&S4o!}T%O5fSQ!#3a%JQ1|O3fRQ1oO5fTO4!#If%4!#NR%4^O2S4pf0g01T6S4qQ4pO1O;!#3''!{D$!z}4!~KC!#n71!#m;:_!~K/r!~^5s!s95t!~q't!~&%uQ!~l$U?S4v!~o,1F!#oE$4w!~w-s!~w'x!sL'O!sD-r!#UL+3[Q1`!#LF%1`!sZ%yO5S4z!#UG0!y~/!#Q91!xy/UfT!~c%{O2!zo'3QQ3R!#i~$4[O4!#3H5!#3K$HO1S4|!uw+2S4}!#3P5~!#3P0uO2S50!#3P14]O2Q50!#3P3u!#3PAz!#3P&51!#3P/uO1Q51O3dQ!#3K3!z9%V!#:t+4yO3S52O3S53Q!#OA,Q3f!xH+54Q3b!#@g,:Q!#Nr&!#:u$Q4{!v{$vQ!#41,Q4dQ!#4#+x!#4#'!~//4kQ!|g6p!|g+!|E%S55!|H04]!|HC~O2S56g01Uk!#An$1IfWQ1SO2S57Q1YQ4<g01W<S58!xK%g01XAS59!x}%O1!sJ%Q!sE-YMS5:!sE=Z]S5;!sE=[gS5<!sE=]5S5=!sE=^FS5>!sE=_QS5?!sE1g01``S5@!sJ+aeS5A!si3!sE,c4S5B!t0=dAS5C!sE=eQS5D!sE54{O1S5E!sV5f_S5F!su=gkS5G!sE=i;S5H!uA=jIS5I!sE=k[S5J!t'=ljS5K!sE=n7S5L!t'=oES5M!sE<20SS5N!t'<21eS5O!sE=36S5P!sE=4IS5Q!sE=5WS5R!sE=6bS5S!sE=7oS5T!sE24=!#360!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%:5!$;W1!s$~!s$&S5U!sIEV!sIC!s$~!s$~!s$~!s$~!s$~!s$~!s$AS5Wg029;S5Xg02:FS5YfT!sA$2!#?D4;OS5Z!#?c<<[S5[!#=Y45Ug02=hS5\!sB%!#f_+!s$_Q5VQ4{Q53f:!#b~45EO2O2g02?7S5]Q53!#Hm%`O2S5^Q1IQ57Q4:Q5VO1S5_!sQ$@FS5`Q1;!sT$i!#a{0VO2!#Or$!$O~%Q5^O2Q4QQ3VQ3[Q4yO3Q3:!t0&O6g02@dS5a!s7$Q1SQ5V!#f\%!tP%bO5O5O:Q4qQ56O1O;!#go&1Q3o!$,Q$5cQ!$-T=!$&&4!#Sq,!$Bt0!x]3dO2S5e!#t='5f!#t=3n!$,q&5gQ!sE8!$-v%5f!$-v%5eO2S5hQ5gQ!$-t$3n!$-t63o!$-t+5iQ3:!t9+!$-%&5iQ5e!$-o+5c!s5'~Q3;!v9&3S5jQ3=!vG'!sb,jQ5eQ1;eS5k!#cm'Y!#T[5!#\52!#T[0UO1O2S5l!#T[+4gQ4hO4S5mQ1oQ55O4fSQ4}fRQ1ofT!#Xb'3CQ!$+A1!sW%!#Q==!tI%!v\%n!#QH3oO4S5pfS!xk4@Q!#Uj/5q!tY2O7Q!$'q14}!$'q'3MQ!$&zVbQ2w!#]_%!#\{'!#^23Y!#`A35rQ!#_y+!w24V!u6%s!w2,!#`X$RO2S5t!w{1!#_a$W!#_a/!#a:$!#_<$5u!$DFD!#bS,]!#Y|$!sH3!uF4!#`R3z!t<%v!#`R/Y!{:%w!sv03TQ2}Q4nO!$+E64m!sy&!#bi$S5x!#`L$fTQ5qfSQ1ofU!$',5!{K$f0O5!{F+!y8$!xq4Q!$MyA!$OA4!s>/J!#30$y!#3C4z!s95{!#_y%5{O2O3S5|g02Al!$66+!#_k-!sf$!$5s+!sA0y!sA,3!$^;'!#_m&!$_~'3S5}O4S5~!#_r;!~=?I!~@&!sw-2S60!~J4!~G$oO4S61!}66!#`,'G!ux$62!v,+2S63!}C5!#`+-5|O2S64!#`+15qO2Q64!#`+25|!#`+@!u|$O4O2S65!#`+-!s^$65!su$!~GF!}[3}!v+'5tQ!|e15vQ!{K55n!{K+!{+%S66!{/$63!{/=!#7x$5l!#a\+5}O3O3S67Q60Q!#<w$67!#9925lO2!x'/Q60g02BX!sp$[!sj$Q3:!xT56!|@-!xB$!wn4!#iJ<!|18!$W_=!|g/!$j7-6!$lf-69O1!s$AS6:!|h&6:!{_$6;g02CbQ4v!#i75!sv$!|h9!tF$2O3Q4yO4S6<!|H&!{A8@Q!{41=!vD$g02DNS6>fTQ!#}0$1IfX!#cr$6?Q5_O2S6@O1g02ERQ60O1O3S6A!#hq,6B!{k06;O2S6C!{k263O2Q6C!{k36;!{kA!uG$!{k%D!{k/!s^$6DO3dg02FR!#hs-T!#fd&lQ5!vx$EQ54g02GdQ54!z$&60!yv%AQ1?!#hE5!|TE!#3~3V!#3~2F!#3~+!|x-!|K&!tp%63!#hV$S!#hV$0!#hV36BO2S6Gg02HaQ1RfTQ6?!#_B1Q59!#@d$!#_\3Q5:!s@<;!s@<<!s@<=!s@<>!s@<?!s@3!$pl&5A!s@<B!st<C!s@<D!s@55lO1S6H!sQ4F!sk<G!s@<H!t{<I!s@<J!st<K!s@<L!st<M!s@<N!st<O!s@<P!s@<Q!s@<R!s@<S!s@<T!s@24=Q5WQ5XQ5Y!s@$!#Q=4Q5Z!u`<[!st6UQ5\!s=%!#Q-hS6IQ5VQ6HQ6EQ60f;!#Q446H!#P8$}Q4IQ54O2Q5]Q6E!#65%`O2S6JQ6@!#;+&!$q}'!#;+&4l!#P}26J!#P}$4l!#P}-!ss%O6Q5a!s2$!#Px%!#Pm%<Q4qQ6GO1O;g02J3!~}+6If;O5g02K?S6K!$?8%6?O2!$=$%6?Q4:g02KZQ6I!wJ'P!#SW%LcQ1RfU!#8W+Y!#8W%LQ5_O2O1S6MQ58Q6FO1S6Nf9g02N5S6Og02NQ!sb%6L!xv49!#J'$!y86:!s@<;!s@<<!s@<=!s@<>!s@<?!s@3!#4Q,!s@;B!st<C!s@<D!s@55sO1S6P!sQ4F!sk<G!s@<H!t{<I!s@<J!st<K!s@<L!st<M!s@<N!st<O!s@<P!s@<Q!s@<R!s@<S!s@<T!s@2!#4Q-V!#4Q;!u`;[!st6UQ5\!s=%!#4QjQQ5VQ6PQ4JQ6NO1f<!#4S5PO2S6RO!$Ba-Q4HQ!sb$O2Q6R!$B3%4I!sm$P!u,$:O7!%0H$Q6>fUQ6MQ4A!t1$O3!~}$O`Q1RfVQ1IfZ!~w&S!vp49fW!w2::!s@<;!s@<<!s@<=!s@<>!s@<?!s@3!~K-!s@;B!st<C!s@<D!s@;1U!s@'S6T!s]4F!sw<G!s@<H!u/<I!s@<J!st<K!s@<L!st<M!s@<N!st<O!s@<P!s@<Q!s@<R!s@<S!s@<T!s@2!~W/W!~W<!u`;[!st6!~W$!s=$!~WkU!~W$T!ye-I!yh&!#KB-O1S6Vf=!~s6TO2S6W!~s5U!~s&W!~s1!#l>$6OO;g02PlS6X!~y&V!#>_%6S!#>U%Q4AQ6VO1O3Q6Sg02R2!s{%Q6VO3O4g02S9Q1If[!#3<%YQ4:!#wkS!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%35W!#[x6!s$~!s$~!s$~!s$~!s$~!s$ZS6ZQ5_Q4:Q!$dp$4A!#8S2X!#8S2!#:-$f2Q3wO6!#On%1IQ6Y!#7Z$2g02TGQ1If\!#7;%[Q!t3DY!t39S6\f3!t6+1I!t6$[!t6$Q6\!#Po%g02UUS6]Q!%Ja$]!sN$!#97%2!#P}%]!tY$!#bS%^g02V1S6_!s=$Q5_!#9A%VTQ!$cB$6^!sZ&`O2O3O1Q1n!%P$$6`Q1<!s1$g02WV!t'&_!t'/a!u]?\!u];bf_g02X!%6y$!#~-%6c!s4'bO2S6d!tT$1!t\&1O1Q6`O5S6ef3f2g02YeS6f!u7'a!tf&!sn$gO3Q6K!sA&1IQ6aQ6!sy$h!sL&b!#gP$iQ6Kg02Z@S6jQ6KQ6jQ6jO2S6kO2S6lO2f1Q6fQ6iQ6lQ5`!st,1F!%[D$6m!w7%6gQ6mO2S6n!t/&IQ1`!s9$O2S6og02Z!%OZ'!wz$0!sC$!#lS%6aQ6gf1O6Q!xB%6oQ6nQ6_!uF$Q6mO3O4O6!tX$jQ6kQ6O!s2'j!s2$OO4S6p!#uo$g02[9f_!sz$hQ6eO4eO7g02\;!u|%f_!s;$!sg$!v@,f`!vX&qQ6qO3S6r!sD3!v]$sQ6sO3S6tQ!v@%uO2!tR$fQ6rQ6u!$'B%6qO2!s:$tQ6k!s:'sO2Q!tr%!t~$g02]Af`Q!%Ro16qQ6s!%Ra%Q1Yg02^DS6vg02_HQ6cQ!y&5O4Q1cQ6v!#jk$wO3S6xeQ6xg02`LQ!%Sv4a!%Sv'a!%Sv/6yf]!|X&!sA$!{F,z!{=6^!{=5S6{faQ6eQ6wf1f0f?Q3wO<Q1XQ6yf]Q6>f]Q4KQ6zO1Q6{O3O3g02aWQ1Rf^f^!#[n+b!tJ,O1S6|!tL6_!tL7}f?O6!%Un%^Q6>f^Q6|Q6}O3O3Q6>f_!t1,c!t1/!t-6`!}k63Q1?!x:$?f!$XB%1?f0Q6>f`!t#,d!t#Ba!t#7O3!$1L&ZQ5eQ3^O2S6~Q!$1L&g02baS70Q1:f0g02cFS71!$5^$ckS72O2S73O3Q!$0z+!$0X&k!sj+Q!se$Q6~Q!sa$f0O2!sX8!ty'5d!$~h&!sh1f0!sg%Q1kO2S74!sk6g02dPQ5eO1S75Q5f!~1$;Q75Q5eg02eVQ5d!$yuBg02fa!$yw7!$z6>Q43Q!$||'5dO2S76!$yl&!s^@76g02gEQ!$zC'!$zE=!#d6'5dO2Q1T!uD$PO2!$zM-!$v]$\O2O3O4!v]&5eQ75!{Y$gl!s6&5fQ5hQ75f0O6i2<1H!sf$<!wr&5eQ74!sW$hH!vm$!$5>45e!$sy+77Q3:!w~+6!xe077Q!wq+e!y#4!s@,72g02iSO6!#s[%5eQ4OO3S78Q4Q!zY$!$r}-!t,,8Q73O3S79Q!$5h,!$2HC!s+%LQ2^!$-`%MQ1;fSO2S7:!s8/ZO2S7!$0J<f!%F[4!s]$^O2S7<!#vf>c!}C/S7=!sj%!$2~-_O2S7>!u,94g!$j8$7?!sS&XO2Q!%Q/,\O2S7@!tN2fUO2S7A!uC-T!sl&BO!%Q$F5t!sU&C!sv&YO2S7DQ!%P`,]O2S7E!w'4!vS4!$3w3!sQ+x!t2&F!v$,!s`%ff!z%%G!tk93Q!s_&HQ5n!tI8fd!wn5[O2S7I!t~>fe!s[+S7J!s\&TO2S7K!sV-P!sG&!t%$O4O4S7MfaQ6=f`Q1of2!$'E;!$4Y4!s%1!%_&0S7!%[i/!s9%!$&=$CQ7!%gV$7Pg02jY!$&@%!%4p%BQ1FQ!sc$2O3Q!$xj$3S7Q!$&C%!t{$5e!t{2!$2217PO2S7!#e`%!$%E+=O2Q7R!$%E27P!$%E@!tI$O4O2S7SO!$%E,!s^$7S!$22J!s+/7LQ7K!yg%!x@,!z:4g!}g4!|q,!}]7d!#;z1!}Z2`O2!tS1CQ7D!}?%!{m,!}5'VO2Q!{>%!|yD!#43&7;!|l%!#3R+!uN=!|b37H!|Q4g!sG%!u#/?Q5nQ7JO4Q!#36+!tT+G!tT&AQ!#3%&O4fbf0faQ1of3!$5H579!$=Q%fEf2Q1mf;Q6XQ1Rf2!~X%1SO2S7Tg02kEQ4<!#cT39g02kbQ59fcO1Q5:!s,%;!s,%<!s,%=!s,%>!s,%?!s,%A!s,%B!s,%C!s,%D!s,$7=Q5F!s7%G!s,%H!s,%I!s,%J!s,%K!s,%L!s,%M!s,%N!s,%O!s,%P!s,%Q!s,%R!s,%S!s,%T!s,%Y!s,%Z!s,%[!s,%\fcO1OOS7!$#G::Q!sA<;!sA=<!sA==!sA=>!sA=?!sA4!#mn+!sA=B!sw=C!sA=D!sA<1U!s\=F!sA=G!sA=H!u3=I!sA=J!sw=K!sA=L!sw=M!sA=N!sw=O!sA=P!sA=Q!sA=R!sA=S!sA=T!sA-!#lt^!t#&!#ne,!t#%!#nf7!vO=[!sA3!#nh&!s>&!ts64e!&+j%2Q7!uD$!s711W!}\$4ef4f3f<O6OBi2=3sfEpB212=i2>4Heqm!s4$>i2?2m!#HC$?i2@2WM!s2$@i2A2MU!s2$Ai2B3dWD!s3$Bi2C3dSC!s3$Ci2D9diet_hull!s9$Di2E3dHd!s3$Ei2F3dH!s@%Fi2G3dHa!s3$Gi2H2C!#H{$Hi2I2MI!s2$Ii2J2HB!s2$JOBOBO!s2%=!s0/!s-1i2K2R1!s2$K!u2%!u+%Q!&,;$RQ1gQ1hfQfPfO!%|}-!%{x&Q1jf@!&'b&f!#OX$lf:f9f8f7OJfLQ2EfKQ1ofM!#8w,3ei2L1KpB012L!s+$Ii2M2SB!s2$Mi2N2WF!s2$Ni2O1V!s1$Oi2P3SP!sJ%Pi2Q3SP0!s3$Qi2R3x31!s3$Ri2S3x3!s@%Si2T3x29!s3$Ti2U3x28!s3$Ui2V3x1!s3%Vi2W3x17!s3$Wi2X3x16!s3$Xi2Y3x15!s3$Yi2Z3x1!%'-$Zi2[3x1!#Q0$[i2\3x1!tP%\i2]3x1!tP%]i2^2x!tO%^i2_2x!tA%_i2`2x!t@%`i2a2x!t?%ai2b2x!t>%bi2c2x!t=%ci2d2x!t<%di2e2x!t;%ei2f2fc!s2$fi2g1!vV%gi2h1m!s1$hi2i1v!s1$ii2j4cfgl!s4$ji2k3cfg!s3$ki2l3SP!sd%li2m1Q!s1$mg02ll!#A5'1eo").
Qed.
Lemma tr_D_r2 : tr_D_tail_stmt 2. Proof. tail_tac 2. Qed.
Lemma tr_D_r3 : tr_D_tail_stmt 3. Proof. tail_tac 3. Qed.
Lemma tr_D_r4 : tr_D_tail_stmt 4. Proof. tail_tac 4. Qed.
Lemma tr_D_r5 : tr_D_tail_stmt 5. Proof. tail_tac 5. Qed.
Lemma tr_D_r6 : tr_D_tail_stmt 6. Proof. tail_tac 6. Qed.
Lemma tr_D_r7 : tr_D_tail_stmt 7. Proof. tail_tac 7. Qed.
Lemma tr_D_r8 : tr_D_tail_stmt 8. Proof. tail_tac 8. Qed.
Lemma tr_D_r9 : tr_D_tail_stmt 9. Proof. tail_tac 9. Qed.
Lemma tr_D_r10 : tr_D_tail_stmt 10. Proof. tail_tac 10. Qed.
Lemma tr_D_r11 : tr_D_tail_stmt 11. Proof. tail_tac 11. Qed.
Lemma tr_D_r12 : tr_D_tail_stmt 12. Proof. tail_tac 12. Qed.
Lemma tr_D_r13 : tr_D_tail_stmt 13. Proof. tail_tac 13. Qed.
Lemma tr_D_r14 : tr_D_tail_stmt 14. Proof. tail_tac 14. Qed.
Lemma tr_D_r15 : tr_D_tail_stmt 15. Proof. tail_tac 15. Qed.
Lemma tr_D_r16 : tr_D_tail_stmt 16. Proof. tail_tac 16. Qed.
Lemma tr_D_r17 : tr_D_tail_stmt 17. Proof. tail_tac 17. Qed.
Lemma tr_D_r18 : tr_D_tail_stmt 18. Proof. tail_tac 18. Qed.
Lemma tr_D_r19 : tr_D_tail_stmt 19. Proof. tail_tac 19. Qed.
Lemma tr_D_r20 : tr_D_tail_stmt 20. Proof. tail_tac 20. Qed.
Lemma tr_D_r21 : tr_D_tail_stmt 21. Proof. tail_tac 21. Qed.
Lemma tr_D_r22 : tr_D_tail_stmt 22. Proof. tail_tac 22. Qed.
Lemma tr_D_r23 : tr_D_tail_stmt 23. Proof. tail_tac 23. Qed.
Lemma tr_D_r24 : tr_D_tail_stmt 24. Proof. tail_tac 24. Qed.
Lemma tr_D_r25 : tr_D_tail_stmt 25. Proof. tail_tac 25. Qed.
Lemma tr_D_r26 : tr_D_tail_stmt 26. Proof. tail_tac 26. Qed.
Lemma tr_D_r27 : tr_D_tail_stmt 27. Proof. tail_tac 27. Qed.

Lemma tr_D_tail : forall k, 0 <= k < 28 -> tr_D_tail_stmt k.
Proof.
  intros k Hk.
  destruct (z28_cases k Hk) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]]; subst k;
    [exact tr_D_r0| exact tr_D_r1| exact tr_D_r2| exact tr_D_r3| exact tr_D_r4| exact tr_D_r5| exact tr_D_r6| exact tr_D_r7
    | exact tr_D_r8| exact tr_D_r9| exact tr_D_r10| exact tr_D_r11| exact tr_D_r12| exact tr_D_r13| exact tr_D_r14| exact tr_D_r15
    | exact tr_D_r16| exact tr_D_r17| exact tr_D_r18| exact tr_D_r19| exact tr_D_r20| exact tr_D_r21| exact tr_D_r22| exact tr_D_r23
    | exact tr_D_r24| exact tr_D_r25| exact tr_D_r26| exact tr_D_r27].
Qed.

(** ** tr_D: the dispatch target_run+0x400 -> P_ARM_ENTRY (raw mod 28) with s3 = raw mod 28 and steps++ (a0 a1 a2 a3 clobbered) *)
Lemma tr_D : forall (Q : machine_state -> Prop) (SPF cfg cfgl raw : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> 0 <= raw < 255 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_steps v + 1 < 2^64 -> mem_inv psegs m ->
  (forall (k : Z) (m' : word -> option byte) (y10 y13 : word), 0 <= k < 28 -> raw mod 28 = k ->
     VAT psegs m' (SPF + 520) (inc_steps v) -> munch [(SPF + 600, SPF + 608)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 (mv_steps v + 1)) (Z_to_bv 64 P_OP_TABLE) y13 x14 x15 x16 x17 x18 (Z_to_bv 64 k) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 (P_ARM_ENTRY (Z.to_N k))) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DISPATCH) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SP1Walk ()) [] "#%|-p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10p-0pB1000g0017S11Q!s%'g001Ug002_S12g003BS13g003`S14Q!s%1g004ES15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004jS1=Q12Q13Q17O1O1O1!tU%S1>g005LQ!t:$68S1?!t1$!t%&@O1S1AQ1<O2!se'!t,$BO1S1CQ1<!s%_g006]S1Dg0079S1EQ!u^4!s%7?!s+'!s/+!tz&FO1S1G!uS%!s$=fLO2Q!tB%WS1HfMQ!tG3!t%+4Q!uv%IO1S1J!so22g0084!sc'!tQ&K!s6$:O1O2S1LO2g02K?S1M!t?%nDS1NfK!sa$;nS1Of!sV%?!s%7!sx&P!tA,S1QO1S1RO2!tK%QS1Sg009YS1TfJQ1HfO!uB1?!ws$!se,UO2fKO4g00:afLO1Q1OQ1Hg00<JS1VfMO1!sf$5O1O2Q!u5%0=WS1WQ1TfMO2!zf$>!x,'MQ1DQ1Nf3O2Q1Of3!tJ-PO1S1XO1S1YO1S1Z!u$&U2S1[!{P$2nGS1\fUQ1ZO2f4O3Q1SQ1Tf4Q1HfYQ1U!sV$>[S1]fUO1!u&$@1S1^g00A5S1_g00AUS1`!|I%O2S1ag00B5S1b!|_'HfZ!v,4!yI+!|A$c!v5%dO1S1e!s2%f!s,%gO2!sg6!sm+cO1S1h!vy,O1S1iO2!tu$BUS1jQ1aO1S1kO3fUf5O3g00C5S1lQ1TfVf6O3Q!vs%7!u^$D9S1mQ1Tf^g00E:S1ng00F<S1of]f\f[fUfTfSfRfQfPfOfNf7g00GLS1pQ1;Q1HQ1VfY!x'/O2Q!sB$g00H2O2f6fJfIfHfGfF!s?%f9!sI'Q1RO2S1qfDfCfBfAOJfW!sc+IFg00J[f!y\%2fVg00K9S1rQ1<O1S1sf8g00K[S1tQ1TO1O7O3!#3]$!s+Ai203y13pB1120i213y10!s3$1i222m'!s2$2i231k!s1$3g00QLS1u!#3;$QjS1v!u?&QO2S1wg00S2S1xQ13Q!~f%yg00S\S1zQ1y!x4'!zK${O1S1|g00T?S1}!sD$|O2O3S1~O2S20O2S21!{G$[Q1<f0!v'+UfS22fR!sU%2S23O3i241bpB0124Q1uQ11fQ!z9$[!sf$!v}$22f0!sY&Q!sY%51z!sY$5g00ULS24!sS0Q!t-+5O2Q1x!wi$wO2S26g02ngS27fQg030:!t:&jg016mS28O1g00nbS29Q!s3%31AQ11f1O2S2:g0187S2;Q11!sB%_S2<g0199S2=!s;&19dS2>g01:CS2?Q2?g01:cS2@g02faS2AQ!sQ&Q2>Q!sG$Q2@g018US2B!sB:;CS2C!~R$1;nS2D!u&$NO2S2Eg01<QS2Fg03!sI$Q15O2S2GO4g01=8S2HO7S2IQ!t&9Q!sZ%2Gg02gES2JQ!t'&RO2O4Q2HO7O7S2KQ1rQ2?O1Q!u59Q!t/EQ2Jg01@Z!s4$!t2%KO2Q1;O3S2L!t:+O8g01=X!sq,@O2S2Mg01>:f0f2Q24g00`WS2Ng015DS2OO2Q1[Q!s6$>lf0f!y;$OO3dg01?X!vI%f1O3O4S2Pi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!z&$9!sr$!#7X&0!#7X$0!vJ%2S2Q!sB,!yD$RQ1Of1Q1LO2O2!}o+129f0fRf6O2i2:7__arith!t<$:O2O2O6!{`2Q26!{a+5O3e!sE620!sE421!s5%g00VFS2Sg00VnS2TQ!~E$WZS2U!}l$;Q1~O3S2VO3S2Wg00XES2XQ1wQ1~!t[-2WQ25Q1<eO3g00YOS2YQ1TfVg00Z\fM!#3M%UO2S2ZfLfK!#6%3RO2S2[fE!#5x&f@f?f>f=!#6>&HfU!#9^3!s/+@O1S2\O1S2]!#8}/2^!w@%_!sl'!#7a&S2`!tF&TO2S2a!t4H7!sz%bO1S2c!t4/d!t4%e!#4s'[^O2S2f!tD-!#@|-!#;q1!s>5!#B]1?!sV:?!s}@!sG/!sM5?!s+-!sY/!#B^2!s$~!s$+2S2g!wT&SO2S2hQ1qf<f;f:f9OOfO!ve-!u6;!ul12\!t-/S2i!s,%j!s,%k!tG/lfNQ1sfPQ!#<J%Q1zQ1B!wy4!vG5!tO8!s++{!tM/mO!uf11S2n!s95oQ1}Q1BQ2oO2O3S2pg00\mS2qQ2T!td$AQ1E!uQ$S2r!sR$!s7%nO1O2O3!sI,1IO1S2s!sI-m!sI'~O4S2t!sK$6O1S2uQ1ng00]YS2v!}|$!s+?g00^F!#?y$2wg00_3S2xQ1<f9O2Q2wO4Q!s5%AO2S2y!s8/HO2S2z!sr'w!s<%Q2e!s^&!sN+LO2S2{!tH1!sT&f=!sS&S2|!sf'3O2!sz31q!sM+}!t#-MO2S2~!uO7!t,'?!s^'30!s8&FO2S31!u'4g!sO+2!t,+JO2S33!t#8Q2`!sW+!sU'CO2S35!tP3;!sN+6O4!u2$1s!wW=!s\'@!s\+7!s8&GO2S38!tU4f!sO+9!u-+KO2S3:!u-:_!xD1DO2S3;!tM3<!s|+<!w5,Q2ZO2S3=!u-?>!s_+>!s['[!x=52hO2S3?!y<1IO2S3@!u+:aO2S3A!t%&B!sX&BO2S3C!tQ3:!tQ+D!w7%O4!#3r5?Q!#37+S3EO2S3F!#3:1O7Q24Q1=Q1CO1S3G!t-$CQ2pO2S3H!#?d$3Gg00_US3IQ1TQ2lO2Q3HO3dQ24Q2Ng00a7S3!y^$K!#@;&0aWS3LQ2pO1Q3J!sR&1=Q1`g00bWS3M!#NR$3NO1S3OQ2xQ3NQ1bQ!s?$Q2tQ2uO4O2S3P!tR&Og00cCS3Q!s{&PO3dg00d4S3RQ!#V&&e>S3SQ10Q1n!z==!s+$3DQ3C!y:%!wV,!}@+!#<?&VQ!#;f$!~K+S3TQ!}C+!xm'f0O2S3UQ!}m0NO2S3V!tB17Q38Q!}2$!zx+34Q3;Q!z@%S3W!|HE!#4K$S3XQ2zQ39O4S3YQ!#4#9!u?0^!u?-S3Z!tu&!y'$[Q2|!{i-!#:m$VO2O2S3\!u910Q3?Q3BO4Q!#3;43=!t'&]Q35Q!~i%S3^O4S3_O4fPQ3FfOQ1sfQ!z<,O2i2;1tpB012;Q2SQ2TQ2[Q2VO3Q23f0O5Q!#O:%32fQ3FQ22g00m\S3`Q13Q1JO1S3aQ1zQ3a!{`'!#?#7!s%/Q!#:`2!|3,bO1S3cQ1}Q3aQ3cO2O3S3dO2!t&'FO1S3eO1S3fO2S3gO2S3hQ!#Or2!}:0!#<]8?Q2b!tU=iO2S3jO3!#PH$S3k!u|%!x?+Q3gQ3E!x>$3k!|j$<Q3j!#T`+!sG$!#P%$3F!xg%S3lg00gMS3mQ3EQ3g!#G$,3lQ3j!#H-+3h!s5%g01LM!sj%g011ES3nQ1BQ1;g033oQ1B!w;$3Q!v/%oQ3dQ1pQ3oQ1NO2O5O3O3S3pg034WQ3FQ3d!tA/pQ3j!#HC$Q!#H>$W!{X6!|}7!uZ&22fSQ1|O2S3qO2S3rO2!}8'3VQ3WO4S3sQ1sQ!z;;!#Ae3!wn5!x--3!wt-S3t!wy5u!#A:%3u!yK%vg035`!#@i%3f!#@a+!sc$2O3!v-$S3wQ2u!#4^+!u%%!uy0!~=-!}m'!xZ$S3x!}n'3\Q3^O4!u^$!#EG5!#8Y$jO1S3yO1S3z!u-+2S3{!}J4Q24Q!#8X'3vO2S3|!#8X&Q!#8S$3FO2Q3|O3dQ!#8C&Q3LQ3v!#8>-!#7~4!uc$!#7~$}!#7~&Q3Q!s^&}!su$!#7t%Q!#7oJ6Q35!#7o%!#4@'!#5V3W!#7o4~Q!#7E'!#An&!yp,T!yp%40O2S41!yp,!#63$OO2S42!tU1!#76$2O4!wt-4Q!#6Y'S43O4S4!#8,B!#:2%S45Q3@!#8,$46Q!#D,2!uU7!#8,/47Q3UQ3>!#7{3W!~h$48!u217Q3AQ3]!#:6-!t`,\!sy&9!#:G,4:!z'$QQ3{fPQ1sfR!#7x-!#7s%!~@$!#7h/6LS4;Q3rQ1xQ1yQ!#_`/?Q1X!|W$4<O1S4=!|>$yQ4=!|\$4>O2S4?O2S4@Q!#6l2g037TS4AQ1\Q40!{a4!s%~!s%j:!uo%B!#3[2!s$~!s$&S4CO2!w'%2S4D!#9g&!#c1$Q1\Q3qQ1L!#lF%!#Z9,4Af0!s]&Q!s]+5Q!#c0-!wV%3qQ!t10E!#c9'3rO2S4Fg0384S4GQ3qO1!#[f14AQ4F!t5+E!#[f2!sE&?!sE44@!s5&2Sg039ES4HQ3rQ!#[\'4>O3S4IO3S4Jg03:1S4KQ3rQ4>!#:?,4JQ4E!#:?/X!{|&!}|5!}Z/47Q3x!}2'48Q4:O4S4L!|=9!#TaW!#:L34<!x@/M!xS5N!s95O!#:M%4O!|o%PQ2qQ4H!#:N%!#TT-!sd$!#TT+!sA0M!sA&4>O4S4Q!#:i/!#3i/!#6l64D!#6W+42Q!#5x$RQ1sQ4LO4S4SfQ!#B,5!#:\/4T!#4-3!#:\/4PO2S4U!#:\2{O2Q4U!#:\24P!#:\@!uV$O4O2S4V!#:\-!s^$4V!#:\W<Q3;!#:\%!#6y'!#8,3X!#:\34WQ!#9w'37Q!#KC2!ul$X!za1!#9H$2O4S4Y!#B3,4Q31!zl&S4Z!#KFC!#<Z%S4[Q33!#:?%\Q!#LW1!u88!#:?0]!|3$0!#:?3X!#3,$^!vD1XQ3=Q49!#<K-!t8+48!sy&_!#<\-`O4O4fRQ4TfQQ1sfS!#:?52SQ4HQ41Q4IO3Q4Df0O5!~I+!z<$!yu4!}fC!}l24!s>@!~;5I!}T'a!s,%!#EJ%S4!#f1-4dO!~+4e!s95f!~?'f!~?%gg02AlS4hg00j3S4i!#Eq5!sn$!~I,!sA0d!sA,3o!s8$cO1S4jQ1}Q3oQ4j!t5%kO4S4l!~g0!~2%!zK0!#6-0!yC0!#|~:!vX'!#i5-!s$02S4mO2S4n!#6{1O4!#3N5!#3Q$yO1S4o!sh/p!#3VAgO2S4q!#3V14TO2Q4q!#3V3g!#3VAl!#3V'r!#3V/gO1Q4r!#3VJ!~j2!vk/!#<r$22fU!#FN%sQ4CO2S4tQ4=O2S4uO2S4v!#7,'S4wQ4XQ4ZO4S4x!w|4!~G-4]Q3U!}w'4^Q!}#,p!}#AiQ3jQ3n!yZ$;Q4kO3O3S4yQ4mg02@F!t&$y!#3?'!#>j&jO2g03;;!x&&!|#,zO2!#RT/iQ!s9%g02BXS4{!t<$o!t6$g00haS4|!sK+6!#Eq+0lTS4}g03;YS4~Q3`!tn$!{P'1dO1S50!{P&50!{P$51O2S5!tL$!#UT250O2S53!#Tm'54!#Tm0NO2S55!s^+Q4}f0Q!sq$!s[,!#UG21N!sH$O2Q54!#BF%53!uq/!vH%55O2!sO&S56Q4|!s_+!#@f&56!t4$!#Ab'}Q55!tK,eQ4~g03<>O6!wu&4~!wu,51!wu$57Q4{!s?$o!s9%!t&+7Q53!#Aj/Y!yF'!ydC4n!yd2S58!yg9!#AjE!#7&=!s%+!#6D,S59!#3T2S5:!s95;!#6Q%5;!xp%<Q4hQ!#6G'1EQ1GO1S5=!#64+!sl$!#oH,N!sA-9!sA&51O4S5>!#Ar5!}D%!s2&!#=K0!~D%53O2S5?!#5G%!#=S$!vU&!#Ao4!#5?/5@!}]4!#5?/5<O2S5A!#5?2pO2Q5A!#5?25<!#5?@!uS$O4O2S5B!#5?-!s^$5B!#AoV2|Q3[!#Ao$!#>Q+!#?]3Y!#Ao35C!vq,3X!#6'8VQ1|O2!#K~+S5DO2S5E!#5}+5F!#BG%QO2S5G!w{1!#AP$2O4S5H!#Ft,4!#6/+!#BDD!#DB$S5IQ3:Q39!#GG$!sK2!ub5!#BA-!|_$7!#B>3Y!~x%J!u%15Q3\Q4_O4!#Vi54^!tZ&K!#DX+O4S5LO4fSQ5@fRQ1sfT!#8=5!~l$!#UW/=DQ4v!zt&MQ1!#Tv4>KS5NQ5D!#6A%OO2S5P!#QL14u!#QD25Nf0!#7=$2Q!sU+!#QD05NQ4u!sJ&S5Q!#Q<'4vO2S5RQ27Q4ug03>hS5SQ4tQ4=g03@2S5TQ4sQ4CQ1jQ28O1Q!$5S'17YS5U!$1@%!$5L$!$2`;!$2]?EQ!$3a'4CO2S5VO!$2P$!s^A5VQ2FQ!$2},Q2MQ2P!$1s$!$1g$!$1^$Q1MQ1OQ1N!{9%1D!uE$LO2O2f0!$0k$S5WO3!uY3Q!uT4!u=CF!u='=!$5x'!tc=D!t`$=!tS,O4!$2@35NQ5R!xI+Q!#UX2!sE%!#;@%3!{d&!sM/5M!s5%g03A=S5X!y|%AgS5Y!zH&4S5Zg03BS!zX'!#:k+ZQ5Q!#:k/Z!|&05FQ!~Y+!~H25?!~H&S5[!#7<%!|=:!#:k<?!s/4!#:\-!#JZ32]O1S5!$+k%S5]!s,%^!#:c4_!s95`!#:v&`!#:v$ag03CZQ5Y!#UI5!sf$!#Ud8!t<$!sA,!#;N/\!sA%O4S5b!#U|;!#7C75P!#U|+5GQ!vo2!#;,2!vB1!$/d%5cO1S5dO1S5!#M?+2S5f!#4j3!#;J0aO2S5g!#;J15@O2Q5g!#;J3a!#;JAb!#;J'h!#;J/aO1Q5h!#V;W>Q31!#;J%!#7]'!#8f3Z!#;J4i!zw,45!#V;3RO2S5j!w_1!#9~$2!#9~-!{M&7!sy%k!#:rD!#=E$S5lQ2{!#:r%X!sK3!u25!#:r3X!#:r3ZO2S5mO2S5!#Au1[Q48Q5K!#rp$!t825J!t]&oQ38!#=-'S5pO4fTQ5ffSQ1sfU!#:u6XQ1;Q5YQ5EQ53O4Q5P!#;'+Q4;Q5P!#iW37O1S5q!#iJ%5q!|u%rO2S5sO2S5tQ!#;R2!#?t%5N!#?}+W!#?}1!#;j%u!#9'%v!s~$S5wO2S5x!#fH45O!#fH<!t`$2Q!s]+!#fH65O!tI%!sR%S5y!#<2'5PO2S5zQ4GQ5O!#fC65z!t0+y!#fC55zQ5s!sE45t!s5&!#ZE$5P!#f>+5rO3S5{O3S5|Q4KQ5PQ5r!#7`-|Q5y!#7`/[!zR6!{m2!z9/5uO2S5}!#4#,jQ!{I'!y8;!#fIf8!#7:+~!#7M360!s951!#7`%61!yi$62!#fD;!sd$!#7^9~!#KP&rO4S63!#7F<!vP75x!vE?!#7F2?Q!#7%/64!|v4!#7%/62O2S65!#7%2fO2Q65!#7%262!#7%@!uP$O4O2S66!#7%-!s^$66!#7%W0Q3!#b^$!#3i,!#4u3[!#7%367Q!#6a'4[!#7%3SO2S6!#wK0!#65%2O4S69!#;m,!#7+$X!s|%:!#7+D!#9#$S6;Q2~!#7+$!#L-1!u58!#7+245!#7+3[O2S6<O2S6!$;C05IQ4^Q5o!#L275n!t]&>Q2z!#9C%O4S6?O4fUQ6!yX$sfV!#f;;5}Q5{O3Q5x!#7%,1vQ5x!#7%3@O1S6@!#7%%6@!|>%AO2S6BO2S6!$h8$!#7%/22!#7+5X!#7+76D!#7+$6E!#7+$6F!t1%2S6G!#7115wQ!$Z_6!sU%Q!sU+!#7%022Q5w!sy+H!#6y+xO2S6IQ27Q5wQ5SQ5vQ5qQ5TQ5uQ4CQ!#IMp5q!#IMJ5q!#Jz,6J!#IP522Q6I!ul+H!$Tj56IQ6B!sE46C!s5&!$8:$5x!#8e+6AO3S6KO3S6LQ2XQ5xQ6A!tG-6LQ6H!#8e/\!|36!}Q2!{r/6FO2S6M!#U^+6NQ68Q!},'!zt;!#]GQ!s>-4aO1S6O!#8F4P!s95Q!#8Y&Q!{A%RQ!$MU-!#H[-!sd$!#8Y8!t:$2O3Q6AO4S6S!#8Y5!uj%!s2&!#480!vJ%6GO2!#4@%!v60!#8Y2!#8\$dO1S6TO!#8a,U!~S4!#8a0RO2S6V!#8a164O2Q6V!#8a3R!#8aAS!#8a'W!#8a/RO1Q6W!#8aW7Q2z!#6#%!$Nb4!#6R&\!#8a4X!vv,5I!sV0!#444Y!#446!#B~+S6YO2S6Z!zh-!{0&fTO2S6!{^1!#8Z%2O4S6]!#8]+!#]H$!#88$!#9ND!#w+%6^Q3V!#9N%j!sK3!uz5!#9N3[!#9N3\!#5J$_!ss05lQ5JQ6>!#Jc76!$Dv%6`Q3@!zH+S6aO4fVQ6UfUQ1sfW!#9K82TQ6MQ6KO3Q6G!#9K06M!#9K0K!#9C%1K!}$%bO2S6cO2S6dQ!#9C66Y!sQ$S6eO2S6f!#8f16F!#8f7!t'$2Q!sU+!#8f36F!sJ&S6g!#8f'6MO2S6hQ27Q6FQ5SQ6E!#8f%6D!#8f'!#7>;h!tD+g!#7>6hQ6c!sE46d!s5&!vb+!#7>+bO3S6iO3S6jQ2X!v~$b!#7>-jQ6g!#7>/]!z^1[Q!zp+!z_2!yh/!w$%6@O2S6kO2S6lO2!z}&S6m!#49%!xr:!#I3Tf!#6|0!$]k46!$]k&6!$]k$6p!#77/!#6t/n!#77;1!#}$&6bO4S6q!#Hj;!#3E76f!#Hj+6\Q!u|2!#772?Q!#7/0r!|74!#7/0pO2S6s!#7/2UO2Q6s!#7/3p!#7/Aq!#7/'t!#7//pO1Q6t!#7/WXQ3@!#3`%!#3&'!#433]!#7/4u!z,,5l!#Hj3UO2S6v!wB1!#5K$2!#5K-!z[5!#7l4Z!#7lB!#Cy$S6xO2S6yO2!#5v%S6z!$U?D!#9z$S6{Q42!#77$!#Jp1!v&8!#7725I!#773]!#3s$|!uy1;Q5nQ6`!#Jn76_!tZ&}Q33!#9H'S6~O4fWQ6rfVQ1sfX!#77<ZQ6iO3Q6f!#md/DFQ6fQ6lO2S70Q1!#md4EMS71!w2%Q6w!#6{$7!w#&1\Q6x!s1$O2S73O2S74!#Y'46e!#Y'771f0!#6h&y!vP&!se+5!se-k!se:Q1\Q7!%/$$f0!se3!#8/-7!tU'!u'+k!u'&O2S7!$}W+!u|%6Q4GQ6k!#Yz$!s>%fO2S77!s>$e!#Z:371Q77Q76!tP%5O3S78eQ78!#7{&70!s<$!$A?%EjS79!w9&3S7:g03FV!wI'!t$+7:Q75!#7t/^!z`6!|s2!zG/7!uQ$;!#4h,vQ!{W'!yI;!#jek!s;,!#~>'S7!$AU-7=O!#8827>!s95?!#8K%7?O2O3S7@g00khS7AQ79!#855!si$!#8P8!t?$!#jt8!tg$!#jt$7B!#8h<!w1774!v~?!#8h2!#H|'cO1S7CO1S7D!ud+2S7E!}x4!#8x/7@O2S7F!#8x2rO2Q7F!#8x27@!#8x@!u`$O4O2S7G!#8x-!s^$7G!#8xV45Q33!#5I$!#4k+!#5t3^!#8x37HQ!#8X'6;!#8x3VO2S7I!wR1!#74$2!#74-!#8xF[!#8xA7J!#8x$7!#C>$!#7\$S7L!#I-D!#;h$S7MQ4X!#8u%!#Rt1!v#7!#8u3l!t?%N!#8x/!%#h$7O!uy1^Q6=Q6}!#J@76|!t]&PQ3:Q4[O4S7Q!t%%RO4fXQ7EfWQ1sfY!#8{879Q7;Q6yO3Q74!#8{-0fFQ5m!{]$S7SQ!#8{2!#]}$!#8{'7J!%0O$!#6s&7K!#8x'TO2S7UO2S7V!$7F'7W!$6l1fZ!#6}%!t>%!$Ek$7YQ!sO773!sD%ZQ7W!#8I%7Z!{?%!s1$Q7ZO3eQ7YQ3mQ73fZ!#6j$!sg&!#[N&mO2Q!t6'[Q4|fZ!s5%!#7<'[!sn&!s5&S!s5&!$7J$!v8%3S7\g00j_!vH'!sd,\Q7Z!#7z/_!ye6!{u2!#7z/!vU$]!#3z+7IQ7LO4S7^Q1sQ!xK;!#7}B4!#7}85]!#774!#{=47!#{=&7!#{=$7aQ7A!$75+!%#+-7!#{;1!sA-!t:$!#7`52r!#7@&!#{60!ug%!s2&NQ!|'5!#7F%VO2!|3+!{i%!vA$!#7@2?Q!#700c!|,4!#700aO2S7d!#7017EO2Q7d!#703!#zqA7!#zq'7e!#70/aO1Q7e!#70W[Q3:!#70%!~{+!#4/3_!#704fQ!#6h'!vb+!#Ax-!#6T7\!#6TBg!~e122Q7g!#6g%h!~p+i!s,%j!#8K0WO2S7k!|-1!#6b$2!#6b-!#8K17h!#7f$!#6M%lO4S7m!#7iB!#:Y$S7nQ5G!#7i%v!sK3!v`5!#7i26;!tB%o!#7i/_!uS%p!sv06{Q3UQ7P!#Jr77O!t]&qQ2{Q5IO4S7r!z~&YQ7cfXQ1sfZ!#lA9iQ6<Q7]O3Q7V!#Ic/G_Q7V!$H#0RQ!$Gw$1R!}v%sO2S7tO2S7!#6b$!#J+1HgS7vQ1\!#\i$7iO2S7w!xJ&RO2S7xO2S7y!#I{47U!#I<8v!%@-'Q!s]+!#I41v!sf&!t4+O2S7z!#I+'7VO2S7{Q4GQ7U!#Hl4vQ7{!t0+z!#Z%2!sE$g03IE!s4$t!x>&!sO/7u!s5&2Sg03IkS7|!vd$!$H^&7sO3S7}O3S7~g03JW!sD$o!s>$!#8K+~Q7z!#8K/`!{7'!zY-7oQ!y<5!{A0wO2S80O2!yO+!y,%S81!y09!#Z2K!s2+!#ID7!$}C,S82!#8T383!s954!#8g%84!yo$85Q4hQ7|!#81%1EQ1hO1!#8Q+!si$!#8l8!t?$2O3Q7sO4S86!#Hs;!#4o-!}k27y!}\'!#3j+7kQ7l!#Cc$!v]&!#8g2!#8j$C!uO-2S87!}34!#8l/85O2S88!#8l2cO2Q88!#8l285!#8l@!uc$O4O2S89!#8l-!s^$89!#8lV5IQ2{!v%%6!%7L3!#52'`!#8l38:Q!#7112wQ3U!sp%!#8zI]!#8zA8;!#8z38;!#8z$8<!#8z&8=O2S8>O2S8?!#8}0XO2S8!%7?0!#7v%2!#7v-!#8}18<O2S8AO2!#7d&8B!#IhD!#<N+39!#Bh$!sH2!vn5!#8z3^O!#[\2`!sG%!u6/M!sp3]Q8!$q}$8CO2Q7q!#K377p!w^&~!#;M%O4S8DO4fZQ87fYQ1sf[!#Is9|Q80Q7}O3Q7y!#93'1Q1\f\Q1ZO2S8E!s6$mQ1Tfa!z-9!yB8!u_/0!v$,!x3,8@Q!wA'!tz>!#8q%g03Ka!ta$!#}1d!%VR'Z!#}1EOQ1N!%cV$!$GX&3!%S]'Q8EO2Q1OQ8EQ!%d=&3LHQ1\f]!sZ&faf`f_f^f\f[fZfYfXfWfV!%a1+Q8CQ8>Q8AfM!%Q]'GfF!%QN'!%QL'!%ew$SQ1Tf1Q1HfbQ1UO2Q1]f^O1O4Q1^Q1_Q1aQ!%dY-cQ!%cz&cQ!%cQ$Q1kO3f^f2O3Q!%c?$_f3O!%c?&4O2fBQ1\fc!xj&Ff5f4!zK&!~A8c!~AA!$$;%f6Q24Q11Q8FO2f3f2f1f0O:i2<3MI'!xP$<i2=2WM!s2$=i2>2MU!s2$>i2?2V!sJ%?!s+$!%XJ$2OUi2@3OPB!w]$@Q7xg03M^f\!ur$!y:22:!y5,<!y59!%\Ah!yq'EQ4BO1S8G!%]M,O8!y};!uH$9!sk$QQ1MQ!%ZI&!se$!%ZI2]fAO2!zJ&2O6OBi2A3sfE!s9$AOB!s-[!s@;!~Z&UQ1nQ1o!zw&!%YI/fEQ1w!%Y?2f<Q1q!%S[$f8OJfN!#E''O5O2fMQ1sfO!~G/ei2B1K!v%$Bi2C2MI!s2$Ci2D2SB!s2$Di2E2WF!s2$Ei2F1V!s1$Fi2G2R!sI%Gi2H3SP!s3%Hi2I3SP0!s3$Ii2J3x3!yU%Ji2K3x3!s@%Ki2L3x29!s3$Li2M3x!wZ&Mi2N3x1!s@%Ni2O3x1!s@%Oi2P3x17!s3$Pi2Q3x16!s3$Qi2R3x15!s3$Ri2S3x14!s3$Si2T3x1!#5%$Ti2U3x1!#72$Ui2V3x1!tj%Vi2W2x!tB%Wi2X2x!tA%Xi2Y2x!t@%Yi2Z2x!t?%Zi2[2x!t>%[i2\2x!t=%\i2]2x!t<%]i2^2!%am%^i2_2fc!s2$_i2`1!vo%`i2a1m!s1$ai2b1v!s1$bi2c3raw!s3$ci2d4cfgl!s4$di2e3cfg!s3$ei2f3SP!sq%fi2g1Q!s1$go").
Qed.

(** ** tr_LH: the loop head target_run+0x39c: budget test, dsl_frame_hdr (a leaf: no stack), nbits := 0, budget++, dispatch on
    raw == 255. Entered with x10 = 1 and x27 = 255. *)
Definition l0_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Lemma l0_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> mv_budget v + 1 < 2^64 -> vmc_wf (l0_vmc v payload).
Proof.
  intros v payload WF LE B. pose proof (hdr_post_wf v payload WF LE) as W1. unfold l0_vmc.
  pose proof (wf_budget _ W1) as R. cbn in R. unfold zu64 in R.
  destruct W1; split; cbn in *; try assumption; unfold zu64, zu32 in *; lia.
Qed.

(** r2 footprint: dsl_frame_hdr's (V+16, V+40), budget (V+72), nbits (V+580) *)
Definition lh_fp (SPF : Z) : list (Z * Z) := [(SPF + 536, SPF + 560); (SPF + 592, SPF + 600); (SPF + 1100, SPF + 1104)].

Lemma tr_LH : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 ->
  VAT psegs m (SPF + 520) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> hdr_pre (SPF + 520) v payload ->
  mv_budget v <= mv_step_max v ->
  (* exit 1: budget exhausted -> dsl_unreached target_run+0x3c00 with x10 = 1 *)
  (mv_step_max v <= mv_budget v ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs))) ->
  (* exit 2: a VM frame (raw = 255) -> target_run+0x3c8 *)
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v -> hdr_raw (mv_prog_len v) payload (mv_pc v) = 255 ->
     VAT psegs m' (SPF + 520) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload ->
     munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_VOP_HEAD) fc None m' (seg_rom psegs))) ->
  (* exit 3: a library op (raw <> 255) -> the dispatch target_run+0x400 *)
  (forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word), mv_budget v < mv_step_max v -> hdr_raw (mv_prog_len v) payload (mv_pc v) <> 255 ->
     VAT psegs m' (SPF + 520) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload ->
     munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_DISPATCH) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_LOOP_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE BUD K1 K2 K3. unf. unfold P_HDR_RA in *.
  pose proof PRE as (WF & _ & _ & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (munch_refl (lh_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold lh_fp in MU.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  vat_open V.
  (* ld step_max ; ld budget ; bltu budget, step_max *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_budget v) (mv_step_max v)) as [BLT|BGE].
  2:{ br_f Br. clear Br. zstep. apply K1. lia. }
  br_t Br. clear Br.
  (* addi a0 = &V ; jal dsl_frame_hdr *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 520) v) by (vat_close; exact V) end. clear V.
  call (P_dsl_frame_hdr_spec (SPF + 520) v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. try clear PB. rename PC into V. rename POST into PB. rename MI0 into MI.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
  vat_open V. unfold hdr_post_vmc in V. vmcbn_in V.
  (* ld budget ; sw nbits := 0 ; addi ; sd budget ; bne raw,255 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (hdr_raw (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
  - br_f Br. clear Br. rewrite E255.
    eapply K2; [exact BLT| exact E255| unfold l0_vmc, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.
    eapply K3; [exact BLT| exact N255| unfold l0_vmc, hdr_post_vmc; vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
Qed.
