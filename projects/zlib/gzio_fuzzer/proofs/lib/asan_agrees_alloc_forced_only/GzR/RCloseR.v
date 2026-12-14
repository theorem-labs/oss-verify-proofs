(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import RLook.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RCloseR () := KReplay.lz_vm "#$YeI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00C!sH15Logic8eq_ind_rC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addi!udA3Sem2w0C!wd@9bv_signedK!x4D1!x4>Z02!t7ADZ_to_bv_obligation_!v|3!vZ%2eq0!u+B7!ss&!t_@3C56Stdlib6ZArith6BinInt1Z3add!sa@!u`-!tg21!tgA;bv_un!vo%!xii3Lib4StepD!s~'_!vh'add!xpE5alu64K!sN@5Instr5aluop01!|RI4sext!{Dy8alu!{F%!v`l8StepFast;sf_evt_step!t,m5Image5psegsI!v]:?!s<2>!vm$!sE+=machine_state00!|%:x00!u,m6MState2MS!v%nFrame3mkR!tvt6ret_pcK!#79B2!zUy7seg_rom!|ZHinstr08K!|ZItree02!sSO1!u|D!}~<!zGB:fetch_word!#;C;4bool!#=l-!sF82!tPZ8is_ecall!tN=prod00I!wPM!|^-!#8>5!u@>!t8$!#5jBDecodeC:d!s-$_any!#4iu8sf_congTK!vuY>!#3h&result01!{/N5!sRG;branch_cond!#9=J6bv_eqb!vM~!#=HA6!#<7%!tOu<sf_!v0&pc!#>KmExec3evt!}4B1!#A5<eqb!#9U73and00!s^<6eqb_eq!vnFnd!sKEnot!#F>F1!#A}q@!#At&lit_self!ue<7add_0!#I9z9b_addsext!}=N4!y]r8evt_done!#Fn9x01!#LM73not!vV=eqb_neq!s`89False_ind!sf<>pow_pos_nonneg!sN<2l!tR=2le!{e=pow!{e84True!{f>:pow!tc&!}2=list01I4!sj&9micromega:ZM!s1';!t#%!x-$!#Cp3!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKin!#>n=uni!t\?4kind01!t|F7!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!#Bo=!us%!uSG3!v~<8B!sJ&C!yo@CZ!sT$Checker_sound!sXA=!sX0C!yc<4f!xN5!|D%5!~0$!#K]kGzR7RCloseR:GZ_CLOSE_R!#8Sq8rw_cells!s~i2Gz5GzRel7gz_head!s}l6GzDefs=GZ_STATE_SIZE!#50<opp!tIs7GZ_READ!#7t76!#]}$!wdm7ZBridgeBinr64!#YA'_lit!t3u6zr_lit!#6^?2!#3#D3!sIE2!#3JH5!spE!#5VF5!t<I3!#N]Y=ov_read_bytes!#5M;3nat!#f4-!sE7!#HjA:bv_extract!#`==N!#RIL6BvBase@le!u3%_to_wor!{#n3Mem4sx32!sym5Cells6c!w5%!s}r4cell02!uwq3le4!sxq@sext!xz'_!t,p!#J4$!#8_&!{@%at!#CgA2I!wNx0!xMy5!#7c+5Lists7ListDef6firstn!tDy1!tD;5skipn!|/s7cell_atI!#3x?0!tEs5csize!{Tq2wa!#T3<of_na!#;Tm!#WV/load_goal!#QKM6!sRHmsize03!u-v?sf_install!u6$I!#VTC4core00K!sOJ!#]aI9bvmap_se!wcw7sf_refl!t%i!#W325v_lui!z2=shiftl!#y@Dconca!#rty5b_lui!zVN1!tVy7!#|j$w!#vyH32!sNFlow3!#nszw!t|%!vVN;!#fjS2C!#;t;negb!yn=modulo!|=m!#s/%A!#JV-_wrap!#L+75proj1!#RR'4Bool!s'$=negb_true_iff!sG6>!sG$f!#]a$!sH-!#H>+9SatDivModCZ_mod!#[~%!#]jB7div_mo!#^[<3mul!sC=div!sC<=mod_pos_bou!#ZI=:comparison!#o}=!sL/2!#as7!#_3$!#f<m9LiaTuning9zify!#c=%!w?4!#_M:3!#M'C5Psatz06!sOK4!#Nl=3Pol!#\$E!sp&2!u>N!sRO1!#R9?!#QnE!#QGE6!xPi1P6Z_dkit7sx32_wzC:!yOh!#\=,6!s,%9gcr_fram!#C;m!$%'%stk!}R=sub!#DTp7mem_inv!u=s:munch!#?Tm!v@-iv!szt5!t}$!u{twmono!u{x5!t%$!#@'{sltiu!zE=b2z!sC=ltb!$<#Abv!#<>$!v2l!#_s&;!u0&_b2z!$9dM5!vfy9alu!vh&9!#46r:gcr!$&b%!#5;{<gcr_err_par!#H^y4v_or!ya>or!x5N9!try6alu_!tWJ!#F{$:!#R'M!#\sm!#R'/load8_direc!#PYv=sf_addr_ztobv!$KE;trans!sD87f_equal!#m%;sym!y/<9add_assoc!uQv6!uQ$1!#7Xr;stk_release!#AHD!y,n!#\Q$:!#bx$size!#K05;ZifyClasses;rew_iff_rev!sQB5mkre!x198!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#K173and!#K0k!#6J,<!#7O%_bits!#7Q{B!#7Q-_cases!#9juPC_GCR_FST".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_CLOSE_R : Z := 0x207d4.
Definition PC_GCR_IEND : Z := 0x20818.   (* return from inflateEnd *)
Definition PC_GCR_FOUT : Z := 0x20820.   (* return from free(out) *)
Definition PC_GCR_FIN : Z := 0x20828.    (* return from free(in) *)
Definition PC_GCR_ERR : Z := 0x20850.    (* return from gz_error *)
Definition PC_GCR_FPATH : Z := 0x20858.  (* return from free(path) *)
Definition PC_GCR_CLOSE : Z := 0x20860.  (* return from close *)
Definition PC_GCR_FST : Z := 0x2086c.    (* return from free(state) *)
Definition GI_CLOSE : Z := 0x2c494.

(** gzclose_r's result from close's result [rc] and the last error [err]. *)
Definition gcr_result (rc err : Z) : Z := if rc =? 0 then (if err =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK) else Z_ERRNO.

(** [err == Z_BUF_ERROR ? Z_BUF_ERROR : Z_OK] as the code computes it: [((err + 5 != 0) - 1) & -5]. *)
Lemma gcr_err_bits : forall err, - 2^31 <= err < 2^31 ->
  wz (Z.land ((Z.b2z (0 <? (err + 5) mod 18446744073709551616) + -1) mod 18446744073709551616) 18446744073709551611)
  = wz (if err =? -5 then -5 else 0).
Proof.
  intros err H. destruct (Z.eq_dec err (-5)) as [E|NE].
  - subst err. apply bv_eq. rewrite !Z_to_bv_unsigned. vm_compute. reflexivity.
  - assert (P : 0 < (err + 5) mod 18446744073709551616).
    { destruct (Z_lt_le_dec (err + 5) 0) as [N|N].
      - replace ((err + 5) mod 18446744073709551616) with (err + 5 + 18446744073709551616)
          by (apply Z.mod_unique with (-1); lia). lia.
      - rewrite Z.mod_small by lia. lia. }
    apply Z.ltb_lt in P. rewrite P. rewrite (proj2 (Z.eqb_neq err (-5)) NE).
    change ((Z.b2z true + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l. reflexivity.
Qed.

(** [ret ? Z_ERRNO : err] as the code computes it: [((ret == 0) - 1) | e]. *)
Lemma gcr_res_bits : forall rc e, - 2^31 <= rc < 2^31 -> (e = 0 \/ e = -5) ->
  wz (Z.lor ((Z.b2z (rc mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) (e mod 18446744073709551616))
  = wz (if rc =? 0 then e else -1).
Proof.
  intros rc e H He. destruct (Z.eq_dec rc 0) as [E|E].
  - subst rc. destruct He as [He|He]; subst e; apply bv_eq; rewrite !Z_to_bv_unsigned; vm_compute; reflexivity.
  - assert (P : (rc mod 18446744073709551616 <? 1) = false).
    { apply Z.ltb_ge. destruct (Z_lt_le_dec rc 0) as [N|N].
      - replace (rc mod 18446744073709551616) with (rc + 18446744073709551616)
          by (apply Z.mod_unique with (-1); lia). lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite P. replace (rc =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
    destruct He as [He|He]; subst e; apply bv_eq; rewrite !Z_to_bv_unsigned; vm_compute; reflexivity.
Qed.

Section CloseR.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation head := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                strategy reset skip seek err msg pad0 pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x60000 <= lo.
Hypothesis Hmode : mode = GZ_READ.
Hypothesis Herr : - 2^31 <= err < 2^31.
Hypothesis Hfd : 0 <= fd < 2^31.

(** gzclose_r's frame: s2, s1, s0, ra. *)
Definition gcr_frame (m : mem) (sp ra s0 s1 s2 : word) : Prop :=
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra].

(** At a callee's entry from gzclose_r (s0 = state; s2 = the error part of the result, once computed). *)
Definition gcr_at (W : list (Z * Z)) (ret pc : Z) (x18 : word) (args : word -> word -> word -> Prop) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom psegs)
    /\ args a0 a1 a2
    /\ gcr_frame m' sp ra s0 s1 s2 /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma gcr_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegs (fun ms' => exists a1, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RCloseR ()) [] "#$8@p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%yg002;Q!tn$2gS1:!te$!t]&;O1S1<Q19O2Q10Q11Q!td%=O1S1>!sc%3LS1?!sD'!u1$O1pB1000g003nS1@!sN%4LS1Ag005iS1Bg006NS1C!s[$!v$%:!tD+D!s,%Eg0076S1FQ!s1%YS1G!sP'!s%>!sk$!sh%H!s1'!s7'IO1S1Jg0087S1KQ1EQ1JO2O3S1LO2S1MO2!tz%8jS1NQ19f0g009DS1OQ18g009j!v</PO2S1QO3i201bpB0120S1RQ!ug$Q!sY':HS1Sg00:eS1TQ1MO2O2Q1Rg00;CS1U!sQ$QO2Q!t>$Q1QQ1QO3eS1V!sh%Q!sc$;]S1W!s4$!s:%TO2S1XO2S1Y!sy&g00<GS1ZQ!t3'6g00=kS1[g00>SS1\Q!w<$??S1]!uo$8Q1LO3O3S1^g00?jS1_Q1B!sA$LO3O6!t`'^!tc$9eS1`O3g00AIS1ag00BhS1bg00D>S1cg00EES1d!yl'NQ1cf1g00E_S1eg00G3S1ffSfRfQfPfOfNfMfLfKQ1Qf0fIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6OOf5g00HGS1gfSO1f4g00I_S1hQ19O1S1if3g00JAS1jQ1bO1O7O3i212a1!wd$1O2i223ms'!s5$2S1kQ1f!t_1fJfIQ1X!t_If5f4OOf3!w]'G!{2-!s+/!s%/7!zR3l!s5-2S1mf2Q1if1Q!u:&Q1FQ1=!t&$:!sy'2!s/1:!s81!s%8I!tA/n!tR1O1S1o!s95pQ1K!tI$p!|1%qg00K_S1rQ1\!td$<!td';O1S1sO1S1t!sZ$!s?%oO1O2O3!sQ'T!sA-n!sA'LO4S1u!s:$4O1S1vQ!yD$LKS1w!y_$!s+?g00M8!xi&xg00MeS1yQ19f4O2Q1xO4Q!s5%DO2S1z!s8/KO2S1{!sr'x!s<&<!s]&S1|!sP+OO2S1}!tJ1!sV'@!sV+~!s8%!~$$S20!sO38!sO'21O4!t%+!sR$2!uS7!s^'B!s^+3!s8&IO2S24!sN3:!sN+5!t++MO2S26!s~9>!sV+7!s8&FO2S28!sN36!sN&O4S29!u0%i!wY=!s\'C!t++:!s8&JO2S2;!sN3;!sN+<!u++NO2S2=!s~9?!sV+>!s8&GO2S2?!sN37!u++O4S2@!s<&PO2S2A!u-?A!t-+B!s8%Q1XO2S2C!sO39!sO+D!u/+LO2S2E!t#9=!sV+F!s8&EO2S2G!sN35!sN+H!u4%O4S2I!#3e5!~L%lO1S2J!}f+2KO2S2L!#3E1O7Q1UQ1?Q1>O1S2M!t9$>Q1qO2S2NO2Q1NQ2Mg00NGS2OQ1bQ1mO2Q2NO3dQ1Ug00OIS2Pg00OiS2!zq$R!sZ$Pg00PIS2SQ1qO1Q2Q!sW%Q1?g00QIg00QiS2Tg00RUS2UO2S2VO1S2WQ1yQ2Vg00S3S2XQ2TQ2UQ1uQ1vO4O2S2Y!tc&Wg00SSS2Z!t/&YO3dg00TDS2[!vU$9g00U`S2\Q1cQ1e!zW=!s+$2HQ2G!~b%2EQ2FO4S2]Q!y$+!xb'f0O2S2^Q2D!}`-RO2S2_Q2@!{hE!#3m$S2`Q1{Q!#3N$!#3D'!#3+%fHO2S2aQ!~k&!~a223Q2CQ!~#$26Q!},%S2bO4f4Q2Lf3Q1if2!xL,O2i231tpB0123!#=C$f0O5Q1a!x:$kQ!yW$!y,4!#9L92!#9[6!#9O1!#9d=;O1S2c!zP,d!#9E,2e!#9V0!s$5S2f!#9h%2fO2O3S2gg00Vhg00WT!#9g+2cO1S2h!#9D+!t$$!#9_8!tP$!sA'1!u+$!#E3$2i!#=D3sO1S2j!t[,kQ1KQ2iQ2k!t[%lO4S2mQ1vQ1e!vt&P!zC%XFS2n!}X$XQ1XO3S2o!#>P6:!vc4!s2+6!v$3p!s51!}d$r!s{6!~^/sO2S2tn010!s#$20000S2u!~o8!~g+2gO2S2v!~g'Q!~b%2LO2Q2vO3dQ!~M'Q2SQ2g!~H/!~%'Q!}|+!v=$!}|%w!}|'Q2Z!s^&w!}w%Y3!{M$!}l=!}M220!}C'!}9-!{w%f0!{v841y!{v$4!wh%Q!wc,BO3g00ZOS2xQ18Q2LQ1]Q2i!s2$lO3O3Q!s?,!w2%vO2O3!vr-101Q2ug00[4Q2oQ2KQ2qQ2sQ1v!yB$l!v7$UQ2qO2!s1'sO2O9O!sU%P!s;$Pf0!v=&PQ2of0O3S2y!s3$yg00\TS2z!}t$cQ!#Gx2!vP$ffWfVfUfT!#Gv+!#Gn$!#F@'!#F=@OOf9Q1gfWO1f8Q1if7!v^-3!#GQ&!#GJ$!#6WE1Q2a!#6W$1}Q1~!#64'SO2S2!#BC&2`Q20Q1|!#6T,UO2S2|!#6F828!#6F%}Q26Q27!#5~-23Q2;Q25!#;h$!#77A2?!so&~Q2=Q2>!y]%!so&:Q1{Q2<!tb-TO2S30!sq:!#95$S31Q2CQ2FO4!zf14!zf&O4O4f7!z:%f1Q2rQ!}L3f6Q1if5!w</i251KpB1125f1!y1+g00]gS32O3!yc&1T!yO&UQ1TQ1YO3S33dS34Q33Q1@!s>$Y!s+$!#=9%^GS35f0f0O2S36Q32O3i261z!xL$6f1Q1Tf0!#OS$2PQ35!s}$!u|$7!sS$!{$$Ug00^dS38!sM+f1!sx%9!sK%!t`$f2f1O3S3:!#UT$S3;!s>&1!{H$3<!sd,2f1O2S3=!sd$S3>!sX%Q3>!sX&3f!s>$?!#VF'_?!t@%f1n20!vj'1!vk$000i271m!uH$7i281n!s1$8!u1%Q3;!vu$7!s+$8f0!uX%!ty%@!vj-TO3S3A!#Tl&AQ1QQ1CQ1EQ1F!s+$!#9M$E!v<$O3S3BO2S3CO2Q!#UI0Q1SQ1PQ3C!#U?%Q!#Tx,Q!#Ts%QO2!sG+Z!sT+6Q1[Q1\!tG$!#TQ&3BO3S3DO3S3EQ1_!sB$E!s<$!#TO'3EQ1`O3!#>0&!#3:;[fZfYfX!#3B+!#3:$!#R\3!#3B8OOf=Q1gf[O1f<Q1if;!z|,S3F!#3=4!}I;!s+%|Q2E!#Bk%{Q2`!}6+WO2S3G!}04!#3f$S3HQ20Q1~!}g-YO2S3I!}g:;!s]&JQ22Q23O4Q!#3v'2}!~n$7O4S3KO4S3LO4S3M!#CeB{!sx&NQ2_Q2:!tU+VO2S3O!t&'~Q1}Q2>O4S3PO4S3Q!sL&XO2S3R!t{:4!t%&SQ2CQ2BO4Q!#47'31Q26!#F2$3T!#3g%;Q2rf:Q1if9!#V%J!#CC6!#A$+!#?,%3U!s71O1S3V!#Bv%3V!{a%WQ!#U[-!#Bj-!sd$!#Bj,!#Uf't!s<$3BO4S3X!#A{%!uS&!w;-3QQ!v>23SQ20!v,$S3YQ30Q!uw-!#M,5!#AK$!#At/O2S3Z!vH2!#A;13!z5$[!#A;2rO2Q3[!#A;23W!#A;@!uU$O4O2S3\!#A;-!s^$3\!su$!#L/%Q!#L&JFQ26!|=%30Q31O4Q3RQ3Y!z=+ZO2S3]Q3QO4S3^!#;YB!}02!|~+3HQ2A!|m&S3_Q!|f23JQ2^!|U+3K!wN&<Q3Zf;Q1if:!#Be-!#KX%3E!#KX'!#6W%fYQ!#65$!#4O$9g00__S3`Q18f0g00`DS3a!#dj$`iO2S3bO3Q1gfZO1!#3l%0!#;0&WQ18!~`%c!#;:%19Q!sp$!y2%f0O2Q!ss$!yB-3!z`$2S3d!s~36!tr%fY!tj+!ss%f0Q!sS50Q!#f;%gfYO1O!#f?'!s5$!s<'3e!tG&3cO2g00aN!s=$6Q1SQ3cQ1T!s<$bnQ3c!s=$2x!uH$Q!#8@$eg00cOfY!#8A4!uY$3eQ!v:'!tA$9e!#8TE\!#8V2!#8T$R!#8VHOOf>Q1gf\O1f=Q1if<!#Dh<S3f!yO'!zP-!ym90!ym$S3g!yp/S3h!ys7!#5<3!#d942!#e=%S3i!#4{4j!#4{&j!#4{$kg00do!#PK5!sc$!#4z,!yR%!#cL,!y`%3!#=;%l!#5+%!u+$!yA%!{}4S3m!#4#0kO2S3n!#4#13ZO2Q3n!#4#3k!#4#Al!#4#'o!#4#/kO1Q3o!#4#W7Q2=!#34%|Q2}O4Q3IQ3g!#4#'[O2Q3_!#HTD!#4l4!xk&SQ22Q2BO4O4Q3]!y/1N!y/$:O4Q3OQ3P!y+'pf=f0!#?k3!#3x+!|'$!|X%Z!|X$Q!#3I,f0O5g00e[!w/$fQ3mg00g3Q!|:-!x3$p!#@}<Q!#@}+Q1Q!~e$!vi%f!#B@2fR!#r/$!#BAHf=OO!yQ=O2!uv$Bi293sfEpB2129OB!s-%!s+$5i2:1H!s1$:!s7%!s2'0125!y^'o!yY$Q!#JP9Q36!sF$!#J=97!sc%!#H#%!#J,'9!s=$g00gMS3qQ3:!#xP&S3rQ3qQ3<O!#LB&3=!sR$S3s!#Ij&s!sH$?!#y',gf!#Ic>!ti$4i2;1x!s1$;!t]'rpB1124!s+$;Q3@!s~$AO1g00hGQ!#SYB!x%7f0!x$h!#SYT<!#E@&!#E='!#E3-20Q2>!|@%!#Ac4A!#Dj'!#A`$!#6y,LQ!#H%13HQ2C!#Ta$!#TW/E!#TW%O4O4f:Q2tf9Q1if8!uJ/g00hf!#B[&!#{W$3t!s6$HO1S3uO2g00iNS3vQ1TQ3t!s6%jS3w!s6$uO2Q!sA$g00jFQ3t!s9$S3xO2!xv%!y5'w!se'S3yg00jcS3zg00k?!sZ%f!#<~$000i2<2Ha!w%$<Q3yQ3z!sc'!sz/12<p-0g00kcg00lCS3{!y8$loQ!s0&mOQ2U!s0%m!s0'nKg00noS3|!s8'oZS3}g0109S3~Q3~g010YS40g0119Q!sN&Q3}Q!sD$Q!s?%]!s?:2AQ2Ug012l!#QC$O2S41g013OQ41O4g0146O7O6Q1hQ3~O1g014V!sr7f2O6O8g015:!sE+40O2g015\f0f!#]&$PQ32!#\n&g016Nf0f2O2Q32O3dg017:!tU%f1O3O4i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__p!#|`$@p-0Q3Ag017YS4!wL&f1!wT-@f0Q42f3O2i2A7__arith!sp$Ai2B7__sat12!s7$Bi2C!s7&3!s7$CO2!#5>0!#5J2n0112001!#`F$f0O1!sJ-0OB!#6=&!~{D!#AU3!~{%!#~cIOOf4Q1gfRO1!#c64!~{7f!#3}4Q1X!$#xJf3OOf2!$,W&186O2f1Q1if0!tE/e!t>$7i2D2fc!s2$Di2E1F!s1$Ei2F2t6!s2$Fi2G2t5!s2$Gi2H2t4!s2$Hi2I2t!u5%Ii2J3s1!xc%Ji2K3s1!#7O$Ki2L2s9!s2$Li2M2s8!s2$Mi2N2s7!s2$Ni2O2s!t<%Oi2P2s!t<%Pi2Q2s!t<%Qi2R2s!t<%Ri2S2s!vO%Si2T2a!sn%Ti2U2a!sn%Ui2V2a!sn%Vi2W2a!sn%Wi2X2a!sn%Xi2Y2a!sn%Y!s+$1i2Z2s!u=%Zi2[2s!u<%[i2\2t!sP%\i2]2t!sJ%]i2^2t!sJ%^i2_2tp!s2$_i2`2g!s2%`i2a2s!s2%ai2b2r!#4S$bo").
Qed.

(** Not a read state: Z_STREAM_ERROR, nothing written. *)
Lemma gcr_notread : forall (md : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (gz_head have nxt pos md fd path size want inp outp direct how start eof past level
                              strategy reset skip seek err msg pad0 pad1) ->
  A + GZ_STATE_SIZE < 2^63 -> - 2^31 <= md < 2^31 -> md <> GZ_READ ->
  evt psegs (fun ms' => exists a1 a2 a3, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RCloseR ()) [] "#&+9p%1p%2p%3p%4p%5p%6p%7p%8p'2g00RUS10g0000S11g000SS12g0011S13Q!s%1g001VS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%yg002;Q!tn$2gS1;!te$!t]&<O1S1=Q1:O2Q11Q12Q!td%>O1S1?!sc%3LS1@!sD'!u1&AO1pB1!uv$Bg019Sg00BhS1Cf0p,1Ag01:kp,4havep,3nxtp,3posfQp,2fdp,4pathp,4sizep,4wantp,3inpp,4outpp,6directp,3howp,5startp,3eof!se$stp,5levelp,8strategyp,5resetp,4skipp,4seekp,3errp,3msg!sb$d0!s,%1OHO4g00iNS1Dg00:HS1E!u6&<BO2g00jFS1Fg007YS1G!vX/HQ1GQ1;!s%1!sB&I!s,%JO1S1KO1S1LO2S1M!sw$^dS1Ng00ijS1Og01=`Q1FQ!su&!sX$PO2S1QO1S1RfSO2Q1DfSQ1QO2!sf$gMS1Sg008jS1TQ10fTg01>=O3O1g003nS1U!w}%4LS1Vg005iS1Wg006NS1X!x2$!zW%!t},YO1S1ZO1S1[g0076S1\Q1[Q!uf&!uY2KO1!s$,S1]O1S1^g0087S1_!s]$^O2O3S1`O2S1aO2!zC$TQ1:f0g009DS1bQ19g009jS1c!vq/dO2S1eO3i201bpB0120S1fQ!uG$Q!s\$Q1Eg00:eS1gQ1aO2O2Q1fg00;CS1h!sL$eO2!t<%Q1eQ1eO3eS1i!sc/;]S1j!s4$!s:%gO2S1kO2S1l!sy&g00<GS1mQ!t3'6g00=kS1ng00>SS1oQ!vo$??S1p!uh$9Q1`O3O3S1qg00?jS1rQ1W!sA$`O3O6!t`'q!tc$:eS1sO3g00AIS1tQ1Cg00D>S1ug00EES1v!}q'!s/5TQ1uf3g00E_S1wg00G3S1xfYfXfWfVfUfTfSfRfQQ1ef2f1f0fMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<OOf;g00HGS1yfYO1f:g00I_S1zQ1:O1S1{f9g00JAS1|Q1CO1O7O3i212a3!wl$1O2i222a2!s4$2O2i232a1!s4$3O2i243ms'!s5$4S1}Q1x!tw,fPfOfNfM!wU%p,1AO2S1~!u'Ef;f:f9f8OOf7!x:'G!{B-!s+/!s%/8!z|-20!s,%!{8-O2S22f6Q1{f5Q!ue&Q1\Q1>!~N-!t3/3!s;-!s8+!s%8]!tH/3!tA-!s9&4!s955Q1_Q1>Q25!|b$26g00K_S27Q1o!td$=!td'<O1S28O1S29!sZ$!s?$!sy$2O3!sQ'g!sA-3!sA'`O4S2:!sn$5O1S2;Q!yo$LKS2<Q1:Q!s+@g00M8!y<%2=g00MeS2>Q1:f8O2Q2=O4Q!s5%HO2S2?!s8/OO2S2@!sr'=!s<&@!s]&S2A!sP+SO2S2B!tJ1!sV'D!sV+C!s8%!~`$S2D!sO3<!sO+EO4!t%+UO2S2F!uS7!s^'F!s^+G!s8&MO2S2H!sN3>!sN+I!t++QO2S2J!s~9B!sV+K!s8&JO2S2L!sN3:!sN&O4S2M!u0$1{!wY=!s\'G!t++N!s8&NO2S2O!sN3?!sN+P!u++RO2S2Q!s~9C!sV+R!s8&KO2S2S!sN3;!u++O4S2T!s<&TO2S2U!u-?E!t-+V!s8%Q1~O2S2W!sO3=!sO+X!u/+PO2S2Y!t#9A!sV+Z!s8&IO2S2[!sN39!sN+\!u4%O4S2]!#3h5!~L$2!}[$^!}f,_O2S2`!#3E1O7Q1hQ1@Q1?O1S2a!t9$?Q26O2S2b!#:N$2ag00NGS2cQ1CQ22O2Q2bO3dQ1hg00OIS2dg00OiS2!{E$f!sZ$dg00PIS2gQ26O1Q2e!sW%Q1@g00QIS2hg00QiS2iQ10O2S2jO1S2kQ2>Q2jg00S3S2lQ!sD$Q2:Q2;O4O2S2m!ta&kg00SSS2n!t,&mO3dg00TDS2oQ!#E0&U`S2pQ1uQ1w!zU=!s+%\Q2[!~`&YQ2ZO4S2qQ!x~,!x`&f!tx$rQ2X!}^-VO2S2sQ2T!{fE!#3k$S2tQ2@Q!#3L$!#3B'!#3&%fLO2S2uQ!~i'!~_2GQ2WQ!}}%JQ!}'%S2vO4f8Q2`f7Q1{f6!xJ,O2i251tpB0125!#=y$f0O5Q1tQ1CQ1}Q!yU$!y'4!#9J93!#9Y6!#9M1!#9b=<O1S2wO1S2x!zQ'y!#9F-z!#9Y2!s$3S2{!#9i&{!#9i$|g00VhS2}g00WT!#9k+!t5%~!#9H,z!#9c<y!sA-2!u2$YO1S30O1S31!#=N228O1S32!ta+33Q1_Q31Q33!ta$34O4S35Q2;!z3$!v}$d!zL%XFS36!}_$~Q1kO3S3!#>Z7;!vl4!s2+7!v-238!s519O2S3:!s{6!~e-3;O2S3<n010!s#$20000S3=!~v8!~n,|O2S3>!~n'Q!~i&`O2Q3>O3dQ!~T'Q2gQ2|!~O/!~2'Q!~,+!v=$!~,$3?!~,'Q2n!s^%3?!~$%Y3S3@!{Y$!}x>!}Y2D!}O+!}E-!|'$f0!|&861y!|&$6!wk%Q!wf,WO3g00ZOS3AQ19Q2`Q1pQ31Q19Q34O3O3Q!s?,!w5$2!vv$BO3!vx-101Q3=g00[4S3CQ37Q2_Q39Q3;Q2;!yK$4Q1h!v1$!x%$D!s4';O2O9O4!sX$!vc%df0O2S3E!w+&37f0O3S3F!s3$Fg00\TS3G!~4$uQ!#HsDQ1wQ1xf]f\f[fZ!#Hq+!#Hi+!#F{'!#Fl<OOf?Q1yf]O1f>Q1{f=!v|-!#HL'!#HF&!#H@&!#H9$!#79EEQ2u!#79%BQ2C!#6n'WO2S3!#@r't!xe$A!#76,YO2S3I!#7$9L!#7$$3JQ2JQ2K!#6`/GQ2OQ2I!#<H$!#7qBS!so&KQ2QQ2R!z3&!sE%NQ2@Q2P!tb-XO2S3L!sq:!#9o$S3MQ2WQ2ZO4!{<1H!{<&O4O4f;!zh%f1Q3:Q!}}3f:Q1{f9!wL/i271KpB1127f1!yS+g00]gS3NO3!z0&1g!#QQ%0Q1gQ1lO3S3OdS3PQ3OQ1U!s>$l!s+$!#=q%^GS3QQ!#Qc%~O2S3R!z`%SQ3NO3i281z!xX$8f1Q1gf0!#Pw$2dQ3QQ3R!#R9$3T!sS$g01?US3!t4$3R!t4+Q3Qf!th%S3V!sO$!sw&!#Zd&@1!s/&AV!s/%0hfS3WQ1HQ1LO2S3XQ1D!uF$HO2S3YQ1O!s4$LO2!s?'MO2!#[q$!#[w%3Z!sK'!sY$[g00jcS3\g00k?S3]!t&%f1!tZ$000i292Ha!tf$9S3^Q3[Q3\!si'!t'/!sF$_Q!tl&GQ18O1S3`O2Q!tf+!s4$!tf&FQ1H!s7$S3a!tq1!t1&!tY%3`!tY,!tS%!tP0!sb0!sC$!tM%PO2S3b!tH,1P!tH,Q!v03c!t@01P!t@3S3d!um1Q!um3eQ10g00kcS3fg00lCS3gO1g00loS3hQ!s3%1BoS3iQ10f1O2S3jg00mmS3kQ10!sR$nKS3lg00noS3m!s;'oZS3ng0109S3oQ3og010YS3pg011]S3qQ!sQ&Q3nQ!sG$Q!sB$2AS3r!tc$1CMS3s!s1%D0S3t!z<$4O2S3ug012lS3v!s9$!#H&-J!#<;+wO2!z~$DSS3xg01E:S3y!{-$!s]%!y\$zQ12!#]2$3O4g0146S3{O7Q1zQ3oO1Q3l!tv7Q!u59Q!u0$!t-'!|'$|Q3xQ3uO4Q3{O7S3}!t$'g01E]S3~!t,V|g01FAS40!t#,!sXBu!tT$!us%zQ19O3!s^&O7O8O8g015:!sf,pO2S41g015\f0f2!#;&$Q3N!#>N%dg016Nf0f2O2!~Y$dg017:!uj%f!vg$S42i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!#[B$=!sr$DQ1Ef0Q3wO2!}f$!{l%!zA$43Q1N!{:%!tT$1Df2!|`$!|/1!{K$=!#4B$f?p,2HAO3i2>7__arith!tI$>i2?7__sat64!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&9!s7$DO2O2S44!#6i,p,1A!y<%45!vf$!ul$0!uP$!#6b&1f0O2S46!sF&TQ10f2f1O3S47!~c&48!s>&1f0O3S49!sd,2!vK%:!sd$S4;!#4T%4;!sX&3f2O3S4<!s>%g00_?!t@%f1n20!#:]&12!s-%0i2E1m!wg$Ei2F1n!s1$FS4!wu%0Q48!w7$E!s+$FS4>!w@%!y+&S4?!tE%!un'3S4@g00hGS4AQ!#AVTaf`f_f^!#A^+!#AV+!#a[3!#A^4OOfCQ1yfaO1fBQ1{fA!#AVoAQ2Y!#AV$3HQ2t!#?R'[O2S4!#]%4!#B&$S4CQ2DQ2C!#@',]O2S4D!#@'9O!s]&EQ2FQ2GO4Q!#B:'3JQ2QQ2KO4S4F!#AjF@!sr&GQ2sQ2N!tO+ZO2S4!#CX&3KQ2BQ2RO4S4IO4S4J!sL&\O2S4K!t%:H!t%&LQ2WQ2VO4Q!#BM'3MQ2JQ2Z!#Az'?Q3:!#F/5Q3XQ3ZQ3^Q3_Q3bQ3cQ3dQ3ep-!z8$3fQ3gO1Q!#:P%Q3jQ!#:<%!#7gXug013OS4MQ3|!#6`&!#8`B!#8$-4VS4N!sM7f3O6O8O8Q41Q42!#5r$!#5f$!#5]$!#5U$i2G4__p!#5c$G!uZ&!}i%0!|H$Q43f3!#5@4!s+$Gf0g017YS4Op,1Af5!#5N$!#52$>!#58$!#5,$!#4z$!#4o$O!t[%7i2H1H!s1$!s+%7!s+-H!t^$7!#F$'Q2eO3Q!#E^9Q3S!sF$!#E?9T!sc&!#E/4V!s]/!#33$!#65,45!s_%!#6%146!s=&SQ47!#yY'4P!s7$9O!#H+&4:!sM$S4Q!#5a&Q!sH$<!sY'g00gf!#5Z>!tf$6i2I1x!s1$IS4R!#5U&P!wF$6!s+$IS4SQ4?!t+$@O1!#t:&VQ1~Q1XQ1[Q!#v&/ZO1S4TO1S4UQ!#ud$4UO2O3S4VO2S4W!#ud+@!#jS$4XQ1@Q3hQ1AO1S4YQ4Xg01FhS4ZQ1Cf>!xs$GmS4[Q!s%'g01HLS4\O1O1S4]O1S4^O1S4_!~J'Q1pQ1>Q19g01HkS4`!s1%ITS4aQ1>g01J2S4bf0O1O4O3S4cO2S4dQ1{i2J2bsn10112I00021112J00!s~%g01K2S4e!#T<$f_O2S4fO1S4gO2S4h!x[&0S4i!#wY1!xk%WO2O2Q!sC&@Q4YO1S4jQ2>Q4Yg01LEg01M\S4k!t-&^O2S4lO1S4mO1O2Q4jQ1TQ!vO%!vG$f0Q!u+$!t~64hO3i2K1o!ta$K!t^&4eQ!sw%n!wL&4XQ2rQ!u1,Q1h!s:$!vd$4nO2S4o!#Ad$4XQ4oQ4oO3e!v}+Q!vx$Q!vs$Q4bg01O3!t/$!vv%g01PE!s6%6Q!x=%=!v12U!#?4$pQ4_O4g01Qd!sL$!#N1%SDS4qg01SdS4rQ!v6'!$&4%O2O1Q4qQ4rg01U;S4sQ4_g01VRS4tQ1AQ4_!$$y%O3O2!sP+W1S4u!so'3nxt!sn,Q!s?-pos!s?/m!s/'!tR+2fd!s`84path!s@/!u+,size!s@9wan!tV:inp!t59outp!ss8!$+e%!sB/sQ4_Q!v3'g01XHS4v!vA3!vC+!sr-3how!so<Q!sj&!}O,Q4_O1S4w!#L#%4x!t+8!u:+!$-P$!u;83eof!vI9pas!sY9!$/1$!sA8!$/D'!s_9rese!vN4!$/F&!u,54ski!wA93err!vMPx!#OK'4y!vJA3msg!t%$3fQ4rO1!sM$!s$RS4z!tM1!s%;!#jP,!s$1S4{!{r$_Q4pf<!#r3%4rO1Q2>!t~$mO2S4|!#[,%!sA%g01XfQ4zQ4{O2Q4|O3eQ1hg01Z>S4}Q4_!#3f%}!zZ%Z]Q4mO1!sL%!#6r$\3Q!$3[']DQ4{O1O2O1S4~!t7&:Q4pQ4~O3eO<O6!vQ%Q1EQ3R!#6s&1m!#7%+6!#e+%1~Q!$-<'4V!v?$50g00cOS51!sD$[!s>%6!#5V$g01]!#4M$Q50!uz$YQ4cpB012JS52O5S53!#5w&TQ4XQ!s5$Q4XeO3!#os&!#J5Mb!#J72!#J5+V!#J7DOOfDQ1yfbO1fCQ1{fB!#J5M!#H,;!s+%ZQ2J!#J2%LQ3MO4Q!#GX'4LQ2DQ2V!#Io,^O2S54Q4JO4S55!#I4B!#K3$S56!#K6&S57Q!#K/'4CQ2UQ2CO4S58O4S59Q!#Jr14EQ2W!#Ja'4FO4S5:O4O4f@Q3<f?Q1{f>!#t1D3!#oz0!$-p7!s+'4T!|/-5;!|B45<!s95=!#sj%5=O2O3S5>g01_Dg01`0Q3N!$-W,ZO1S5?!#sO+!ss$!sY$@!sL&!#t0-!tL$2O3Q4VO5S5A!#s$&!v9$!wC5!vy24h!#Nq&4DQ!vT+!|\&G!v66!$2\%5BO1S5C!uV+2S5D!w02O7S5E!#rK/5>O2S5F!#rK13<O2Q5F!#rK25>!#rK@!u`$O4O2S5G!#rK-!s^$5G!#Zx$`\!}9$!t_%f>!}{&52Q4g!v1$pQ2hg01b?S5HQ1BO2Q2lQ!s1$g01bhg01cQ!w-$:Q5@f0!{,=!s+%!#kz$!|4$IQ3J!vt%!zc,D!zc$O4S5I!|7&_O2S5JQ59O4S5K!|7C!}8%S5L!};'S5M!}>1F!}>$S5NO4Q5!~314!#}x$NO4Q4HQ4IO4S5OO4O4O5fA!#5u%3<Q3BO3f@Q1{O5f?O4!~~&I!#v+%5EO2S5Pf0g01dAQ5PO1O;!#E?&fQ1:!#XZR!voB!#U#$=!vg%4E!#3g'aO2S5!$0}4!wC%S5!$0v&2O2S5S!wP$!sa+cO2S5T!w$:U!sg&UQ4BQ4CO4Q5!$49&56Q2rQ2tO!#q|GF!so&VQ4KQ4LO4S5W!tO&`O2S5X!s|'L!s<&!|Q$Y!xD$!ty+bO2S5Z!t0:B!t0&[Q2DQ3KO4S5\!xb,4GQ3H!x\$!#WB%EQ1yfcO1fDQ1{fC!#8hLS5]!#3V,!zb4!z@3r!#8X%S5^Q54Q!yy%fAQ5D!yl$f?!tH40!yV%g01e\g01g8Q!$H@$2xO1S5_Q1\Q5_Q1HQ1_!s/%!#5b$`O2Q5?O2O1Q1!$GR'!#4h<!s%%8!#4k$a!#7>-b!#4m$c!#L~-1:Q5c!#?P'5cQ5c!#Ls-g01gXQ1>!t^$[Q5!#}B$[Q1gO2O5O3S5dg01h@Q5`O1!$FH'5dQ5cQ1:!#>Z+5]!vvL!#RB$bQ19f`O2O2!#<_&!w&&S5e!w,9!#;63!#:d';!#:s0;!$@X$5f!v6'gO!#:a3h!#:a&h!wJ%ig01i\!#:Y+30O1S5j!#:;,g!#:;%5!{\$k!#:;/!u_&I!|r-!#>61>!wO'S5l!#:F%!}1%!ud&!x\3;Q!#:10m!z24!#:-0iO2S5n!#:-15DO2Q5n!#:-3i!#:-Ak!#:-'o!#:-/iO1Q5o!su$!$8P%Q!$8KJR!~E'Q4H!~B$!~?02D!~?&S5pQ5XQ5^!#4F:5R!#:/&S5q!#:20!yn-aO2S5rO2!#:D%!w],!sk&6Q2W!#g6$4BQ58!tH%sO4fBQ5mfAQ1{f@!$/,-!|]$5!{]%!$8+$!~F&jH!{o$!#\81;!z`1!x=$!#BF-!zA%tO1S5u!#\V%5u!zF%v!#Ig$!~e7!s|7!~n,I!{J3!t5'wO2S5x!~q3x!~q,xQ5x!~q2kfQ1og01lNQ5cO1!#K0&>Q5v!#NK%5yg01m6Q5cQ!u&$!~x+yQ5x!~x0!#</jNQ3!#i8$Q54Q4GO4S5zQ!#9J'5[Q5S!yo$!#9j'dO2S5!yZ'5WQ!#:H/r!#:>%!#;FD!#=L$S5|!#=O&S5}Q!#=H'5RQ5Y!#=,&!#<{15UQ2D!#<j43L!#J9%~!#:o%FQ1yfdO1fEQ1{fD!#:oM6!#CN0!|K%!s2&!#6t05l!#6e%!#3|%!{S:!#Jr6!$?w7!#K51!s>15t!z?-6!zR562!s953!#77%6!$={$64g01n!$?V&!#7/-!sc$!$?N+!sA01!#7J&vO3S65!#7J6!vA=!#7J%xO2S66!vL4S67fB!#='6;Q5BO1S6!$>g'S69O2S6:!#3N3!#7X/64O2S6;!#7X2mO2Q6;!#7X264!#7X@6!$>,'6<!#7X-!s^$6<!#7XWC!#Dr&!#Do8D!#Do%S6=!{t-!#791r!#7#%!#7t;[!#8]8!#7q,bO2S6>O2!#8o%!x+,!sh&LQ2W!#Tu'5!#9;$6?O4fCQ6:!#yJ4!#7q'yQ5x!$Hw,60Q!xO$!w}4!$HwN3!{~7!#@'32w!y@,@!{i/A!{z1!s$5S6B!|4'B!|4%CQ2}g01o!#SU&!#Ss-!sv$!|7:@!sA,!$HO12!#`d+6D!$HG%6D!t<%EO4S6F!|d&!vM$!$HG%202S6G!$Cb%5rQ5xO3O1S6HQ!$GR7!|:/IO2S6J!$GR16K!|KBCO2S6L!|K26:O2Q6L!|K4C!|KBF!|K+M!|K0CO1Q6MO3dQ!$GM=!{e>66!{e0!zT%f0!zS;!$GH&6H!#Qz%6:!$G8+6EO!$G8+6:Q!$G,56KQ3CQ6HQ69Q39Q6I!$G$%6EQ!$Fu'6I!$Fu%6HQ2dQ!$Fk'!x'+6>!x'&f0O3!t_$!sF1!}K%dO2!sM/!#S0o3KQ4!#DY%5ZQ5[!#=f'fO2S6N!sX1=!#>S&S6OQ5SQ4!#Cv$!sW%hO2S6P!t77=Q3I!s]&QQ5XQ5LO4Q!#>j+VQ2rQ4LO!#>^F4!tN'RQ5QQ5RO4S6S!tO&eO2S6!#>R&5|Q5YQ4!$b]-gO2S6!$^O93!$Gm%6VQ2DQ56O4S6W!#?H+5UQ4KQ4!#Jg%O4fJQ1yfhO1fIQ1{fH!#d^M!wX8!#B:$5\!v60!#Az066!#Az;!#AX1!#7v-!v2$XO2!#Aj=W!#9e'!#AY,!$Hb,!#352!#An7!$H]/!z}2c!z}+S6YQ!$Hr,5w!#G=%0Q5w!$HI%!#>O$ZO3S6[dS6\Q6[!$&E%6Z!$%f+6GQ!$H{+!t3$fO2O2S6]f0O2O1S6^!$H--1Q5w!$&f,!sd/!v;$5w!s[%_!tl%!$&~$6]!t>2f0!sO+`!$I4/g020PS6affQ3aO2S6bg0210S6cff!#Tu&!tE+6b!sl+d!$JK%22SS6e!sL1afg!#W4<!s%~!s%K5bO1!s$~!s$-S6f!wi&S6gO1S6h!$=n'!$N;$6afhQ!sK-i!$/r%100!x-+g!$/%$6j!w+,6iO1S6k!x8&!$/-$22nQ6gO1f0O4Q6jQ4RQ4Sf0Q6afi!t1$S6lQ5wf1O3S6mQ1S!z}&!s<$O3S6n!$-t/e!#Qb0!$`2$!#[4%3S6oO2S6pO2Q!$|e3Q1dQ6p!$|`%Q!$|A,!{Z'eO2!sG+m!sT+6Q1nQ1o!tG$!#t\&6oO3S6qO3S6rQ1r!sB$[!s<$!#PT'6rQ1s!#PPr5LQ5!#iJ%6PQ6QO4S6s!#70%lO2S6t!s[1=Q4D!#7&%uQ5SQ5!#rv-nO2S6v!t:7=Q5!#iT%6wQ6NQ6OO4S6x!s^&jO2S6y!t74!#d1%6zQ2rQ5[O4S6{!#9sE5X!uF&UQ6VO4S6|!t5&kO2S6}!t54K!t5&~Q5YQ5U!uF-mO2S70!t4:4!s]%71Q2DQ5|!s[+iO2S72!sO&6RQ5ZQ5RO4O4S73O4O4fPQ1yfnO1fOQ1{fN!#p^,74!#wna4L!we'Q5{!wb$Q!#>&'6Q!tw$L!uV$!w426z!#?=&S75Q!#?6'6OQ66!#>}%O4S76!w@96~Q5T!vX$S77Q!#=R'6V!#;&/k!{m$56!sq%8Q!vB+!vH+2W!vH$Q!#>\/4!#V]$79!#;;%LQ3:fKQ1{fJ!#KTA!#K]1!s813!#St1S7:!#5$37;!#Jw%7;!~h$7<Q!%#K-!#wL-!sd$!#Ju+!%#V'29!s<$6oO4S7=!#T%/!vl/!v,9D!#Ap$7>Q6TQ!uw-!#i{8;Q!$k]0O2S7?!vH2!#JP17<O2S7@!#wW2:O2Q7@!#JP27<!#JP@!uU$O4O2S7A!#JP-!s^$7A!#SuV4E!|u'Q6T!|r%72Q7>O4Q!}~+!z0266!yy&O4S7B!zn:u!|+'S7C!|/1!zn-lO2S7DO2!|A&S7E!|D,6{!|305J!#_b$7F!wj&MQ7?fLQ1{fK!#Sm56r!$uf'!#9z%fjQ!#9X$!#ci%g00__S7GQ19f0g00`DS7H!%8/$`iO2S7IO3Q1yfkO1!#pt/0!#9o$fjO2S7J!#AO%1:Q!sp$!uN&0O2Q!ss$!y^-!%/9$2S7K!s~38!tr%fj!tj+!ss%f0Q!sS5!#dw&1yfjO1!#d{'!s5%!s<'3!$Ab%Q7JO2g00aN!s=$6Q1EQ7JQ1g!s<$bnQ7J!s=$3A!uH$Q6qO3S7LQ51fj!#;b3!uW%7LQ!v8'!t?$!#eGt5RQ5Z!zP%72Q6RO4Q!#8o'71Q5S!zd$!#8Z'oO!#8W'|!zq,6~Q2r!#9`%!#:lD!#=40Q!#=#'6uQ5Y!#<n&!#<d16wQ2DQ6O!#88-6zQ5TQ5[O!#M3&QQ1yfoO1fPQ1{fO!#e8M7M!ui'!|p-!|-/!t@+2D!#9L%NQ6NQ!|-'S7O!|17!#tz9!#[i&!#w}-!#7H&P!#7H&P!#7H$Qg00d!%7l'!$|\,!sc$!$|w,!{[%!sF,!{i&3!#Bg$7R!#7Q%!tw$!{J%!~-4S7S!#6L0QO2S7T!#6L17?O2Q7T!#6L3Q!#6LAR!#6L'U!#6L/QO1Q7U!#6LWG!#Bc&!#B`&Q6yQ7NO4S7V!yn,!#5i166!#5W%!zh;71!#7C&S7WQ!#A0-!#6L-m!#><$R!zl%!#Bc06~!y>$UO4S7X!#7t/5X!#7t,YO4S7ZfNf0fMQ1{fL!#6Y5!~f%!#39$kQ6qO3Q!#6&,f0O5g00e[!w_$MQ7Sg00g3S7[Q!~x@!vz96s!}C02D!#9I%\!}F/6x!}8066!}8+!vl3!#3$2!v[-o!v[%!#Eq$70Q!#DwBQ!#Dw<Q1eQ!ue6T!yXH56!#H'37]Q6}Q7XO4S7^!#5b,!xx166!xi&!um6!v?1!um/n!um%!vN$!z^-\!z^05Q!#=7'_!v4$OQ1yfmO1fNQ1{fM!#A1-!uV1!t~>2r!#I&'`!u%D5Y!tr-7_O4S7a!tV?!wa3Q7D!wY-!wP'7ZfNQ1yflO1!{U4!u@4!}u=2r!}u07YO4!s~=!th'Q5xQ1hQ1uQ7SO2!sd%O4OBi2L3sfEpB212LOB!s-%!$_'0!$_=1!$_C66Y!$]f$!#[|;^!$_C0!#[[0_!$_C-!#[C/`!$_C/Q6bQ!#Zx2d!tG&!#Zc'h!$_@%!s4%i!#Vc,!s:'g!$mv$7b!s7'k!#W],g023O!#W0+7bQ4=Q4>Q6mQ6nQ!$lhT!xB/!x<&]!~s05S!~d/!zY&!z+Q!#cpH!s+/4C!#S&&!#OM&!~\$W!#A:$!tj&S!#Nt/66!#fR%!|K5!#Pn1!~N/j!$^K$!#h|$!#hr16QQ2W!#ha44D!#ha'O4fKQ6JfJQ1{fI!uw/!$k#-g0241fl!#\w$!$vc$l!s0'!s;-Q6afn!s6$O!%%<1!$kf+g024bfo!s\&!#\R'f!$r^$7c!$ep$10fpQ1Eg025CS7dQ6fg025`S7efp!t/&Q6a!s2&S7fO2!yt-6=!s?$Q1hg026dg027JO!%%i&6fO!z|%!$x|%Q7!tW$DQ7f!t#&g0280g028Lfq!t-&geQ7g!$k<&!$fY$qQ3gg029jS7hg02:VS7iQ10g02;?S7j!s1&!%0}$c!#A_%S7kg02<IS7l!sj$_O2S7mO3S7nQ!sd$Q!s_$Q7kQ!sH&^O2S7oO3S7p!s9'\O2S7qO3O3Q7h!s]'!sA%wO2S7r!s:'mQ7oO3O3g02=2!sO1[Q4\O1O2Q7q!sF%!t6$s!y`%qQ3g!t%-!ti+!tP+]O2S7t!tP2!tE/!sB&!sv%!$q@%!#sz$!%+n&2>JS7u!sV$!s+-3jf3g00mOS7vQ10O1O4f3!sB'iQ10f3O2f3Q!sD+!sF-!sL/2!sL1!sX1!$rfCl!%,^919S7w!%+&Z!y^%xQ!$sG-O6!$sI+!sh@!%-f$6O2S7y!sh$!%/&$2>!yu$7x!sH&2wO2O3!s3&5!t?$z!%'^+8!%-@_7z!tG$!uB$5!y~${!$u]I!vRW!u]%!t1+!vG/!u2:!%/\Tg02?K!v}$!%/+'2!%2L$3S7|O2S7}Q40Q7y!%/wG7yQ3xQ7!xI+!v5,!$xE95!$xE$!$xIFM4__x!#9o$Mi2N4__x!#:=$N!s+$G!#4G/7cQ4O!#<|+10f1Q1EQ7dQ6f!|M$2!#6&+!sG&2!#lN$7~Q7~!sc-!#5w$Rf3O2Q1Df3!%lg%f7!$y]1!$yi6M!s+$N!$yu&Q4OQ7efs!#8D$6a!s0&fsf3f9fNfOO!%/K$>Q4Oei2O2H1!s6$Oi2P2H0!s2$P!#Ac,!$zM5!s+$CO2!#Aw0!#B7>n0112001!$%&$f0O1!sJ-0OB!#C1&!s-'Q4gg02?nf_!%#b:Q!%#_X!%7XU!zZ%!%7SO!zZ-S80!z]+80!z?CQ1!x{-0!x{%0!x{&!s?,1!s?%1!s?&!y$/f0fdf@!wa&!%#V=O6!#GDG!x,R!%2gU!%o$1fP!$gX+!%l{EOOf:Q1yfXO1f9Q1{f8!#E-P1x!$hb4Q1~!%nDJf7OOf!$l&%g0186O2f5Q1{f4!tU/ei2Q2H!#3G$Qi2R2H!%7-$Ri2S4HA6!tv%Si2T2G!w7%T!s+$Ei2U2f!$ks$Ui2V1F!s1$Vi2W2t6!s2$Wi2X2t5!s2$Xi2Y2t4!s2$Yi2Z2t!t#%Zi2[3s1!%-N$[i2\3s1!%&$$\i2]2s9!s2$]i2^2s8!s2$^i2_2s7!s2$_i2`2s!t<%`i2a2s!t<%ai2b2s!t<%bi2c2s!t<%ci2d2s!w%%di2e2a!sn%ei2f2a!sn%fi2g2a!sn%gi2h2a!sn%h!s+$!tw%!ws&i2i2s!s8%ii2j2s!u0%ji2k2t!sJ%ki2l2t!sJ%li2m2t!sJ%mi2n2tp!s2$ni2o2g!s2%oi2p2s!s2%pi2q2r!%K,$qi2r2md!s2$ro").
Qed.

Lemma gcr_to_iend : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A head -> 0 < size < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gcr_at [(lo, bv_unsigned sp)] PC_GCR_IEND GI_INFLATEEND s2 (fun a0 _ _ => a0 = wz (A + 136)) (fun m' => rw_cells psegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in Hmode. subst mode.
  unfold GZ_CLOSE_R. carve_frame 32%nat STK.
  do 2 zs. br_false. do 4 zs. br_false. do 7 zs. br_false. do 4 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** One call after another: at [pc0] with the state in s0, load the next argument and call. *)
Lemma gcr_after_iend : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A head -> mem_inv psegs m ->
  evt psegs (gcr_at [] PC_GCR_FOUT GI_FREE x18 (fun a0 _ _ => a0 = wz outp) (fun m' => rw_cells psegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_IEND) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_IEND) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_IEND. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_after_free_out : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A head -> mem_inv psegs m ->
  evt psegs (gcr_at [] PC_GCR_FIN GI_FREE x18 (fun a0 _ _ => a0 = wz inp) (fun m' => rw_cells psegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FOUT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_FOUT. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** After free(in) (or at once when size = 0): s2 := the error part of the result, gz_error(state, Z_OK, NULL). *)
Definition gcr_err_part : Z := if err =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK.

Lemma gcr_err_part_cases : gcr_err_part = 0 \/ gcr_err_part = -5.
Proof. unfold gcr_err_part, Z_BUF_ERROR, Z_OK. destruct (err =? -5); [right|left]; reflexivity. Qed.

Lemma gcr_after_free_in : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A head -> mem_inv psegs m ->
  evt psegs (gcr_at [] PC_GCR_ERR GZ_ERROR_FN (wz gcr_err_part) (fun a0 a1 a2 => a0 = wz A /\ a1 = wz 0 /\ a2 = wz 0)
               (fun m' => rw_cells psegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FIN) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_FIN. do 10 zs. rewrite gcr_err_bits by lia.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_size0_to_error : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A head -> size = 0 ->
  mem_inv psegs m ->
  evt psegs (gcr_at [(lo, bv_unsigned sp)] PC_GCR_ERR GZ_ERROR_FN (wz gcr_err_part) (fun a0 a1 a2 => a0 = wz A /\ a1 = wz 0 /\ a2 = wz 0)
               (fun m' => rw_cells psegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in Hmode. subst mode size.
  unfold GZ_CLOSE_R. carve_frame 32%nat STK.
  do 2 zs. br_false. do 4 zs. br_false. do 7 zs. br_true. do 9 zs. rewrite gcr_err_bits by lia.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_after_error : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A head -> mem_inv psegs m ->
  evt psegs (gcr_at [] PC_GCR_FPATH GI_FREE x18 (fun a0 _ _ => a0 = wz path) (fun m' => rw_cells psegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_ERR) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_ERR. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gcr_after_free_path : forall (x9 x18 a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A head -> mem_inv psegs m ->
  evt psegs (gcr_at [] PC_GCR_CLOSE GI_CLOSE x18 (fun a0 _ _ => a0 = wz fd) (fun m' => rw_cells psegs m' A head)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GCR_FPATH) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FPATH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_FPATH. do 2 zs.
  apply evt_done. unfold gcr_at. do 17 eexists. split; [reflexivity|].
  split; [repeat split; reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** close returned [rc] (a C int): free(state); the state's memory is not needed after this. *)
Lemma gcr_after_close : forall (rc : Z) (x9 x18 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR (wz PC_GCR_FST) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz rc) (wz A) a1 a2 a3 a4 a5 a6 a7
                             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GI_FREE) fc None m' (seg_rom psegs)
               /\ gcr_frame m' sp ra s0 s1 s2 /\ stk psegs m' lo (bv_unsigned sp + -32)
               /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GCR_CLOSE) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz rc) a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_CLOSE) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gcr_frame in FR. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GCR_CLOSE. do 3 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** After free(state): gzclose_r returns [gcr_result rc err] (s2 held the error part). *)
Lemma gcr_after_free_state : forall (rc : Z) (a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gcr_frame m sp ra s0 s1 s2 -> stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  - 2^31 <= rc < 2^31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (gcr_result rc err)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GCR_FST) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz rc) a0 a1 a2 a3 a4 a5 a6 a7
             (wz gcr_err_part) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FST) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RCloseR ()) [] "#'D}p%1p%2p%3p%4p%5p%6p%7p%8p'2g00RUS10g0000S11g000SS12g0011S13Q!s%1g001VS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g002;Q!tt$2gS1<!tk$!tc&=O1S1>Q1;O2Q11Q12Q!tg%?O1S1@!sc%3LS1A!sD'6!s^%BO1pB1!u|$Cg02AEf0fHfIfBfAf@O6g02BhS1Dg00BhS1Ef1p,2log00:HS1Fg00;]S1GQ1:fIO2g009jS1H!tJ&IO2O4g00ijS1J!s^&2D<S1KQ!sY%J!sY$7YS1LQ!va%MO2!s:$iNS1N!sL&K!s8$jFS1OQ1L!uk/P!s6$<!s%1!sB$!sF%QO1S1RO1S1SO2S1T!so$^dS1UQ1Jg01=`Q1OQ!sm&!sS$VO2S1WO1fVO2Q1NfVQ1W!ta%2DYS1XQ1Ef5!s5$Eog00kcS1Yg02GJS1ZO1f6!sA$H^S1[Q1YQ!s:%f6O3g02J4Q1Ef7!sH$KOS1\!s5$f7O3g003nS1]!wl$2LeS1^g009DS1_Q1:fZO2S1`g006NS1a!x'$!zV%!uc,S1bO1S1cg0076S1dQ1c!uJ$4O1g0087S1e!s9-O2O3S1fO2O2!y/%8jS1gQ1;f0Q!tA$g02NCS1hg02N`S1ig020PS1jf[!wG'!s%~!s%s!yn$kO1S1l!y0'!s$~!s$2S1mO2!w>-1S1nO2S1oO3i201bpB0120S1pQ!xm$!wE%Q1hQ1i!{d%Q1`!yH$O=!s3$!so'S1qO2!s/%rQ1pg00;CS1sQ10!sJ,Q1g!s6-Q1qO3S1tdQ1tg01?US1u!sE00!sV$!tQ8!zE$\O2S1vO2f0!tH%!sO1jf\Q!ub5wO2S1xO3i211z!ub$1!u_$0Q!yc%!}3%MO2S1yO2!tR8f!uH-!tE%xO3!sq's!sS$oO2!tx0[O2S1z!vU$10S1{f[O1O6Q1qf0O6i221HpB2122!t;'r!uA3Z!uA4O2S1|O3eQ1^Q1`!s@,g02Oc!s80O6g00=kS1}g02QAS1~Q!}s$??S20!};$:Q1fO3S21O3S22g02Qm!sh$c!s>$O6!te&22Q1|Q1;eO3g00AIS23Q1Eg00D>S24g00EES25!#8k%!s/~!s/AC!s%$UQ1gQ24f?g00E_S26g00G3S27fbfaf`f_f>f=f<f[fZ!#3h'SMS28fkp,3errO2O2S29f;f:f9f8f7f6f5fYfXfWfVfUfTfSfRfQfPf4f3f2f1OOfKg00HGS2:fbO1fJg00I_S2;Q1;O1S2<f0g00JAS2=Q1EO1O7O3!tw$!#7@+If0!s:&\Q1E!s5-XQ1Ef0O2S2>Q1D!s3$p,2lo!#:/%aO2O4O2!u&%?O2i232m'!zR$3O2i242t6!s4$4O2i252t5!s4$5O2i262t4!s4$6O2i272t!{2%7O2i282a7!s4$8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a2!s4$=O2i2>2a1!s4$>O2i2?2t!sB%!u+$@2t!sB%@O2i2A2t0!s4$AO2i2B3ms!uI%BQ27!|/'!#8K'!#<Y$!s//3!sA-8!#5U'2@!s/'A!#5o/2S2B!s{'F!vu&QO2Q1I!vt%CfPfOfNfMfL!sM%p,1AO2S2DQ1zfZ!y01!yi+TjS2EO2S2FfHfGfFfEfDfC!#@Z$f?!zB%OOf;Q2Bf:Q2<f9Q!y4&Q1dQ1?!#?5,!uB+3!s21<!uu4!sD%=O1S2G!ua%HO!#8T22I!s95JQ1eQ1?Q2JO2O3S2Kg00K_S2LQ1~!t]$>Q1LQ2GO1S2M!sR$!s7%I!#=W$!sI,1<Q15O1S2NO1S2O!sQ-H!sQ'fO4S2!#@u$!sP$QQ!}Y$LKS2R!~$$!s+?g00M8!|d&Sg00MeS2TQ1;f<O2S2UQ2SO4Q!s8%UO2S2V!s8/LO2S2W!su'S!s<&DO2!sK$S2X!sP+PO2S2Y!tM1!sV'H!sV+Z!s8&YO2S2[!sN3@!sN+\O4S2]!t''Q2BO2S2^!uY7!sb'SO2S2_!se&`!s^&1zO2!sO3B!t3+a!u3+NO2S2b!t#9F!sV+c!s8&WO2S2d!sN3>O2S2e!sQ&!wx$gO4O4Q2<!wf=!sb'TO2S2h!sb&i!uk'DO2S2j!sR3C!t^+k!u6+OO2S2l!t&9G!sV+m!s8&XO2S2n!sN3?!sN+oO4S2p!wC,C!vc,!t/6Q2!v@,q!w>'o!w>5A!sL+r!u-+MO2S2s!u-9E!sV+t!s8&VO2S2u!sN3=O2S2v!sQ&wO4!s$%f;!#5K3!~f'2AO1S2xO1S2yO!#5$,z!#3[1O7Q1sQ1AQ1@O1S2{!t>$@Q2KO2S2|!#C#$2{g00NGS2}Q1E!ze$Q2|O3dQ1sg00OIS2~g00OiS30O2S31!sZ$~g00PIS32Q2KO1Q30!sW%Q1Ag00QIS33g00QiS34Q1!s]$5O1S36Q2TQ35g00S3S37Q!sD$Q2PQ2QO4O2S38!ta%36g00SSS39!t,&8O3dg00TDS3:!wc$;g00U`S3;Q24Q26!z]=!s+%wQ2u!~r&sQ2t!x'+QO2S3<!x'9I!x''3=!s8&ZO2S3>Q2rO4S3?O4Q!~,3!{]'1vO2Q!{B%lQ2pO4O4S3@!|UC!#4d$S3AQ2jQ!#4E$YQ2]O4S3B!t#'!#:N0R!#:N'O2S3C!sx1!{/&f!wE$DQ!#31$bQ!~1%O4f<Q2zf;Q2<f:!yE,O2i2C1tpB012CQ1}Q1~Q1zQ21O3Q1of0O5!#JE$g004LS3EQ1oQ1aQ1cQ!#OY+<!s%4R!#9n/3FO1S3GQ!#Ox$3GO2O3S3HO2S3IO2!u]$!#Oq-!ue$wQ1H!#K?&3JO2S3K!#HR%0S3L!#L%0FQ1nQ3!v5$Q3L!#Hq&!sB-!sq+O2S3M!#Km%;Q3MQ3MO3e!w+2!~h%!sv%g00<GS3N!t0+6Q1}g00>SS3OQ1oQ!#H/'3HO3S3PO3S3Qg00?jS3R!vK$c!sA$!#H2'3QQ3M!#H2$Q23!}8$4Q!#G{~!#G{W!|q$7fc!#Gs%!#Gq$\f[!vI&28fl!#Gl,3S!#Gl1Z!#Gn5!#Gl+LQ2:fcO1fKQ2<f0Q!#GU<J!#GU0!s5+!#GK8b!#GK,3TO!#EM$3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<O!#Fa'!s-$>O!#FU'!s-$@!s-&A!s-&B!}M&!~e/3BQ!}k:Q1xO2!}iH!#DeQ3!s>93F!}V/UO!#DY23V!s95W!#Dl%3W!}w%XQ2LQ3O!#DD%!#D_-!sd$!#D_+!sA0U!sA&3HO4S3YQ2Q!#7u+!vJJ3K!vJ9!#JP4!#;s/3Z!#5T3Q1sQ!#;k'3XO2S3[!#;k&Q!#;f%zO2Q3[O3dQ!#;Q&Q32Q3X!#;L-!#;/&Q!#;&'!uP$!#;&$\!#;&&Q39!s^&\!su$!#:x%Q!#:sJfQ2d!#:s%bQ2cO4S3]!#8B%RO2S3!#:;1!#:v&J!#:v'_!s8&[O2S3`!va$S3a!#:v43A!#9u-f]O2O2!#:?1bO4S3c!#;$B!#<r$S3dQ2j!#<u$3<Q3?O4S3e!#;$8SO2S3fQ1IO2S3gO2S3hO2S3i!xx33D!#<^1O4f=Q3Zf<Q2<f;!#;#-!}E$CQ1}!zk$xQ3PO3Q3K!#:z-2VPQ3K!#DD$1!#:,1g02WkS3jQ1j!tu$!#ZP&]!#ZP3!#:Q-k!sD&jQ2E!s1$S3l!#4G$m!#:f&!#],'Q3JQ!#\{63jf0!#:1%2FO2S3n!#;%$m!#\|+!sh'2E!sh:!t,$k!sC$f0!se4s!sQ4J!u-%!t{'oO2Q3nQ1{Q2E!#]h$!t]$3KO2S3pQ1{Q3J!s>%!tD13pQ!t|'oO3eQ1}g02XHS3q!w-&3S3rg02Y4!w>'!#;g+rQ3o!#;g~!#;gnd!#;i%!#;g$]f\!#;g+m!#;g-s!#;g1[!#;i5!#;g+MQ2:fdO1fL!#;gBK!#;g0K!#;g@c!#;g-t!|$&!#;g~!#;g?S3!#M-&!#3O-3eQ!~L5!#31-3kO2S3vO2S3w!~b0S3xO4S3y!~h9!#;~<!#YV:!s82!s>'2NO1S3z!#;`-{!#;s4|!s95}!#<-&}!#<-$~g02ZQQ3q!#YN0=O1S40O1S41!#;},|!#<@<{!#Z<23zO1S42!sI&42O2O3O4S43!#<[/!#8?/]Q!#94'!#8t&Q3m!#<U%O4S44Q2^Q3bO4Q2<Q3yO4S45f=!#<a3!#<d$xO1S46!ur+2S47!#7>3!#<i0~O2S48!#<i13ZO2Q48!#<i3~!#<i@!u^$O4O2S49!#<i/~O1Q49!#<iWoQ2n!#<i%lQ2mO4S4:Q2_!sK1!#<_&K!#<_&4;!#:F&!#<R5d!#<R/^!#<R$!#;i-4<O!#Z$C!#>N$S4=Q2jQ2cO4Q3^Q3!#[k'!#<L2TO2S4>!#<L$4?O2S4@O2S4A!s~1q!sc4!#;:&^!#;:>4BO2O2S4C!#>i04DO4S4EO4f>Q47f=Q2<f<!#=69qQ3vQ2FO3Q3mf0O5!#8O%3uQ!z+$!y]4!~3:!#Fp13!~04!sA5bO1S4!#G;-4G!}x44!#e<44I!~3&4I!~3$4Jg01_DS4Kg02[=S4Lg00]gS4M!~C-4O!~8-4!#d`%S4N!sI'P!sD-G!~;-c!s8$FO1S4!#eI$cQ4O!sb%PO5S4Q!~>644Q2h!}o$S4R!}r,S!}r6<Q!}j1T!}j4S4U!}m04JO2S4V!}m247O2Q4V!}m34J!}mBQ!}m+W!}m/!s^$4WO3dg01`\S4XQ1E!tb'f;g00ZOS4YQ1:Q3h!#T>+4PO3O3S4Zg01GmS4[Q!s%7g01HLS4\!xG5]g00loS4^Q1BO1g01HkQ1:g01IT!s-%J2f0O1O4i2D2bs!{'$DS4_f!#6:$;Q33g01b?S4`Q1CO2S4aQ37Q!s4$g01bhS4bg01cQS4c!x[$;Q4Nf0!~F6!#3p-4;!#;R0jQ1jQ4B!#C;-!#\x%O4S4dQ2^Q!#3M&4EO4O5f>Q!vJ%4!#pp&2QO2S4eO3!}Q$O5f<O4O2i2E1x!uK$E!#5{%4UO2S4fg02[iS4gQ1Ef;Q3gg01SDS4hg01SdS4ig01W1S4jfKO1Q4hQ4iQ4jfL!s3/M!s3/TO1Q1YQ4iO1O3!s$%S4kQ!wv:!s%=]!x15!$&[3S4mfTQ4Zf:!#dT%4iO1Q2T!tY,O!$0G$]LS4nQ4ZQ1FQ3fQ1HQ16O1S4oO2S4p!s<$gg01]DS4qQ4mO!#},$^mS4r!wl$Z!#6:+3g!}[$S4sO2S4t!s?&4pO2Q!sS5!#H+%hO2S4u!~;%2Q4tg00cOS4vQ3h!~S$PO3Q3N!t%'O6g02_KS4wQ10!y2+O1S4xQ4s!u9'FQ1I!sx&S4yg02_hS4z!}/$yQ4sg02`DS4{!sR$!sO$3O4O6!t&$`gS4|Q3fQ4o!sB$m!v\$0Q4oO2O5O5O:g01dAS4}Q4fO1O;!#I-~!#I-f!#<?:!#<K1TQ1;f1!#=c'~!s8&7!s8'50Q2UQ3d!#<\&fbO2S51!sn33>!sU&2!sM&;O2S53!sG-^!sG&4!#>g$!sK$dO2S55!th?5!tV+6!s8&\O2S57Q2iO4S58Q2e!s_4!#@S$S59!sX&9O2S5:!t$33!t$+;O4S5<O!#rrJ6!s_+!#ja&]O2S5>Q3AO4S5?!s;&aO2S5@!si4[!sb&!#V|%f:O2S5B!t234!t2+C!vM-cO2S5D!tj93`!sW&E!sS%Q3sO2Q2`O4S5FQ2v!sP&4!u&'8O2S5G!tF32!tF+HO4S5I!#Vs%!#Nj>!#Mz~!#MzI5JQ4Sf=Q!#=d3!#AqB!#Az1!#Aq1kO1O1S5K!#6`35L!s95!#Ks$?Q5MO2O3S5NQ4KQ4LQ!#AK/6O1S5!$#0,!so$!sU$P!#AN5!tH$!#AN/17O1S5Q!#AN%5Q!sb%RO5S5S!#AN/!#A=$!y?53d!#s2'!#HP&5TQ3iQ3xO4S5UO4S5V!#La8!vM1!$,W'5WO1S5XO1S5Y!v-+2S5!#];4S5[!#B7/5NO2S5\!#B72TO2Q5\!#B725N!#B7@!uv$O4O2S5]!#B7-!s^$5]O3dQ!#B21Q!#B,45RO3O3S5^Q4]Q4_fM!vQ$;Q!#@d,Q4bQ!#@Z'5P!#@Z14dQ2VQ4<O4S5_!#?v6TQ!#?k3!{&$!#?f&5[O2S5`Q!#?a+Q4kQ4lfMQ5^!#=h9M!#=h$Q4nQ5^!#=c,!yB$aO2S5b!#=:&qQ4lO1!#=+'5^!#=Y/5QO2S5cO2S5d!s?&5b!sS84u!z;%2Q5dQ!#=I'5R!#=I'!sD$6Q!#=D'4xQ5c!#=</!sf%S5eQ!#=7$5eQ5cQ!#=2'5Q!#=2&Q!#=,$5aQ1IQ4l!#=,%5a!#=,&Q4}Q5`!#=$,5JQ!{&$5Z!#M_Z!~l89!{U%f!~Y5g!s95h!~l'h!}Y%i!~l3!$2n-!sg$!sM$j!~d7f!~d0!#3E%cQ5!#M+$5kO5S5l!#M+;!~\0AQ2W!#Qo/O4S5mQ2<Q!~Y%n!#MH7!~71o!~76p!~71iO2S5q!~725ZO2Q5q!~74i!~7Bl!~7+r!~70iO1Q5r!~7Jk!~7%s!~7&L!~7Cj!~7+!}~%!#6H44=!#n_&!#W4&S5tQ4AQ4DO4S5u!~V05Z!~VCpO2S5v!~V3]fLQ5s!~V:L!~V-!#G$'H!#SB$5wO2S5x!~V-]!~V/s!~V1OO2S5yO2S5z!~V'x!sS84u!z5%2Q5z!~V-k!~V,O!~V5y!~V1!#Hl$5{!~V'{Q5y!~V-O!~V3w!~V$]!~V'w!~V0v!~V2nf=Q!z`4!#>DE!#d>02N!~+1!#cn45!#cn&5!#cn$5~!~?3!#by'1LQ5!#c_%S60!~?4P!~:,g00:eS6!#Y-$cQ6!sZ&2O5S6!#c]0!}j%!s2&T!#gr24;Q!#g\1!#s@%!#=l5<Q5XO1S64!~A-65!~A566!~A1~O2S67!~A3oO2Q67!~A4!#cRA6!#cR'68!~A0~O1Q68!~AI6!vJ$9O3S6:!~D&K!~DB60!#=U75TO4S6;Q2<Q!}}3o!}}B66O2S6<!}}3\fKQ6:!}}:K!}},6:Q3g!}j-\!}j-6:!}j06!wo$=O2S6>Q3h!sK64u!yX%2Q6>!}b,62!}b+!sD$!}b16=!}b0!sf%S6?!}b&6?Q6=!}b,61!}b21I!}b$\!}b&1I!}b/6<!}b$!$4C$3E!t^$!$5z18O1S6@!{e'@!{e%AO2S6B!#zR/fT!$5='6C!$5=23gQ6B!un%C!tz-@O3Q!$Yo%!uX$61O2!sU'!t8$Q!$Yn%FQ4>!v}&DQ!#ya0f0O2S6EfU!#yS&S6F!#z=%4>Q!s2&;!#^[$!ty'U!#{P+s!sC$!{H%1;fTfT!$6V+4>O2g00aNS6GfTO1O6Q6Dg00bnS6HQ4>!#yv$FQ4?!t}$f0O6!$X{&!x_/!uo%!xN&B!$71%Q3O!|91AO3S6IO3S6JQ3R!y0'A!$7#,6JfS!#z=~!#z=l!#=/3!#5l%0Q2UQ4=O4Q!#S8'5EQ53Q2`!#SX,eO2S6K!s`16Q!#Tz&6L!#V]+5AQ5:Q5;O4S6M!#V&<!#Uj'^O2S6N!#Y/$!#X}'52Q5BQ!#U&$S6OQ!#XJ:57!#T4$6P!#T{%!xS%28fn!#|_+O2!#XS$6Q!#U5+59Q5GQ5HO4S6R!#8F%NQ2:feO1fM!#|WBL!#|W0L!#|W@d!#|W,6S!#5`%!$9@~!$9@F!#7^$!v'&tQ!#rT2!w#'2W!w#&TQ!#r%26U!vT$>Q65!#q~1!#?-9<!#?-6!#?F4lO1S6VO1S6W!#?536X!s95Y!#?H%6Y!#5^$Z!$9@/!#J@-!sd$!#{c,!sA/W!sA&6!{6$[!#?+/!vJ22hQ!ur+!#I{4!#>`0\!#u93!#>]/6ZO2S6]!#>]165O2Q6]!#>]26Z!#>]A[!#>]'^!#>]-!s^$6^!#{1W\!#_o&!xe$ZO!#MA,6T!}&0!$5&4_!#xn>6_!#ne2X!#33$uQ5t!#3;;9!#|`&!#ok/57!#|E&3!#a'92s!{,&`!u&06_O!#|W2!xF$?Q6\f>Q2<f=!~d-!|O%!$8J&4@Q6IO3fTf0O5g02bAQ1Ef<!~W%4?!#oTFN!s3/U!#oa56af:f;g00hfS6b!zo$SO2S6cQ1NQ61Q1PO2S6dQ1J!s4$SO2!s?'TO2!${]$!${c%6e!sK'!sY$fg00jcS6gg00k?S6h!t&%f1O3pB0000i2F2Ha!ug$FS6iQ6fQ6g!si'!t'/!sF$jQ!tl&VO2S6kQ!ta,V!ta,W!ta3l!s|&!tL&V!tL,!tF'm!tF1W!tF3nQ10!s%$Yg00lCS6oO1Q4^Q6oO1g02>JQ10g01BoS6pQ10f2O2f1g00mOQ10O1O4g00mmS6q!s5$g00nKg00noS6r!s8'oZS6sg0109S6tQ6tg010YS6ug011]S6vQ!sQ&Q6sQ!sG$Q!sB$2AS6w!tL%D0S6x!tt$!}Q$yg01FAS6zg02c]!}n$!sD%3!|%+{g012lS6|!s>$MO2O3O4g0146S6}O7Q2;Q6tO1Q!tL9Q!tG$Q6yQ6zg01CMS6~!s7${Q!sx&IO2S70O3O4Q6}O7O8g015:!sr,uO2S71g015\f0f2Q1sQ2~Q4!$RJ%2~g016Nf!vm$Q4M!#|z$7:!t2$1f1O3O4S72i2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x!$l>$Ji2K4__x!}$%K!xT'Jf0Q1Kf1!v2%2Q1Jf1Q1Ff!$Wm&!y3-J!s+$K!$A%&fYO2S73!}S$f>O3i2L7__arith!tM$Li2M7__sat64!s7$Mi2N!s7&5!s7$Ni2O!s7&!#E#$Oi2P!s7&7!s7$PO8!#><%!~c&!#E\$4qg02d@Q6a!#8b$O4g02e[!#H2&!tl$UO2S74Q1FQ1FQ74!wh&5Q4q!#{%<m!#;P376O1S77O2S78O3S79!t2&!t$%75Q6@O2S7:O3g02fF!vt'g!xd%10f!}-%E!s9-!{$$2fk!s9%f1f0O3O1i2Q1y!sR$Q!sX&74!t4$s!t=%O2Q78Q7:g02gI!t5'!s%/F!t<0!s19!tn+s!tS%go!t^+hRQ1F!t[$2!$$+$R1m!s]$Ri2S1n!s1$SQ75Q75!tb'5O2Q77Q6@g02i6g01Z>S7;!ta,4qQ4q!tY:7;!sl&4qf0O1!#8V%EQ76Q6@!sA&6@O2O<OBO<Q6cQ6eQ6iQ6jQ6kQ6lQ6mQ!#4Y%YQ!#4Q-Q!#4D$1O2Q!#41%!~1Cg013OQ!~-&!s+%yQ70O3!~9&!#N`$!~6&Q71Q72!}6%!}&%!|y%!|q%Q!xj'f!wW%Ff!~x%!sj&!|T%!|N+ZO2S7<O1!|<%!|1%!{~%!{s%!{h&4Q79!$Jf&!{3$!sd%VO2S7=!t,%77O!$Jx$!|9$?!}I%0O!$x]$1f1Q7=f0O6!sF&>!|Y%7=O4!#Rp+!#?W:a!#?W=!#?T+S7>O2S7?!#S\%62O2S7@O!$aq5!t05b!#@a>7A!$L]/7B!#T''7!#T'37>Q7@O2O2Q!sB&0Q7>!wY';Q6EQ!se+!$Mp&7?!#Rp&Q7?Q7?O3e!sp&6!yX$HQ7!#R\%!t3'!$+o$!s^$!t;&3N!tH+!#RO&7?Q69O3S7DQ3RQ7?!#XK&!#RA'7D!s<$!#RB~!#RB~!#RB'5E!#R+'gO2S7E!#DS3!sB$_O2S7F!#D]$7GQ53Q4=!#Rg,iO2S7H!t,16Q5@Q5AO4!$&C55!$'v%7I!#Ru&!#Rr?51Q52!t;+fO2S7J!sy36N!sy&K!#S'+!sW&hO2S7L!v#7!uU'`O2S7M!sg&N!#S<2r!#S</59O4!#S9+6P!#S9&!#GL%RQ2:fiO1fQ!#S61S7O!#S93P!#S90P!#S9@h!#S9,7P!#6p%!#S9~!#S9F!s+<k!#W-&Q2_Q4;O4Q!${c+!wD+l!w:&Q!w:&7BO2S7RQ2m!x-%[!xy12Q3<Q3=O4Q2V!wG'`!xi$tO4S7SO4O4S7T!y_:EQ3^Q3_!#Mf$!tX3b!tX&UQ7F!$a0$7VO4S7WQ!${Z+!sY2Y!sY&X!yG07A!#MU$!#O}25>Q2XO4S7Y!y@&BQ6\fAQ2<f@!#UzS!#V$040!#A,4Z!s95[!#Uj%7[O2O3S7\!$h+;!sd$!#Uj+!$S,'4!#Ue%2O4S7]!#Ue/!w</!vS57XQ7R!v2+!uy-!#V%2!u['5!#X502S7^!vJ2!#V317\O2S7_!#V32\O2Q7_!#V327\!#V3@!uR$O4O2S7`!#V3-!s^$7`!#V3WX!#5L&Q2hQ6TO4S7a!vE,!y[2!#<S4c!#=]GO2S7bO2S7c!w3$O4Q3>Q7WO4S7d!{|96P!}V57QQ7M!$T2$7eO4S7f!}@3!s+&SQ3<!{k&gQ3D!}Q$S7hQ2VQ!}C%O4fCQ7^fBQ2<fA!#V5;7BQ69O3Q7B!$gY+Q3EfYQ!#?j/g00__S7iQ1:f0g00`DS7jQ1:g00`iO2S7kO3Q2:fZO1!$g$173!#?,+!sf$Q6EQ!sb$!z@-!$z^&7l!sm3!$g,$;fY!tY+!sl%f0Q!sS5!#kr%Q2:fYO!%H@&!s5'!s<'!#l%'73O2Q6G!s;$6Q1FQ73!#@I+3!s;$4YQ1:fY!#?x%mQ4vfY!#?w4!uL$7mQ!u{'YO1!#@-~!#@-~!#@-,6PO4Q!#=S'7NQ53Q59!#=s,jO2S7!#3s056!#>p+!#?a&7K!#?PHD!#AH$!#A>'7G!#?5,!#@q1!{k+5@!{k&o!#>y2s!#>y0A!#>y-7I!#>y1SQ2:fjO1fR!#k1BQ!#>v0Q!#>v@i!#>v+!}-&!$Ac~!$Ac@7p!ut'!#4>,!#3f47gQ7c!#>$'!#3R&S7q!#3U6!#;|3!#<#,6!$|T1S7r!#;L&r!#;L$sg00do!#;0%6!$[},1l!#;K/1!$\E2!#36%3!#~{$7t!#;U%!tr$!~o%!#5M3!#:P0sO2S7u!#:P17^O2Q7u!#:P3s!#:PAt!#:P'v!#:P/sO1Q7v!#:PWt!#G{&Q2VQ6`O4S7w!wo,7g!#:PAd!#:PIO2S7x!xZ$O4Q3`Q7f!}W;7I!#<&&!#<#/5@Q2ZO4S7yO4S7zQ3>!s\054Q7x!#C~'7V!||&Df0fCQ2<fB!#:55!#6L$!#6w$Z!#::%!#9S+!#:C,!~H&~Q10g00^GS7{f!$0K$Q2E!uf'n010!s#$20000O2S7|!#:l$\TS7}!#7C~!#7C~UQ7I!#5k-7oQ53Q5A!#7C,kO2S7~!s`16!#6c'!#7C+G!#7CH5!#8]5!#7C+!#Hu951!#7C$80!#7C2t!#7C02!#7C/K!#7C1TQ2:fkO1fS!#7CBR!#7C0R!#7C@j!#7C~!#7CP!x_9!~R%7h!}S7!|{83D!|{6Q2:f[O1!}$5!#Aj%g00e[Q1EQ7p!tU:!#GS67|O2S81!#Fj282!#9RA81!#9R3!#7[<S83g00g3S84Q!}X~!}XT!#7hE!#x#%flO2S85!#7r$!#@q6!|#0~Q10Q7{fr!#4uBO2S86!#[O&!#AR:7!$w{%!#[S&!$/V'7I!tk&nO2Q3AO4O4S87O!$^DB7~!sv&!#Ch%!#[P'7K!sv&oO2Q3d!tc%!#[<07NQ86!#Z_$!$/b'!$/K&fm!$/8&88O!#Zi6P!#=],7OO3Q!#Yy~!#Yy@fVQ!zJ~!zJA!zAR54!wxE!z73q!z7G9!xR:!y?,H!tE%7M!x`+88O4S8:!yz/87Q!#cz17GQ89!$7b485!$cU$8!#:D%fQQ2:fhO1fPQ2<fO!y4-!#eKD!u}353!uD:56!u6/!s:%6P!#;tH!}#6!#;t,!uk4!#;c1q!#;c/!v,$!$86+E!#;c1!v&1!#;c>O!#;c0O!#;c@g!#;c~!#;c@fU!|r~!|r9!|iR7g!#6[D!|i3p!|iG<!#75%!y;3!s+&S!zc$!|i$F!|6+8;O4S8=!|i0:Q!#km17KQ8<!$?{47~Q54O4S8>!ye&PQ2:fgO1fOQ2<fN!|iP!{Y43!uD:56!u6/!s:&E!|iH!}I8!|i,!uk4!|i2p!|i0!$C&4!|i0!v&1!|i?N!|i1N!|iAf!|i~!|i:fT!|a~!|a0!|XSX!#8|6!xI+!|X8o!|XG?Q2i!y&7!s+&S!zR$SO4Q!$Hz,8>O4S8@!|X0=Q!$JE17IQ8?!{?$Q!$x4'5AQ7nQ7gO4S8A!yT&OQ2:ffO1fNQ2<fM!|XL!{H83!uD:56Q!$K27!|XG!}87!|X+!uk5!|X2o!|X1!v,3!|X1!v&1!|X?M!|X1M!|XAe!|X~!|X2Q7|!|Q~!|HWQ!#8[6!x9+!|H8n!|HGB!#BL%C!xu5!s+&S!zE$SO4!$S7&Q5@Q8AO4S8D!|K0@!$RG26PQ8B!{2$Q7M!t{'9Q7HQ7XO4S8E!yG&!$Qq0L!|KM!#;],!u606LQ5@Q!$To2!$T8-6QQ7MQ!$SCG!$RS|f`!y{y!yrSU!#5u6!w+&2!yr9m!yrGF!#?U%G!#57-!s+0S!wz$!yr$7!y?+8EO4S8H!yr0DQ!%/815EQ8F!zz$Q7F!s:&4=Q7LQ7QO4S8!%-R8K!yrL!#8w-!u6058Q7MQ!%2g85?!#8t2!#6_%!}b,FQ7FQ!%0@~!%0@=f_!z-p!y}R6`!#3O6!vK+!y}8l!y}GJ!#<z%K!w//!s+0S!x,$S!#_@$!yJ'8IO4S8L!y}0HQ!%:R152Q8J!{,$Q6N!s:&3dQ7EQ7UO4S8M!x7&!%q~0J!y}L!#6Q-!u6656!u$/!s:%!{L%!#QMD7!#6x7!zO'!u]4!wF%3SO2!ue5!#=v0!%tb>!%srlf^!zkg!zbST!#4?6!v^+!zb8k!zbGN!#;9%O!wB5!s+&S!xj$!zb$>!wH+8MO4S8P!zb0LQ!%>n15AQ8N!{j$Q5!#gK&3AQ7J!#sR$8Q!w~&KQ!&BK&Q2<fI!zbM!#7A,!u6656!u$/!tM&!|1$!zbD!{B;!zb&!u]4!wF%29O2!ue8!zb-!ub1!zb1!#Vz'!zb\f]!zZ^!zQR4;!#4k6!vM+!zQ8j!zQGR!#;p%S!w1580Q2[!#6T%TQ5>Q8!sP$U!zF0P!|%,!wg&9Q8R!{N$!yI$!s@%iQ6K!$6D$8!#nb&JQ2:faO1fIQ2<fH!zFI!ug&~!#7p7!u9656!u9'!y<4!zTD!{4:!#Vt%!uk4!#MB1j!%oS,8WO2!v08!zi-!v,1!#ME>H!#ME0H!#ME@`!$E\,8X!{Y[f\!{QU!{HR3_!#5Q6!wA+!{H8i!{HGY!#=;%Z!w}57oQ2n!#7:%[Q57Q8VO4S8\!{H0U!|x,!s+%4=Q8Y!|E$!z=$!s@%`Q55Q4;O4S8]!xA&IQ2:f`O1fHQ2<fG!{HS!#8V5!u9656!u9'!ys4!{H:!~&%!s2%!{r&!{:&!u]4!{:2i!#UV/!uw7!{7-!ut1!{7?G!{71G!{7A_!#UV\f[!{+L!z{S=!$%/&!#3v7!z{8h!z{G^!#=T%_!wf57NQ2d!#7d%`Q3`Q8]O4S8a!z{0\!|S,!t\&dQ8^!{x$!$#2+54Q5!$#+$S8b!x,&HQ2:f_O1fGQ2<fF!z{S!v'5!u91!u$%!s\&!yQ%!zm;[!{?4!#]E%!uO4!zm2h!zm1!ui6!zm-!uf1!zm?F!zm1F!zmA^!zmUfG!zeC!$$#RZ!$A&&!#327!z\8g!z\Gc!#=j%d!wU57GQ2u!#6x%eQ3>Q8bO4S8!$-N/8a!|4,!x3&AQ8c!{Y$!$:X/5!$+o$S8!&:9&GQ2:f^O1fFQ2<fE!z\S!v'5!u91!u$%!s2%!y@&!z\4!u38!z@2g!z@0!uM7!z@-!uJ1!z@?E!z@1E!z@A]!z@MfF!z8:!z/SmQ!$`-%!#4Q&!~L0!z/8f!z/Gh!#<Q%i!#6_-!vn&K!$A-&Q2[Q8gO4S8j!ww0f!{\-!s+%iQ8!$@/+7y!wO&FQ2:f]O1fEQ2<fD!ysR!uo6!t}'!t^F!yW2f!yW1!$B%5!yW-!u-1!yW?D!yW1D!yWA\!yWEfE!yO1!yFScQ!$h}%!#3;&!}60!yF8e!yFGk!#:t%l!~D%7z!wG0j!zT-!s+%`Q8k!$YT'7e!vw&EQ2:f\O1fDQ2<fC!y#S!uP5!t^N!y#2e!$+V0!txA!xq?C!xq1C!xqA[!xq=fD!xi$!x`F!$KU=!xD+d!xDGm!$KE1S8n!vd,!$@s78m!$@sM!u4,!s~D!wd2d!#uw0!t@A!wd?B!wd1B!wd;7<!w]3fAg02i[S8o!wQ&83!uF-!$BHB!uF2c!uF1!$BbMp!uI4AfAO3S8q!uL,!s8&r!s8$X!s8$O2S8s!uY&A!uY&3O4S8tO2S8uO2S8vO!%1C$4Q8pO2Q8oQ8qQ8vf:!s1$rQ8uf9!s1$sQ8tf;f2!#5v&!s$CQ7bg02j6fcQ2Ef<g02kUO4O6OBi2T3sfEpB212TOB!s-%i2U3STK!s3$U!s+$2i2V2FR!s2$V!sM'OB!s$'!se1!s-'Q!$P`~!$P`e7!&~:%^!&H`%ZfYQ8W!&HK1!&}x4O!&HK,!#X%>!#W9\!s-&!$M]h!&1q%g02m!zB$w!{j&!%++'PO!%6_&!&zq&fKQ2DQ1`!&K<2Q2F!&zU:f;OOf:Q8wf9Q2<f8!v$/ei2W2W!%,f$Wi2X2M!yk%Xi2Y2M!%-n$Yi2Z3HRC!s3$Zi2[4SP6!$NP$[i2\3LO!%91$\!s+$U!s+$V!s+$Ri2]2fc!s2$]i2^1F!s1$^!s+$!%-5$!'$$$!'$<$7i2_3s1!st%_i2`3s1!%2h$`i2a2s9!s2$ai2b2s8!s2$bi2c2s!'%0$ci2d2s!sp%di2e2s!t&%ei2f2s!t<%fi2g2s!u2%gi2h2s!wU%hi2i2s!tG%ii2j2s!tF%j!s+$?!s+$@!s+$Ai2k2tp!s2$ki2l2g!s2%li2m2s!s2%mi2n2r!%CI$!%5i$!t|%!u6%:!s+$;!s+$<!s+$=!s+$>i2o2a!tF%oi2p2r!vW%po").
Qed.

End CloseR.
