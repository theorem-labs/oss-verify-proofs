(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Crc6p.
(*         (E16 raw deflate,           ;             's               (a)): the inlined read_buf at wrap 0 too. The
   section takes [rb_wrap (ds_wrap ds)] in place of wrap 1: [rb_ck] (the adler32 path) asks wrap 1 itself, [rb_tail0] is
   the raw path (       : wrap neither 2 nor 1 ->        , no checksum store, next_in / total_in, to        ), and
   [rb_run] splits on the wrap.
   E14 (gzip,             's               (a')): wrap 2 too. [rb_ck2] takes `beq wrap, 2` to the crc32 call, [rb_crc]
   is the call (Crc6p.crc32_run6p_rl, from rom_local6p's crc-window conjunct), [rb_st2] the store from its return. *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6Bp () := KReplay.lz_vm "#%&]C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P:FillWin6Ap2RI!u+m!s}&Model5fw_wf!t|^!v2@9ds_w_size!t-y<ds_hash!t1a!w774CSTL!sxp5LREGSC9!syZ2E1!ss'Mem5fp_sp!tna2DP5DPImg5psegs!~F>Z02!|d25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!v&j4fp_S!u4@1!tU=add!tU_8DSLayout8dsl_SIZE!uKnW!vx>t!u+ip_window!v?=mul!zrnPV!u-h6p_prev!tgnHD!tgkhead!tgj7fp_strm!tik!srdZ!yN'z!{Tq5fp_IN!tih5zp_in!#9ek6ZIface7arr_lenI!#3m>!#<3y8cs_input!t,y7ds!y/%!#?Fw6wf_wsr!y>nwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{]o!u34a!u3z;cs_avail!u4|8wf_inle!v;~ws!#AU72eq!~ro!tD4l!wYy9ds!#>T&!~q~z!u3y>!u3+!#K=q!wD3pl!#75|prev!{s}wmask!yQ~_!t-$!#E#;sub!w\}hs!t&~!x`~head!x`}h!x`}!#T0'!t1q!u8/9!xF$hif!#A7y=!#VC'!t2q!#5J2ins!}+}inser!v?z;!#DP$star!v=z7wf_loo!zb~looka!|t}5wf_sl!t&}m!yQz>ds_match_!xL~5wf_ih!u7y8!{b%_h!#8F}w!#3~}igh_wate!#K>}t!#I1}tota!#I1|7wf_wrap!u6y7ds!t+%8!t+[PropExec4getrK!#nYC!#on,!#JD,4True01!#S$_SymEx2Expr2zw!#d9?3!#Kp9x00I!u~[6CatSim6msteps00!vofmks!#4;\!#kD'6Segs6p7s6p_rom!#rx;4bool!#i?=3eqb!wfj6sz!z2$!st^9!st%Tac6reg_inK!uN<list!#vX-!sF81K!v6A2!#Z[i3z!xBg!#p`,3FRM!tj_6MemRel6mapped!spf9!s7$_ou!u^q2LFC!#q57notK!#{4B2!#gcg8dsl!#a\$!tW75proj1!t7h;!t7$calars!swm!#Uh$A!swh9dsl_prev!sunheadA!#iug;z!v^j!sw'9zsl!#hM%!|/e4cell!zq<3na!#4\>!sE$1!z?86eq_ind!#7g;7add_0_r!v0h<zsl!#c:+!{v<!#65jA!#9$$32_u64_zero!u]<>pow_pos_nonnegI!#?U<!#;2<:pow!sf&K!#c[:1!#<8;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vX$!$1M=!#:c$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#@==!v>$!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#B'A1!sxA=!sx0C!zt<4find!#>S8iff!}/<6modul!#3G<8eqb_spec!zb<7reflec!ze$!sI'5Lists7ListDef6Forall02I!#8~^!#Fb$8sidecond00C!stgc_denot!#HLh3mkEC!#:K;ap!#I[jNoVals!#HSjfam!uujF0'K!xQo5!st_!#My,4e!#3M$!tjo1K!$Fp?5Instr;branch_!sX&!uDo;!stp<!stp!#Bq88!#Bq$_r!#Udd3rdn!#LVC1!$KZ:?!s<26BvBase=bytes_le_to_Z!#FZe<cell_read_at!#:BH!$?><6of_nat!sF<9mod_small!#8r5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!y29!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#;?;3na!#Bz8!#?;13C!|ji2ed!u#69SatDivModCZ_mod!#Hx%!#I#'!sW4!#Gv:2!z`D5Psatz06!sOK4!v:>3Pol!#C?E!sp&2!u>N!s{7!#IP+3!sD@!#GpF9!sJF3!#AAB1!#@Ke9scs!#@Ln=!tj%_o!~y$!#OQ73a!#:fs3!u3i7pins_ok!#Ma<prod00I!u2o0K!t<A!#M<E4!{iK5!sOK7!tCE5!#4@jvv!x+i8vb_goal!#zrl;Lmatch!$-o%b_range!t+x2wb!u+yp!u+~l2p!#n~j3vf1!xtjf!xt'!~qirg!su$!#Q+e6region00K!srm!#8Qf7flat_ok!#Q'<snd!t6f6sok!t5@fs!#9{i8!w{&!xrj;symex!#Y~$!#sppfwC!tqi4RVal!ynf9sym!$m@%1!{Ygsentry!#;x`!ti5!#ZTf3run!y5j!uZ$!ti%!{C<6length!$ZG=N00C!$'r?;bv_unsigned!sPA5bv_eq!~ygregs_ok!~\h_reg!#7<jchang!#|K`!st-sr_pins!u\f5sr_i!#6'ginv!w?i4s_pc!snf9mem!#JHd!vF+_log!{+A4BvWf!#s39x01!#70o9LREGS_via!#\d;tra!y9h6sr_ge!#;0i:!$0y$_sub!#P`E7!#wa75False00".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc 192 mem S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6p ROM.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation RI := (FillWin6Ap.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6Ap.CSTL ds).
Local Abbreviation LREGS := (FillWin6Ap.LREGS S sp ds).
Local Abbreviation LF := (FillWin6Ap.LF S sp p ds).
Local Abbreviation moreof := (FillWin6Ap.moreof ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6P_LO <= x < IMG6P_HI -> False.

(* [comment removed for export] *)
Local Abbreviation RI_updW := (FillWin6Ap.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updZ := (FillWin6Ap.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_transport := (FillWin6Ap.RI_transport mem S sp p zp ds ra regs0 ROM HFW ROM_local HLFimg).
Local Abbreviation RI_lookahead := (FillWin6Ap.RI_lookahead mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_ins_h := (FillWin6Ap.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6Ap.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water := (FillWin6Ap.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation zst_keep_S := (FillWin6Ap.zst_keep_S mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_W := (FillWin6Ap.zst_keep_W mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PV := (FillWin6Ap.zst_keep_PV mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HD := (FillWin6Ap.zst_keep_HD mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_Z := (FillWin6Ap.zst_keep_Z mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_IN := (FillWin6Ap.zst_keep_IN mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_window := (FillWin6Ap.CSTL_set_window ds).
Local Abbreviation LREGS_via := (FillWin6Ap.LREGS_via S sp ds).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P20 & P21 & P22 & P23 & P24 & P25 & P26).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold FillWin6Ap.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 112) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(* [comment removed for export] *)
Local Ltac cellZ HRI acc name :=
  pose proof (acc DPImg.psegs _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI))))))) as name.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ns_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x170)) : word) m s6p_rom)
              (mkst R (if cs_avail_in (ds_strm s) =? 0 then ((waddr! (AddrP.f_fill_window + 0x2f4)) : word) else ((waddr! (AddrP.f_fill_window + 0x17c)) : word)) m s6p_rom)
    /\ LREGS R /\ getr R 27 = zw strm /\ getr R 12 = zw (szwrap 32 (cs_avail_in (ds_strm s)))
    /\ (forall r : reg, reg_in r [12; 27]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWin6Bp ()) [] "#+zcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng005TS1Ap,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006dg008BS1B!sQ$O1g009bS1C!s5&f1O3g00;E!s6$f2O2g00<WS1D!t;-2dsf5O4g00=jg00?7S1Eg00@DS1F!uv-1!s+1!s%2!sM/!vH&GO1S1HO1S1IO1!s$,S1J!s5/!s9%KQ!t:6!s/%JO1S1L!sW3MQ!tk9!sO4N!sO1!tY+S1O!w=B3HFWO<g00@bS1Pg00A=S1QQ1O!sT$O2S1RQ1Q!s3$g00AYS1S!t:'!ux&T!s6$!vH2!sB&UO1S1V!s2%WO1S1XO2S1YO2S1Z!wm$B6Q1EQ1KQ1MQ1NQ!t}JQ1PQ1Qg00CBS1[p,1SO2S1\!s:&`S1]p,1Sg00D=S1^O2Q1YO!y,%EK!t>Zg00FWS1_Q1[g00G3S1`p,1pO1O2S1aQ1QQ1]Q!s:'g00HAS1bQ1TQ!zt+O2S1c!tZ&S1d!t]$H^!uu]!tX%IkS1e!tX,f!tX'!s:&Q!tA+!t>$K7!t>cLDS1g!t>,h!t>'!s:&Q!uk&C!uk-i!tP/MP!tPcN_S1j!tP,k!tP'j!wB+OkS1l!tC/Q9!tCcRFS1m!sI$!tD%nQ1_!tD$!s;'g00SQS1og00TiS1pg00UGS1qg00VfS1r!v-'!sd$s!xu+t!tn$XD!y=,!vZ,!s,$g00Ya!u4WS1uO4!u9'!~{/:!}E%vO1S1wO1S1x!zb1y!sX$!t],!sb/!s%+w!#4+-zO1S1{O1S1|O2S1}!uJ$Zn!uJ<Q!ti23!sH/O2S1~!s@$C!tQ2{O1S20O1S21O2S2!xI%\KS23!t8C!x3&]gS24Q!wR-S25!sk$_HS26!t}I[g00`dS27!sn18O2Q1_Q28Q1SQ!#5i%9O1S29O2S2:O2S2;!t9$bFS2<!t~F]Q25Q!s}%s!s_$ce!s\7f@f>O4g00eAS2=Q1pQ1Bf@O1!xA-3g00e[!sc8Af?O4Q!s^&oQ!zt$g7S2>fAO1O2Q1c!sd$hW!sd8Bf@!sd'g00j4fB!#3v$3g00kY!sY8CfA!t?4m5S2?fC!t?%!u+0nS!sk8DfB!tF,102fDO1g011RS2@!zw23O1O2O3g011o!sr8EfC!t_,CfE!zH03g013K!s^8FfD!u?314gS2AfF!u?%!sk06E!sk8GfE!u?-7dfGO1Q2@!{`2!u:,9G!sm8HfF!z^01:gS2BfH!tW%_Q!s2%Q29!#5d$1<!uI9IfG!sm1=hS2CfI!sm%QQ!s2%g01?HS2D!s>%!sv$@j!sv8JfH!}2,1BHS2EfJO1!sY$Ck!sY8KfI!{e,DfKO1Q2EfK!zJ'2g01E!uz9LfJ!u31FcS2FfL!uz+!s2$Q2:!u&&HH!sm8MfK!sm1IdS2GfM!sm+!s2$!sm,KC!sm8NfL!sm1L_S2HfN!sm+!s2$!#31,:O1S2IO2S2JO2O2Q!#5%8fOfM!vq'Q24Q1rfO!#9I$Q!#4m8fPfN!tW-Q27Q1rfP!#4a$K!tZ&K!uE&Q!#4F8fQfO!w[,!tC$QO1O1!ss&Q!tO&!{k$Q1q!s:-!v@$N!v@9RfP!v@1O_Q1rfR!ti%L!ti&LQ!v-%g01QA!sn8SfQ!sn1R_S2MfS!zs+!s2$Q1TO2O2fPQ!#J23V!se%2!#L@$1T=S2NfWg01UDS2OQ15!wf$8O1S2Pg01UgS2QO3S2R!td$VCS2Sp,1SO1O3!sn+Q2NfWQ!sd&TQ!sW%TO2Q2SQ2@!tK$!#<E3UO1S2U!#<B'2VO2S2WO1S2X!t$;!sh+4O1S2Y!s^%Z!t=&[!t=%!#G0$!sR-1!#Je,!s8/!sj$\O1S2]O1S2^O!#K$/O1S2_O2O1S2`!t]>1Q!tU'a!tU&b!tU&!x%'O1S2c!uG@2\!sL%d!sh&e!sh&F!#Jv,2fO1S2g!sn=!u;%h!si&i!si&TO1S2j!tL>IO1S2k!s\&l!tG0!vG%9O1S2m!v0'nO1S2o!v-@1H!sQ%p!s{&q!w]'!v1,g01WMS2r!t2&!t,,s!w7%tO3!xk<1Q1GO1S2u!sX%v!t4&w!u1,!vO&xO3O2!s$/g01WkS2yQ1=!s%$Pg01XES2zQ1Eg01YNS2{p,2fxfY!tA$;!yZC!#S7,!{-'S2|O!yW-}O!yf0~!t{%30fXg01ZUS31O5Q!tD'0g01[fS32!}N%\FS33!#3y%W!sf$34Q1!{K$!tk2!tq81Q!tY/!tV035!tV&6!sq7!uF%!u0137!sX&8n010!s#$20000fXQ31O5!x~%!#3o30O4S39!yA00!|I1!x3%3:!t+&;!x3&!#LZ&1S3<O3S3=!sj<HO1S3>!se&?O2S3@Q2Sg01\cS3AQ29Q34O2!#4Y$6Q15O1S3BQ2=Q32g01^1S3C!w>$_>S3DQ3BQ3?Q!s/&;g01_^S3EQ3BO1S3FO3O3S3G!y_$`>S3HO3S3I!tf,2f1O2S3JQ2Nf[f1O2O3!#[Z$i201rpB1120!zJ'i211RpB0121O2f0!sk,YQ2R!u|$!#6a7ZQ!#6S$X!s>5!y/$`!s>5bO2Q!#4-3ZQ!#3k$g!s>5iO2Q!#383ZQ!~z%o!s>5!~=$!}g0ZQ!}D%!}74!sa0[!uA:[!uA:[!uA:[!uA:[!uA:[!uA:[!uA7[!uA9Q!#3K,Q2zQ1E!}{+]Q30f\Q!~71Q!~2$Q!~,+[!{B%K!~,%36Q!|f4\!|f-!|Q%!{k/!{K$Q!{F&K!{F&3BQ!zL+!zC%_!zC/!z>1!z97]!wX:^!wX:^!wX:^!wX:^!wX:^!wX:^!wX7^!wX:!s_/_!u#:_!u#:_!u#:_!u#:_!u#:_!u#7_!u#7!yW>aQ30f`!yWB_!yW%L!yW=`!yWML!yW<c!yWQa!w>:b!w>:b!w>:b!w>:b!w>:b!w>7b!w>8!s]/c!te:c!te:c!te:c!te:c!te7c!te5!x{>eQ30fd!x{Bc!x{%M!x{=d!x{MM!x{<g!x{Qe!v|:f!v|:f!v|:f!v|:f!v|7f!v|6!s[/g!tK:g!tK:g!tK:g!tK7g!tK3!xG>iQ30fh!xGBg!xG%N!xG=h!xGMN!xG<k!xGQi!vb:j!vb:j!vb:j!vb7j!vb4!sY/k!t1:k!t1:k!t17k!t11!wk>mQ30fl!wkBk!wk%O!wk=l!wkMO!wk<o!wkQm!vH:n!vH:n!vH7n!vH2!sW/o!so:o!so7o!so/!w7>qQ30fp!w7Bo!w7%P!w7=p!w7MP!w7<s!w7Qq!v-:r!v-7r!v-0!sU/s!sU7s!sU,!v[>uQ30ft!v[B!#W6$3Q!v[=t!v[MQ!v[<w!v[Qu!ul7v!ul,ftQ!$&'UvfuO;!#U=$`^S3R!#sY-fw!so%!sj&fvO9!sP%aiS3!#Qz'!sy,fwO4!sG%c:S3Tfw!#]l+OO2S3UQ1O!vR&T!t&%Q1^!s7,!#{m'Q1c!s</e!s<8!#yO'i!s</!#Rs%Q1l!s<$g01dDS3Vg01eQ!v43dsO4S3W!vQ%fw!sm%1<g01faS3X!w'$@!sD&0O1g01g:S3YQ1?O1S3ZO3O1S3[Q!sP'fyf1O1Q!s?%!#R2&21x!xH$2!w5&w!#d/$!s$1!zn>zQ30fy!znBx!zn%\!zn=y!znM\!zn<|!znH!yY2y!yY1x!yY$Q!yT8z!#eI$3TfzQ!yB1z!yB3z!yB8z!yB8z!yB8z!yB4Q3VQ!x|+z!x|'Q!xP/|!xP4!xK0z!xK7g01g\!v10{!v1'fzg01hjS3]g01iES3^!sN;O8!{3%jVS3_Q1E!sB$p!vP&g01kgS3`!s>6m6S3a!s>6nES3b!s>$!u}+!#3,%1SQ1r!u@$6g01oVS3c!sf&2zp!sA'4!uS'f1O3O9g020eS3d!sw&!#h%%[O2S3eg021mS3fQ!s%7g022LS3!#CI%hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3n!#^0+5g022kQ1pQ3e!s+$!tH$}f0Q!sL0i231z!zX$3f0p,1Sg023GS3o!#[|%6!s_&|!t~$!t/33h!s{$!v>9|O1Q3]Q!vb%!sJ=O6S3pQ!v`%}!v`+|O1O4S3qg025:S3rQ!wi%}!wi$|O4S3s!zM$pQ3qO2S3tQ3rQ!xM%!sJ-u!sJ$sQ3tO2S3v!sJ$_!sJ2w!sJ$uQ3vO2S3x!sJ$!yz1}!yz+|!yz$Q3wQ3xO2!uT$R!sQ9!~$%|!~$>}!~$+}!~$2}!~$3}!~$8}!~$8}!~$8}!~$A}!~$7p+01@!~'A}!~'7f{O3!s$-7!z9'!$3/-Q2PO2S3yQ3j!#7F%!#h1$5g025U!s9&}!{Y%zg026nS3{Q1TQ1XO2S3|Q1_Q1[Q1TO2S3}!#wH%1X!#uQ$1[Q1YO2!t~%S3~!s/&40!sN'TO2S41g027VS42g0282S43!t,%f1O3pB0000i242Ha!|&$4S44Q41Q42!si'!t-+!v-$4S45Q!to%29O2S46Q!td+29!td+2:!td+47!s/'8!t#&!tO%29!tO,!tI'9!tI0!sk,!tI':!tI'IO2S4;!tI-I!tI,J!tI,<!s/'=!tI1I!tI5>!tI1JO2S4?!tL1@f1g028VS4Ag0290g029V!w,'O2Q3}eS4BO1S4CQ4<f4Q!s3%DQ47f7!s3&EQ3~Q1pQ3Eg02:7S4FO1g02:cS4GQ!s3&;CS4HQ1pf1O2S4Ig02;aS4JQ1p!sE$<?S4Kg02<cS4L!s;'=NS4Mg02=mS4NQ4Ng02>MS4Og02>mS4PQ!sQ&Q4MQ!sG$Q!sB$?QS4Q!sB:@5S4RQ1pg02@`S4SQ1p!#7m$4Tg02ACS4Ug02AjS4V!sA$3O2S4WO4g02BMS4XO7S4YQ!t,9Q!t$$Q4Wg02BmS4Zg02CTS4[!s<$!t9%!zz$\Q10Q19O1O3O4Q!s{%]O7S4^Q3YQ4NO1Q4^O8g02D7!t7,OO2S4_g02DYf0f2Q4AQ32g02EKS4`O2S4aQ!#o6%2Ekf0f2O2Q4`O3dg02FW!u_%f!tA$S4bi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!yo$8S4c!su$!$#a%f0O2S4dQ1_f0!{F$S4e!#L=$!sE%!x`$fQ1_f!$+m&!zA-8S4gf0!#39$p+0!#y'%4hffO2i297__arith!tU$9i2:7__sat32!s7$:i2;!s7&0!s7$;i2<!s7%28!s7$<i2=!s7&7!s7$=!s='>!s=&9!s7$>!se'?!sv&1!s7$?!t5%O2g02G6S4iQ2!$3y$2GOS4j!#E#&zO2!|l$Q1[!#L$%pQ3z!s4$!sa%o!#5j%~!uT%k!z2$g02HQS4l!sW&!s<%3Q33!s1&!}5$3!v9,@O1O1!#G#%2Q!s^+!sF+A!sF'!#P+=p+01FQ30p+01EQ31O5S4m!#HE2f!#H07!sY,!#H3F!td+D!ui%n!#HB:!xc$!#HE:S4o!#HH,1!uh3B!uh+S4pg02I4S4qg02IUS4rg02JcS4sQ1E!tV$g02KoS4t!u>$g02M9S4u!wp$DQ1!#@a$!s0$Q2W!s/&!#=M'!s5&e!s51g!s51j!s51!$F\&!s6'!$18'!s6&C!s61!uJ+C!vN%vQ3E!~W$!#<|/!s$&g02MVS4w!s0$NcS4xQ2>!sc&Q2A!s0+?!s0'1q!t+/O4g02OnS4yO4S4zO3S4{g02Q8S4|g02RFS4}Q!#FN9!s%UnO1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GQ1[Q3nQ!uG5!sF%HO1S5IO1S5JO1S5KO1S5LO1S5MO4S5NQ3DQ4rQ4|Q5MQ2PQ3j!sp3!sT%OO1S5PO1S5QO1S5RO1S5SO4S5T!sh%g02STS5UQ4`g02TbS5Vg02UTQ2Ig02VbQ29Q5SO2S5WO2S5Xg02X0S5YQ1[O1O4S5ZQ3EQ4rO1O3S5[O3S5\g02Y>S5]!z{'1pQ2yQ4G!#Tk$5^Q5^!}Q'>Q5^O1S5_g02Y\S5`!{z&FQ2S!#DQ$n!y&$ZbQ5^f0O2S5a!#4w&g02[DS5bf0O1!#J]+3O2i2@2bs!}S$@!}[&3g02\AS5c!}&'!#K=2!s/+f6Q!u0$!s@-p!~<&!sI+0O3!s|%Q3|Q40Q44Q45Q46Q48Q49Q4:Q4;Q4=Q4>Q4@Q4CQ4<Q4DQ47Q!#?x,Q4FO1Q!#?n%Q4IQ!#?Z%!#=ZE]QS5dQ4W!#=:%Q4_Q4b!#;w$!#;k$!#;b$!#;Z%5e!u9+f0!u2%1!s>$ff0!vV,!#9M$!#9j$:!#9j$!#:/$!#:;-!#:0-!#9}-Q4j!vN-!$A8$bQ2Pg02^8S5g!|z%5hO2S5iO2S5jO2g02^XS5k!s_,5jg02_;S5lQ1PQ1kQ1_!sC/O2S5m!#=U%!sB1!t@-!#Iw$5nO2S5oO2S5p!t8$_fS5qQ1kQ5m!s+$pg02`OS5r!sq$kQ4Ap-0Q1k!$Hc$2a5S5s!xa$p!t7$pf!#F8$!#Ft$p!z;%aZQ1_f1f0O2O1i2A1y!sJ$A!sP%S5t!ys5Q4A!y_/O2Q5jQ5og02b8S5u!t@'!s%/S!tL0!s19!#CH$p!t+%g02b^S5v!tv+cAS5wQ1S!ty&4O2i2B1m!sc$Bi2C1n!s1$CS5x!ve$T!tt'TO2S5yQ5iQ5nQ!tl9b!tlFb!tl/Q!tg'Q5wQ1b!tb,!t]%!tX'z!x9%!sZ&!xB%{Q5h!yj%ceS5|g02dJS5}!t\,5gQ5g!tT:5}!tN'gf0O1!t>&2S5~Q3nQ2PQ5{O<OBOBO<O6!~5H!#M2$5nO2!#M/+!s4$!#M/$5o!#M/'60!s/%!#M+/5n!#M+2!#M%/!se,!#L~$Q4CQ60Q4DQ4<Q4EQ47f:!#LS$61!#3YEK!#3Y8!#Ko7Q!#JfAg02diS62!xB$W!#J^%2VO2S63O3Q4UQ!#Jw%!#Jl$WO1O3S64!#Jo&65O7!#Jl+!tPX!tE$Z!t5-;O3S66!t0&O7O8!#5i@!yF$PQ4d!$Lp$f0!u5$!$`L$67!#3i$!#J6'J!#J62!#64,p+01FO!#Ii$9i2D!#Hq%4!s7$D!#6JXi2E!sm&3!s7$E!ss%O4O3O6O8Q3eQ!#_+,2yQ!#<?-5_Q!#<2'E!$Ek$g02eLS68Q!#E7$FQ!#E2~!#E2Q4n!#D{>Q4wO3Q!#Dq'D!#Dq'D!#Dq'D!#Dq-D!#Dq$Q4yO4S69Q5G!#Lg$2!#?-%Q!#>z+Q!#>u%68Q69Q5MO2S6:O3!~u&@O2eQ!#Hn+Q4zQ5NO4eS6;Q4qQ4rQ4{Q5TQ5[Q!#?8+Q!#\d$4vQ4vf5!#?'%4vQ!#>}'4n!#>wc5eQ5f!#QK-MO1O1S6<!#=Ud4v!#<5/5gQ3jO1S6=O2S6>O2S6?O2Q5kQ4vQ6?Q!#=:%QQ1[Q4vO2S6@Q1_!sC%O2S6A!|T%!s<+!t&/1FQ17O1S6BO2S6CO2S6DO2S6EO2Q5qQ6@Q6A!s+$EQ5r!s/$@!#=7%6@O2O3Q!#=2<5t!wG%!#8;%4vO2Q6?Q6DQ!#<L^!#;_'5yQ6>Q6C!#;T_!#:{'5{Q6=Q6BQ5|Q!#:fK~Q3jQ6B!uW&6BO2!#:VE!#:J$6C!#:J-!s4$!#:J$6D!#:J+F!#:J56C!#:J?!se,!#:J&!{'76F!#:V$Q!#:O$4cQ!#YV0!$]X$6Gfn!#6O&!#5O$!{9Y!s+$!#692!#6'DQ6:Q2P!#38$j!#38>SO2!#35?TO4eS6H!#35,!#M?'!~ZGg02fV!#WW2I!v@%IO2S6J!#dc$6K!wJ'JO2Q4?!}H'j!sb3K!sb%L!#[V%S6M!wz-!xg$Np-0!z?&3DQ4Fg02gGS6Og02h3S6P!#>8$h\S6Q!s1%iEQ1pQ2r!$iD%S6Rg02ifS6S!sj$hO2S6TO3Q!s6&gO2S6UO3g02jOS6VO2S6W!t9%Q6W!#@L&!#8F$!#es'k;S6X!{O$X!tC%kYS6YQ1pO1f2!s;%Q!s6=!#fV$2O2S6ZO4S6[O4O4f1!sH'O4S6\!#AZC!#?n?!#eb$2Q1V!uy%]Q5dQ4T!#@z'!#df,K!#fw9l7!tFVW!t62_Q6^O7S6`!t>B!#BO;!t<@TQ4UQ6]!t<&g02l[S6a!sX7f4O6S6bO7S6c!tY+6_O8O8!#BsBi2F4__x!|a%Fi2G4__p!#fV$G!zY,!#Q}$!#_A%6dQ4iQ6d!s<&!#cl$O2S6e!#fb+3O2f4O2S6f!sL&3!sb&g!{e/!#Cf-!s+$F!s+$Gf0Q1_Q6LQ2:O2Q6LQ6Mf8f<fiO6S6h!#4U,!#4=G!#3P%68Q4zQ5XO2!s1'!#YE%2O3S6i!#3R3ZO4eg02m?!#3Q$O2S6jO6O6O6g02m`S6k!sU/!#[_$5NQ5\O3O4S6leQ6lg02nmS6m!si$!t,'EQ69O3S6n!s['Z!s/'T!sm,!#Z}'O3S6oO3S6pf0O4Q!tD+EQ69Q6pO4S6qeQ6qg030AS6r!#dz%!#dw$GQ2RO2S6s!$[?9!sJ&TO2S6tQ2XO3S6u!sG6[O2S6vQ2`O3S6w!sG6bO2S6xQ2cO3S6y!sG6eO2S6zQ2gO3S6{!sG6iO2S6|Q2jO3S6}!sG6lO2S6~Q2oO3S70!sG6qO2S71Q2tO3S72!sG6wO2S73Q2xO3S74Q42O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2f\Q6rQ6uQ7;fX!s1$wQ7:fT!s1$yQ79fP!s1${Q78fL!s1$}Q77fHQ6rQ70Q76fD!s1$2Q75f@!s1$4Q42f?Q2QO4!s$3!u-,!w|$Q!#Ja'GQ!#hm~!#hmZEO1O1!#JmME!#Jm'E!#Jm'E!#Jm-E!#Jm-7<Q5G!$e>&!v6+t!v6&7<Q4}Q5HO1S7=!sL4v!sL+g030\S7>Q5GQ5YQ2_O1O2S7?!sY4x!t#1PO1S7@!sL4z!sL,5YQ2fO1S7A!sL4|!sL01TO1S7B!sL4~!sr1nO1S7C!sL371!sL,7>Q7@!sR$!%1W$7D!sT43!tH1!$nx'7E!sQ&4!$'k3O2S7FeQ7Feg031jQ7<!z0%3Dg0338S7GQ1pg033XS7HO2S7Ig034fS7JQ1pQ7HQ2PQ5GO4Q3DQ7IQ!s=+1TQ7=!s=52ZQ7?!s=6aQ7@!s=6dQ7A!s=6hQ7B!s=6kQ7C!s=6pQ7D!s=6vQ7EO4Q3EQ7I!{#7S7KO3S7LeS7MQ7!~=$1PQ1\Q1_p!$x]0!s%~!s%N20O1!s$AS7N!sIC!s$AS7OO1S7PO2S7Q!#g@%!%%M'WO2S7RQ1_Q2WQ!sJ%SO2S7T!sM0!%C8,7UQ1_!#4j+!sY%VO2S7W!sY'f!sH$e!sH0XO2S7Y!sH'h!sH$g!sH0ZO2S7[!sH'!#i10!sH%\O2S7]!sH'!%?-$!#5^'!sI%^O2S7_!u21!$|o'2S7`!s[$!%&++!$zH$z!vE%aO2S7bO2S7c!sh1C!sh-d!sh$C!sh2{!sh%eO2S7fO2S7g!w,1!#6}&F!sN%hO2S7iQ1_Q7hQ1FQ7NO1S7jO2S7kO2S7l!#;3%mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2!{K$\Q7Q!#X~X!#De%!#dGn!#Fu93O6S7uO7S7v!#HP+Y!#FqB!#F[$S7w!#F^&PQ4df!wS$xQ4f!#Ek3GS7yf!$8|$]!~R8!${_'!%'q47z!#ch&7!$Er$+01JO3!#FA,!#[}T!w[~!w[M7u!#L+@!#hw17zO2!#ht$!#ha'O7S7|!w},!#hGE!sp%!}N$}!#NB&7~!x]I!xZ+f1!#hM'!wc+O2S80!#hG$!t,$81!xs5f0Q1\!x1jO4Q6rQ7TQ7t!s/$RQ7S!|z~!|zO!wM@!#uH$OO2Q4U!#{O,7u!#mr-!#R2Cg035F!xE&63O3S82!y%'!x9Q!x7$Of0O2f!%9Z%1[Q2@f1!#o~$83!#mX0!x6,Z!$HO$+01K!}B~!}B~!}BQ4W!}/2!wsI82Q4ZQ!|y+!|vWf0!|n&Q1_Q83!|l$!wY9R!wYk!|j&WQ7s!s/$UQ7V!|j~!|jlTQ4Z!|b<Y!|$T_!$B#%!|$$!#:s6f0Q1d!#BV'p+01I!{r~!{r?!#d01Q6OQ!#c~%35i!s-%6!vB$1TO2Q!#cc$PQ1p!#ci&fQ3gO1O2Q6UO3S84O3Q6VO2!#cb+S85!x++!#c3%[!#bn-!#6&}xO2S86Q4U!#c;&GO2S87!xT'6b!xT/!tLP!#AI95O6S88!#=2Hg037;S89!s4$\Q87!#T^$!#3187~!#b'D!#a{$!zJ%i2H4__p!#b7$HS8:!xX0!#7c%xf1O2f!$rb$f!%LH%f!%c@%f2!#3?$!#3F&f2!#3E,S8;!#as:!s+$HS8<f0Q1aQ1}!#Hn-!{U-D!{Z%6!{Z_!#3s%YQ7rQ6rQ1fQ7X!$9Tx!#jEV\!#==0!#3TLS8!$<$$QQ1Tf0!#3G3S8>f0!#NO'p,3PV2!#sD/!#3B~!#3B,Q8:Q!xU%f!xU2e!xU2H!xUh[Q7q!xU$hQ7Z!u%[=Q!v\%g!v\+HD!v\~!v\=!}F0!#5x4!#r,%1Q6[!#5x~!#]5&2S8?!#5},UO2S8@!#5}e!#5bJQ!#5]+@!#5]n!#5U$!#5R6!uo%!#5W'!#5#Bf0Q1hQ2!%cV,!yZ,+01Cp+01G!{Mh]Q7p!{M$kQ7\!{MZ7wQ!#S;+!#Yn+!$7W+8A!$751!#HV~!#HV~!#HV065O7S8B!yE0!#G]R67O2S8CQ!#Q<:k!vXo!xb&_Q7o!xb$nQ7^!xbct!#_,+!#l@$!#E-~!#E-F!#E46!#Dl&jO2!s71iO2S8D!s:'TQ84!#o/%!#E'0!#6-2!s+/!#6:%4!$%A%4O2O4f4!sD'Zf4!#ER+!$%P$!s]2!s6%!sc%3O2!sV1!#74E!#5GEVQ1pQ2\O2S8E!#6s&HO2S8F!$D;%!sG%!}a$G!#?$3!$$tr8F!#89'!#FU86O6!tNF!t7FE!uBa!tm:7O6!#9]JGO3Q4Z!#9R=!#9VJi2I4__x!$@%$Ii2J4__x4!s4$J!#9r<!s%%QQ1]f2!yr$1O!$jy,4O2S8Hf5O2Q8HQ1Pf8Q1_Q1]f3f4!#HZ/4!#Ty0!$'XBI!s+$J!#:n2nQ2;Q28Q25Q1s!#3;0@p+01Ap+01B!#3J$:!#3J^!#5<%cQ7n!s/$`Q7b!#Uk~!#Uki!#PH%!#UkkQQ1x!#UkC!#Go,p+01D!#^`~!#^`~!#^`T!#Eh%|O2!#^hQ!#hn/aO2!#^pa|!|t'1!st$!wm9y!wmp!|/&gQ7m!s/$dQ7f!|/~!|/l?!|/t!#He%!|4B!#HV-p+01C!|4~!|4~!|4]21!|4ae!|4c!tO$!|4'e!|4;~!wmp!|4&lQ42!s/$iQ7k!#GSb_Q6G!$@6%Gfn!y]~!y]~!y]5]!y'Xj!y'^!%+R$!x|$j!x|;!$N2$G!w2hO4!$<m7!&/%%!&/+'37^S8I!$<q%H!$<q~!$<qR7h!$<eMF!$<e'F!$<e'F!$<e-FO1!$<e+8JQ5FO2S8!&4G%8KQ7P!}e%!$-C,8IQ8JQ5HO2S8!&3,%8L!sO>IO2S8M!sO&M!sO>JO2S8N!sO&N!sO>KO2S8O!sO&O!sO>LO2S8P!sO&P!sO>OO2S8Q!sO&Q!sO>PO2S8R!sO&R!#>t$!sO8QO2S8S!sO&S!#67$!sO8RO2S8T!sO&T!|[%2!$=B7O2S8UeQ8Ueg038hQ8JQ3DQ7G!$]e$O2S8VQ7J!$]s%5FQ7PO4S8!zb$!s@0H!s@&X!s@4I!s@&Y!s@4J!s@&Z!s@4K!s@&[!s@4L!s@&\!s@4O!s@&]!s@4PQ7aO4S8^!s@4QQ7eO4S8_!s@4RQ7jO4S8`Q3EQ8VO1S8a!|&7S8bO2S8ceS8dQ8cQ6rQ!#>~+[!|C,H!|C+H!|C+H!|C/!%9S$8eQ3gf0O6S8f!x,&fQ1FQ1vO1S8gO!$o/$122S8h!t4$!t:O8e!#uw&!t0%i!t0&i!#</%!t$'j!t$Xh!s{%k!s{&k!s{2l!s{Xi!s{%m!s{&mQ!uz1n!$:&$8oO2S8pO2!#xp$:7S8q!t',f0!$`t%2!tN/g03;US8r!sN1S8s!t9&s!t90eQ8heQ6rQ8jQ8p!t5%<mS8t!u0,!t5<>KS8u!sN1S8v!t5&v!vE0eQ8j!t5%lQ8oQ1pQ8t!v0,!t09Q8u!sI1S8w!t'&w!t'3l!t'%nQ4!si$8qQ8e!s|;r!sB&S8x!su&x!v13ne!#;>,!xN2g03?cS8y!#;5%J!$tc~!$tcS!#;5N!z]=!#;%'z!}k%3S8{!vI&{!vI0!{a38yQ8z!}B-3S8|!s_&|!wy0!s_:h!sZ%}!sZ&}!sZGi!sZ%~!sZ&~!to1!#8i+S90eQ90eg03@n!x'&I!$V,~!$V,[GO!$V,PG!x7+G!x7+G!#7%-G!#@F,Q!#8_13gQ8g!s=6!x2%Q21!sB6h!s=9i!sp%!#9F,2S91eS92Q91Q6rg03B=S93!$`'%IQ8zQ7Jg03CKS94Q32g03DWS95Q!%?%$2PO3S96Q3HO4S97O4S98Q1PQ!sh3Q!sc$Q95!%>o&>O3S99!s^&:O4S9;!xw$Q!%=O/!%&E,!s9$2P!$n@&9<!#3@%3Q!$I\$9<!#Lpa!$FW+L!#Ll~!#Lls!$ESJ!%0A2PO2O3S9=Q4UQ!%-|+!#L^N8!#vV%f!%^7%9>!%Z/,!#Lb2\!v|jO4!%-B1!#3s'1]Q68Q8zQ5GO2S9?!%P:&!tr$Q9?!yT,O2eg03EcS9@Q8zQ96O2eQ32p-0g03FnS9A!zn'7O3g03GKS9B!{7-g03HUS9C!sL-S9DO4Q!sv&DO2!%P2,101eQ98eQ6rQ!{L$!zp$!u%$3y!tn+!#4H+>!%S<&!y^~!y^7v!#S0ITQ4UQ9=!yHW7x!uo&9>!y>:!#|~1H!}A~!}Au!#|_,!}AO3>!$Pc'!}>YC!}>+!yS+!#}IFH!}@d!}26MO2S9E!#3e$!}2+E!tg,O2e!|5'9!},+Q!}$,:O3Q!|{0Q!|v,:O3S9F!|v,F!|v6;!#DF&g03I2!sn/!#Pj$!sq$O2S9GQ97Q3DQ9GQ9:Q3EQ9G!#=a$S9HO4S9IeS9JQ9Ig03JAS9Kp,2fxQ1Eg03KSS9LQ50Q3DQ32Q4`Q3EQ32O1O3S9MQ3DQ1>Q7HO1g03LdS9NQ5M!#?&%!s>%Q9NQ5S!#?$%!s9%!tJ'OQ7KQ8bQ9Hp+01KQ!#A-~!#A-K6I!#@z>S9PQ4w!#@{+I!#@{'I!#@{'I!#@{-!'+{$4S9QQ4yQ2~!%__%JQ31g03MoS9RQ5YQ35O1S9!uo$7HQ4}!#@}$!s4,!$GW%!s9'7=!sB-i!sP0j!s40k!s40l!s40m!s4+5G!s=,4~!sK/50!s40!tP,5W!s=-3!sK04!s405!s406!s407!s408!s409!uc,?!s/'@!s/'A!s/'B!s/'C!s/'D!s/'E!tx'M!s|-B!t20C!s40D!s40EO!zq$!zn$3!s$aS9TQ3Eg03O>S9UO1Q3fQ5RO1S9VQ!#F4$!#[0'!#Zw'!#Zf'!#ZU'!#ZD'!#Z3'!#Yz'!#Yi'!#YX'8`Q!#H$4!$d3$7OO1O1S9W!#H5<!sB8h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=84~!s=850!s=9!u\952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!#aq8!s$cS9!}J$94Q96!s/'9Q3EQ94!#:g&YQ3E!#<_%94O2O1S9Z!sH'Q3DQ7G!s%'H!#fl$9[Q5}O2S9\Q7HO2S9]Q7JQ!s4$!s/$[Q5}Q7J!sV%!#PV$O4!%A_%S!uw%!sYBGQ1[O4!%NL%MO4!t]$]!u#'^O9S9_Q6pQ4AQ7Gg03PJS9`Q4G!%41$2S9a!s|$!s9+Q!sU$O4S9bO2Q2=Q9ag03QYS9cQ1EQ!#>b$4`Q9MQ9Og03R`Q2~!#=v$g03T2Q1pQ9PO2Q9HO5S9dQ3!%5D%8Q9bO3dQ4ag03TRS9eQ16!%h8$6f1O1Q!%%\%6f2O1f1f0!%hd+3U0S9ff3f2O2Q!s/$!%8$$9!%9h%!sN%Q9f!&jn$!s/%0O2!sh&6f3O1!sA$!%s}%S9hQ9g!sB&4O1!t$$!sB&g03UZf2!tO%f0n20!#Bl&12!s-%0i2K2b!#TX$Ki2L2b!%<B$L!s+$CS9iQ!uR49hpB112K!s+$L!s+$CS9jf0Q1;Q30Q2SQ2~O1S9k!%`/&~!wD%!uM$!sK%!uO$Q1;Q9kO2O3dO4i2M1HpB212MS9lf4f3!u/&L!%xd-g03V>S9m!#\k%L!#\k~!#\k[J!#\kQJ!#Bn'J!#Bn'J!#Bn-J!#v3-9ng03WIS9oQ9_O1S9p!yu$1PQ!&r8&Q!&r3$3XSS9qg03YaQ7Kg03ZoO2S9rQ9pO2O2Q3HO3S9s!%1E%!%zs'N!zO't!#Kj,0!wB%\8S9u!#I&%KQ9nQ9_O4!%}@4L!#D_%K!%}@$9v!%}@,!%2R$!u;$]BS9w!u;&xO2O1g03^JS9yQ9n!se$g03_WS9z!sJ&{O3!%}^%!#bm$!zb$1!&H31!y2+M!y2~!y2T6L!x~NK!x~+K!x~+K!x~/K!x~0|Q!xq0!x@5O!x@'}!x@2Q!x;+LQ9|!x;:M!x;&L!x;&~!x;5|Q!x-%Q9yQ9|!sv&!wt9!&'i@N!t:&M!t:%:0!&'i-6!s@,!&'PO!'RY$!&'M=P!&'M;:1!y|,f0!yx3O!yx~!yxU<!yxNM!yx+M!yx+M!yx/M!yx/:2!yxCQ!yx&:3!yx<NQ:2!yx:O!xd&N!xd&4!yx4:2!yx-:2!sS%!yx4!wc0P!#8i~!#8i[N!#8iQN!wo+N!wo+N!wo/N!wo05Q9pf1!wo52N!#?N$!wu&R!wu'6!wu<OQ:5!wu:P!wu&O!wu&7!wu+!%D-&:5!wu/5!sS%!wu2!~gAR!t2&Q!t2&8!~g4Q!~gL6G!~[?T!~[=9!~[0!yp+R!~U~!~UUG!ydNP!yd+P!yd+P!yd/P!yd0:Q9pf3!yd86!yd-U!yd';!yd<R!vY&S!}K~!}K]Q!}KRQ!ve+Q!ve+Q!ve/Q!ve0<!|V:S!{J&R!{J&=!{J+4!|V'<!|V/<!sS%!|V3!wc57!wc-V!wc'>!wc<S!wc&T!wc~!wc]R!wcRR!wc+R!wc+R!wc/R!wc0?!wc:T!wc&S!wc&@!wc+5!wc'?!wc/!t6$S!wc1!#59@V!t0&U!t0&A!#593U!#@zTT!#@zBXf1O2S:B!#5H8C!#5H/!ym29!ym$:BO3S:D!yd<V!yd&W!yd~!yd]U!ydRU!yd+U!yd+U!yd/U!yd0E!yd:W!xZ&V!xZ&F!xZ+8!yd'E!yd/!vh&!yd1!w+/W!w+&X!w+~!w+]V!w+RV!w++V!w++V!w+/V!w+0G!w+:X!w+&W!w+&H!w++9!w+'G!w+/G!sS%!w+-!}hAZ!t-&Y!t-&I!}h4Y!}hUXO1O1S:J!}k?\!#@2<K!#@20!y6'Y!y6&Z!y6~!y6T:J!y&NX!y&+X!y&+X!y&/X!y&0L!y&:[!wz&Z!wz&M!wz+<!y&&!vG%[!|W~!|W]Y!|WRY!vS+Y!vS+Y!vS/Y!vS0N!{t/!z$$Z!{t1!vl3\!vl&[!vl&O!vl+=!{A$5O1S:P!sH,O3S:Q!&,t'!su%!s[3!wI+\!wI~!wI]Z!wIRZ!wI+Z!wI+Z!wI/Z!wI0RQ9S!wI+R!vX&EQ9UO1O3S:S!wQ<]!wQ&!'LX$S:T!vt+>Q!wI%!'Lr&!#3=$ef0O1Q:QQ9iQ!#f''6Q:!&G+&35!#e{26!#e{':P!#e{%!#ev$!#>Q&O!sM$5Q2Qg03``S:U!s7%O2dO3S:VQ:PO3Q5]Q1<Q:P!sY$!u<3_!u<&^!u<&W!u<+@f!s?-O3i2N1b!y^$NS:Xf1Q36f0O6!sx5^!sx&]!sx&Y!sx+?!#7K%!s@%O3g03aCS:Z!#8@=`!ss&_!ss&[!#8@3_!#8@T^!#8@$\O2O1S:]!#8C:b!#8C<^!#8C&!%wM$!|f&!vZ-!tk&^!tk-!'\L3@O4S:_!tz,2Nf@Q3;O2Q3<!%q^-!s>%?O2!uA6]!uA%`!#:[52NfB!#KN,a!uD9S:aO2S:bf0Q6rQ:_Q:ag03a]!tz1!w/$f@Q3Gp+01Yf8Q4aO9g03c4S:c!ts+!']m$3:Q2QQ:U!s2%!zJ&dQ3BeS:eO2S:f!#3|/_!#;h~!#;hS`!#3pM]!#3p']!#3p']!#3p-]!#3p,g03cRS:gQ9TQ:e!y_$1Q3<f<Q:eO!&V8$<Q3<O2O6!x/&:f!xw%!w#+A!w#'>!w#->!w#&h!w#%iO2S:j!w#0`!w#~!w#U\!w#N^!w#+^!w#+^!w#/^!w#-Q!vz&i!vz&:]f=Q:i!vz+:]!vz/jQ!~W$!&/,,fB!}3:B!}3;_!#OR+S:k!}33D!}3-!'W-5S:lO2f1!}+$kQ:l!#OU$3If<f1g03d\f1Q3GQ3GQ4af0O5O2i2O2HrpB012O!s+$0O4O4i2P3A1!%J5$Pi2Q3A2!&sw$QO4S:m!sI%R3Hms!s<$R!#98$i2S4__rc!s4$S!st$Ri2T4Hinv!s4$T!&ZY$n211100001012!s/$0!#?3$Mi2U3Hf!t]%U!sSEV2H!'gU$V!sRC!#6W%!sL&0!sL-122000i2W1e!u-$Wi2X4Hsok!s4$Xi2Y3Hf!$CX$Yi2Z3Hv!s3%Zi2[5Hpin!uy%[i2\4Hsc!&w`$\i2]3Hs!v$%]!#KF5!&tU06p!&t<-!&s+-ei2^2E!u;%^f0O1Q3XQ4pO1!&DS,!&lF&!&7#+UQ3HQ5VQ5X!&8u'4S:n!$$w'3S:oO3S:pQ!&QS1:oQ!&EV-!sY,!$HaG6KQ!&D@3!%A$+8DQ6QQ1pQ6RQ6U!}O$6VO2S:q!sP&:qQ!%@n'O!%@p,!&BMBg03emS:r!$I176^O6!%<\B!&A8D!&@#,!t6;_O6!%<+L!s+$!&@0,6dg03fQS:s!~+%Q6eQ6fQ6gQ!s8'!s+8!$JD&!%Ni%Q!&?DU3XQ6iO1!&>~2:nO4eQ!&>q&Q!&>l9:pO3O4S:teQ:tQ!&>g$!&>W':nQ6!y|$u!&>95:uO4S:veQ:vQ!&-Y$!$os$!$]h$9JQ9IQ!$I3+Q!$I--3HQ!$I-+:wQ!$HJ3!$FV$!$E|5Q!$Ew%7O1S:xQ9T!#Hb&Q9VQ9XQ9YQ!$5C,9^O9S:yQ:uQ4AQ!$3K3!s@$O4S:z!$3K&Q!$3F1!tj%!$2~/:z!$2~$Q!$/2<Q9mQ9nQ9oQ:yO1S:{!$+67Q9qQ9rQ:{O!$'z':|Q!$'c3Q!$'^0:y!#SS'!$'D7Q9w!tD&}!#L+&!$':%Q9z!s@&~!$'5I9|Q!u20:|Q!$$8B!tm/!$#v7!te-!$#v%!t]:!#6p5!$#\08p!$#\-!#~O::2!u:4!#{RB!u:-!#{88!u:,!#{8&!u:4!tL'5Q:{!#xF,:|Q!#x%B!tL/!#wg7!tL-!#wg%!tL2!vX78!vX4!#wM'!#vL4::Q:{!#sf,:|Q!#sI?:<!u+0!#p=7!u+-!#p=%!u+3!t:,!#ox>:?!t:0!#ll7!t:-!#ll%!t:0!v>7A!v>4!#lR'!#kB4:|Q!#k-?:E!tr0!#gz7!tr-!s\'~!#gz<:G!sx0!#dn7!sx-!#dn%!sx-!uj7I!uj4!#dT'!#cD<:L!tX0!#`D4:N!tX/!#]R%!tX0!s`%!#]827O1S;!#]Z,O3S;1!#]8D:RQ:!#^i$!#Z12!#Yo/;!#Z1,!#Yo0;1!#Yo/8Q;0!#Yo&7!#Yo28!#Yo';0!#Yo=7!#NE&;!sj$dO3S;2Q;0!#Yj';0Q!#Xy$8!#Xy,!#X_0!wV$!#X_&Q!#XZ4!#X@0!sT$!#X@'!#W,F!sX$!#W,':bf0Q!#J3$!uG$!#J+%!s+$!#I|%!s+$T!#HsGU!sLH!#Igc!tl$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#I4D!v+$!#I4:_2N!t`%_f0O1n10212N12001021112W1112C!t8$N!s+$0i2`3Hsw!s3$`i2a2Z!'CC$ai2b2C!u/%!#E5$bi2c2_H!t,$ci2d2H!'XL$d!v;?!#Ng$e3P26!sS$ei2f3P25!s3$f!s`+0!vu9i2g3P2!%[-$g!#N_Dh3P2!%[i$h!wQ7!sS1i3P2!vY%i!sSEj3P2!$K[$j!sSEk3P2!s3%k!u&El2P!tT%l!t#Em2P!#IH$m!sR=i2n3HL'!w@$ni2o5Vwr!'Jw%oi2p3Vti!s3$pi2q6Vinlen!s6$qi2r3Va!sC%ri2s3Vn!s3%si2t3Vh!y9%ti2u3Vi!#Ip$ui2v3V!#TD%vi2w3Vsl!s3$wi2x5Vlo!#R6%xi2y4V!#Qs&yi2z7Vhshif!'LQ$zi2{6Vhmas!sU%{i2|3Vh!sq%|i2}3Vh!sa%}i2~6Vw!sP+~i303Vp!sP$30i314Vwsz!s4$1i323Vw!sA%2i333Vw!sk$3!'qw>C!#5o%2~!#5o+2~O2dO3Q1<efB!}/$!}F/!'jJ0AO1O1S;3!'JI$:VQ1<eQ;2Q1<e!$nD0!sp&!#fs-!#Ym'0Q:d!#Zd60Q:h!#Zd-;3!#db+!#H{,!+A2$:h!s/'dQ!+A-$!#I1%!#gJ-fE!#gG:!#3]-344Lil!~+$34i354Lai!s4%5i364Ln!s4&6i373L!wq%37i383L!w9&8i393LIN!s3$9i3:5Lstrm!s5$:i3;3LHD!s3$;i3<3LPV!s3$<i3=2LW!s2$=i3>2LS!s2$>i3?3Ls!{<$3?i3@2HLpB013@i3A2HK!s2$Ai3B2HW!s2$Bi3C3HRI!s3$Ci3D1s!s1$D!uZ$Bi3E4reg!s:%Eo").
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition rb_clob1 : list reg := [1; 9; 10; 11; 12; 13; 14; 18; 19]%bv.

Lemma rb1 : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 12 = zw (szwrap 32 (cs_avail_in (ds_strm s))) -> getr regs 18 = zw more ->
  getr regs 27 = zw strm -> getr regs 11 = zw (ds_strstart s) ->
  0 <= more <= 65536 -> cs_avail_in (ds_strm s) <> 0 ->
  let ai := cs_avail_in (ds_strm s) in
  let len := (if more <? ai then more else ai) in
  exists R,
    (len = 0 /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x17c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x218)) : word) m s6p_rom)
     /\ LREGS R /\ getr R 9 = zw 0 /\ getr R 10 = zw (ds_lookahead s) /\ getr R 27 = zw strm
     /\ (forall r : reg, reg_in r rb_clob1 = false -> getr R r = getr regs r))
    \/ (0 < len /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x17c)) : word) m s6p_rom)
                     (mkst R ((waddr! AddrP.f_memcpy) : word) (wbytes m (zw (strm + 8)) (Z_to_le_bytes 4 (ai - len))) s6p_rom)
     /\ LREGS R /\ getr R 1 = zw (addr! (AddrP.f_fill_window + 0x1c4))
     /\ getr R 10 = zw (W + (ds_strstart s + ds_lookahead s)) /\ getr R 11 = zw (INP + cs_next_in (ds_strm s))
     /\ getr R 12 = zw len /\ getr R 9 = zw len /\ getr R 18 = zw len
     /\ getr R 19 = zw (W + (ds_strstart s + ds_lookahead s)) /\ getr R 27 = zw strm
     /\ (forall r : reg, reg_in r rb_clob1 = false -> getr R r = getr regs r)).
Proof.
  intros regs m s more HRI HW HK HL H12 H18 H27 H11 Hmore Hai ai len. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & _ & _ & _ & MZ & _).
  cellS Hz dsl_lookahead C180. cellS Hz dsl_window C96. cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 (cs_avail_in (ds_strm s)) ltac:(lia)) as Hu.
  subst ai len. trim.
  destruct (Z_lt_le_dec (cs_avail_in (ds_strm s)) more) as [Blt|Bge].
  2: { (* [comment removed for export] *)
    replace (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) with more
      by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    destruct (Z.eq_dec more 0) as [M0|M0].
    + run 30%nat [false; true] [RVal (EVar 43); RVal (EVar 34); RVal (EAdd (EVar 38) (EVar 45))]
        [(12, ESx 32 (EVar 41)); (18, EVar 42); (27, EVar 37); (11, EVar 44)]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 65537); (44%nat, 65537); (45%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; ds_lookahead s; ds_strstart s; cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
      all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
      exists R. left. split; [lia|]. split; [exact Hms|].
      split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
      symex_reg HR (9%bv : reg) as A9. symex_reg HR (10%bv : reg) as A10. symex_reg HR (27%bv : reg) as A27.
      split; [rewrite A9; f_equal; lia|]. split; [exact A10|]. split; [exact A27|]. fr_weak Hfr.
    + run 30%nat [false; false] [RVal (EVar 43); RVal (EVar 34); RVal (EAdd (EVar 38) (EVar 45))]
        [(12, ESx 32 (EVar 41)); (18, EVar 42); (27, EVar 37); (11, EVar 44)]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 65537); (44%nat, 65537); (45%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; ds_lookahead s; ds_strstart s; cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
      all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
      exists R. right. split; [lia|].
      split.
      { match type of Hms with context [Z_to_le_bytes 4 ?e] =>
          rewrite (Z_to_le_bytes_eqm 4 (cs_avail_in (ds_strm s) - more) e);
            [exact Hms | change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); rewrite ?szwrap_eqm by lia;
                         rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ] end. }
      split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18.
      symex_reg HR (19%bv : reg) as A19. symex_reg HR (27%bv : reg) as A27.
      split; [exact A1|]. split; [rewrite A10; f_equal; lia|]. split; [exact A11|].
      split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A9|].
      split; [rewrite A18; rewrite ?Z.mod_small by lia; f_equal; lia|].
      split; [rewrite A19; f_equal; lia|]. split; [exact A27|]. fr_weak Hfr. }
  - (* [comment removed for export] *)
    replace (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) with (cs_avail_in (ds_strm s))
      by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    run 30%nat [true; false] [RVal (EVar 43); RVal (EVar 34); RVal (EAdd (EVar 38) (EVar 45))]
        [(12, ESx 32 (EVar 41)); (18, EVar 42); (27, EVar 37); (11, EVar 44)]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 65537); (44%nat, 65537); (45%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; ds_lookahead s; ds_strstart s; cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
    all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
    exists R. right. split; [lia|].
    split.
    { match type of Hms with context [Z_to_le_bytes 4 ?e] =>
        rewrite (Z_to_le_bytes_eqm 4 (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm s)) e);
          [exact Hms | change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); rewrite ?szwrap_eqm by lia;
                       rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ] end. }
    split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
    symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
    symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18.
    symex_reg HR (19%bv : reg) as A19. symex_reg HR (27%bv : reg) as A27.
    rewrite ?szwrap32_small in A9 by lia. rewrite ?szwrap32_small in A12 by lia. rewrite ?szwrap32_small in A18 by lia.
    split; [exact A1|]. split; [rewrite A10; f_equal; lia|]. split; [exact A11|].
    split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [rewrite A9; f_equal; lia|].
    split; [rewrite A18; rewrite ?Z.mod_small by lia; f_equal; lia|].
    split; [rewrite A19; f_equal; lia|]. split; [exact A27|]. fr_weak Hfr.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_copy : forall regs m s len,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 1 = zw (addr! (AddrP.f_fill_window + 0x1c4)) -> getr regs 10 = zw (W + (ds_strstart s + ds_lookahead s)) ->
  getr regs 11 = zw (INP + cs_next_in (ds_strm s)) -> getr regs 12 = zw len ->
  0 < len -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  len <= 2 * ws - ds_strstart s - ds_lookahead s ->
  let off := ds_strstart s + ds_lookahead s in
  let bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len in
  let bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len) in
  let w' := arr_upd (ds_window s) off bytes in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
                             (mkst R ((waddr! (AddrP.f_fill_window + 0x1c4)) : word) (wbytes m (zw (W + off)) bs) s6p_rom)
    /\ RI (wbytes m (zw (W + off)) bs) (set_window s w') /\ CSTL (set_window s w') /\ LREGS R
    /\ getr R 10 = zw (W + off)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r)
    /\ rdn DPImg.psegs (wbytes m (zw (W + off)) bs) (zw (W + off)) (Z.to_nat len) = Some bs
    /\ bZ bs = bytes /\ length bs = Z.to_nat len.
Proof.
  intros regs m s len HRI HW HK HL H1 H10 H11 H12 Hlen0 Hlen1 Hlen2 off bytes bs w'. open_fw. open_wf HW. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _ & _ & _ & Hin).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold zsl_input in Hin.
  assert (Hrd : rdn DPImg.psegs m (zw (INP + cs_next_in (ds_strm s))) (Z.to_nat len) = Some bs).
  { subst bs. apply (cells_rdn DPImg.psegs m INP (arr_len (cs_input (ds_strm s)))); try lia. exact Hin. }
  assert (Hlen : length bs = Z.to_nat len) by (subst bs; apply fbytes_length).
  apart 2%nat 6%nat.
  destruct (MEMCPY m regs (W + off) (INP + cs_next_in (ds_strm s)) (Z.to_nat len) bs (zw (addr! (AddrP.f_fill_window + 0x1c4))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia])
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 H10 H11 ltac:(rewrite Z2Nat.id by lia; exact H12))
    as (R & Hms & A10 & Hfr).
  symex_pc_lit_in Hms.
  exists R. split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_upd; exact Kwl).
  assert (Hib : forall i, cs_next_in (ds_strm s) <= i < cs_next_in (ds_strm s) + Z.of_nat (Z.to_nat len) ->
                0 <= arr_get (cs_input (ds_strm s)) i < 256).
  { intros i Hi. apply (wf_ib _ _ _ HW). lia. }
  split.
  { eapply (RI_updW m _ s w' off (off + len) HRI HK).
    - replace (off + len - off) with (Z.of_nat (length bs)) by lia. apply memcpy_agree_out; lia.
    - intros x Hx. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_wbytes_bytes DPImg.psegs m W (2 * ws) (arr_get (ds_window s)) off bs Hwin
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w' bytes.
      rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Kwl, Hlen, arr_slice_length.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat len))), (Z.ltb_spec i (off + Z.max 0 len)),
        (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
      subst bs. rewrite fbytes_nth by (try lia; exact Hib).
      unfold arr_slice. rewrite arr_slice_nat_nth by lia. all: try (f_equal; lia). }
  split; [apply CSTL_set_window; [exact HK | exact Hl']|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  split; [exact A10|]. split; [exact Hfr|].
  split.
  { rewrite <- Hlen. apply rdn_wbytes_hit. rewrite u_zw_small by lia. lia. }
  split; [|exact Hlen].
  subst bs bytes. unfold arr_slice. apply bZ_fbytes_slice. exact Hib.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_ck : forall regs m s len dst, ds_wrap ds = 1 ->
  RI m s -> CSTL s -> LREGS regs ->
  0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  getr regs 27 = zw strm -> getr regs 9 = zw len -> getr regs 19 = zw dst ->
  0 <= len <= 65536 -> 0 <= dst < 2 ^ 63 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x1c4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_adler32) : word) m s6p_rom)
    /\ LREGS R /\ getr R 27 = zw strm /\ getr R 9 = zw len /\ getr R 19 = zw dst
    /\ getr R 1 = zw (addr! (AddrP.f_fill_window + 0x1e4)) /\ getr R 10 = zw (cs_adler (ds_strm s)) /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s len dst Hwrap1 HRI HK HL Had H27 H9 H19 Hlen Hdst. open_fw. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _). cellS Hz dsl_wrap C48. cellZ HRI zsl_state Z56. cellZ HRI zsl_adler Z96.
  rewrite Kwr, Hwrap1 in C48. trim.
  run 15%nat [false; false] [RVal (EVar 32); RVal (ELit 1); RVal (EVar 44)]
      [(27, EVar 37); (9, EVar 42); (19, EVar 43)]
      [(42%nat, 65537); (43%nat, 2 ^ 63); (44%nat, 2 ^ 64)]
      [0; len; dst; cs_adler (ds_strm s)] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|]. split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (27%bv : reg) as A27. symex_reg HR (9%bv : reg) as A9. symex_reg HR (19%bv : reg) as A19.
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12.
  split; [exact A27|]. split; [exact A9|]. split; [exact A19|]. split; [exact A1|]. split; [exact A10|].
  split; [exact A11|]. split; [exact A12|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma RI_below : forall m m' s,
  RI m s -> CSTL s -> agree_out [(sp - 144, 32)] m m' -> (forall x, m x <> None -> m' x <> None) -> RI m' s.
Proof.
  intros m m' s HRI HK Hag Hgr. open_fw.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  pose proof HK as (_ & _ & _ & Kin & _). pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  eapply (RI_transport m m' s s [(sp - 144, 32)] HRI HK Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6Ap.LF. cbn [in_franges]. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_adler : forall regs m s P (d : list byte) adler,
  RI m s -> CSTL s -> LREGS regs ->
  rdn DPImg.psegs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) <= 65536 -> adler_canon adler ->
  getr regs 1 = zw (addr! (AddrP.f_fill_window + 0x1e4)) -> getr regs 10 = zw adler -> getr regs 11 = zw P ->
  getr regs 12 = zw (Z.of_nat (length d)) ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_adler32) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x1e4)) : word) m' s6p_rom)
    /\ RI m' s /\ LREGS R /\ getr R 10 = zw (adler32_upd adler (bZ d))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s P d adler HRI HK HL Hrd HP HPl Hdl Hcan H1 H10 H11 H12. open_fw. open_lregs HL.
  pose proof Hcan as ((Ha0 & Ha1) & _ & _).
  pose proof HRI as (_ & _ & MF & _ & _ & _ & _ & _ & _ & _ & HROMm).
  apart 0%nat 2%nat.
  destruct (ADLER m regs adler P d (sp - 112) (zw (addr! (AddrP.f_fill_window + 0x1e4))) Hrd
              ltac:(lia) Hcan ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold ADLER_FR6p; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6p; eapply mapped_sub; [exact MF | lia | lia])
              ltac:(unfold ADLER_FR6p; lia)
              HROMm ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 P2 H10 H11 H12)
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  split.
  { apply (RI_below m m' s HRI HK); [|exact Hgr].
    unfold ADLER_FR6p in Hag. replace (sp - 112 - 32) with (sp - 144) in Hag by lia. exact Hag. }
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  split.
  { change (reg_get R 10 = zw (adler32_upd adler (bZ d))). rewrite A10. unfold adler32_upd.
    rewrite (adler32_z_spec_canon adler P d Hcan) by lia. reflexivity. }
  exact Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_st : forall regs m s A len,
  RI m s -> CSTL s -> LREGS regs ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 -> 0 <= ds_lookahead s < 2 ^ 31 ->
  getr regs 27 = zw strm -> getr regs 10 = zw A -> getr regs 18 = zw len -> 0 <= A < 2 ^ 64 -> 0 <= len <= 65536 ->
  let st1 := cset_adler (ds_strm s) A in
  let st2 := cset_next_in st1 (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x1e4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x218)) : word) m' s6p_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s A len HRI HK HL Hni Hnl Hti Hlook H27 H10 H18 HA Hlen st1 st2 st3. open_fw. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & _ & _ & _ & MZ & _).
  cellS Hz dsl_lookahead C180. cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  assert (HRI1 : RI (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm s st1)).
  { eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_adler; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK1 : CSTL (set_strm s st1)) by (unfold FillWin6Ap.CSTL in *; dsred; exact HK).
  assert (HRI2 : RI (wbytes (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (zw strm)
                    (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    change (set_strm s st2) with (set_strm (set_strm s st1) st2).
    eapply RI_updZ; [exact HRI1 | exact HK1 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6Ap.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat.
  run 15%nat NoDirs [RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43); RVal (EVar 44)]
      [(27, EVar 37); (10, EVar 45); (18, EVar 41)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 31); (45%nat, 2 ^ 64)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); ds_lookahead s; A]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6Ap.CSTL in *; dsred; exact HK|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as B10. split; [exact B10|]. fr_weak Hfr.
Qed.

(* E16: the raw path after the copy.        : the state pointer and wrap = 0, so neither checksum call (`beq wrap, 2`
   not taken, `bne wrap, 1` taken) and on to        : next_in += len, total_in += len, a0 := lookahead, to        .
   strm->adler is not written. *)
Lemma rb_tail0 : forall regs m s len,
  ds_wrap ds = 0 ->
  RI m s -> CSTL s -> LREGS regs ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 -> 0 <= ds_lookahead s < 2 ^ 31 ->
  getr regs 27 = zw strm -> getr regs 18 = zw len -> 0 <= len <= 65536 ->
  let st2 := cset_next_in (ds_strm s) (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x1c4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x218)) : word) m' s6p_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s len Hw0 HRI HK HL Hni Hnl Hti Hlook H27 H18 Hlen st2 st3. open_fw. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & _ & _ & _ & MZ & _).
  cellS Hz dsl_wrap C48. rewrite Kwr, Hw0 in C48. cellZ HRI zsl_state Z56.
  cellS Hz dsl_lookahead C180. cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  assert (HRI2 : RI (wbytes m (zw strm) (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6Ap.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat.
  run 15%nat [false; true]
      [RVal (EVar 32); RVal (ELit 0); RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43); RVal (EVar 44)]
      [(27, EVar 37); (18, EVar 41)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 31)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); ds_lookahead s]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6Ap.CSTL in *; dsred; exact HK|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as B10. split; [exact B10|]. fr_weak Hfr.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* E14:         with wrap 2: `beq wrap, 2` taken,        : a0 := strm->adler, a1 := buf, a2 := len, jal crc32
   (ra :=        ) *)
Lemma rb_ck2 : forall regs m s len dst, ds_wrap ds = 2 ->
  RI m s -> CSTL s -> LREGS regs ->
  0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  getr regs 27 = zw strm -> getr regs 9 = zw len -> getr regs 19 = zw dst ->
  0 <= len <= 65536 -> 0 <= dst < 2 ^ 63 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x1c4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_crc32) : word) m s6p_rom)
    /\ LREGS R /\ getr R 27 = zw strm /\ getr R 9 = zw len /\ getr R 19 = zw dst
    /\ getr R 1 = zw (addr! (AddrP.f_fill_window + 0x1f8)) /\ getr R 10 = zw (cs_adler (ds_strm s)) /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s len dst Hwrap2 HRI HK HL Had H27 H9 H19 Hlen Hdst. open_fw. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _). cellS Hz dsl_wrap C48. cellZ HRI zsl_state Z56. cellZ HRI zsl_adler Z96.
  rewrite Kwr, Hwrap2 in C48. trim.
  run 15%nat [true] [RVal (EVar 32); RVal (ELit 2); RVal (EVar 44)]
      [(27, EVar 37); (9, EVar 42); (19, EVar 43)]
      [(42%nat, 65537); (43%nat, 2 ^ 63); (44%nat, 2 ^ 64)]
      [0; len; dst; cs_adler (ds_strm s)] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|]. split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (27%bv : reg) as A27. symex_reg HR (9%bv : reg) as A9. symex_reg HR (19%bv : reg) as A19.
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12.
  split; [exact A27|]. split; [exact A9|]. split; [exact A19|]. split; [exact A1|]. split; [exact A10|].
  split; [exact A11|]. split; [exact A12|]. fr_weak Hfr.
Qed.

(* E14: crc32_z's 80-byte frame lies below fill_window's 112, inside its 192 (FillWin6Ap.FR) *)
Lemma RI_below2 : forall m m' s,
  RI m s -> CSTL s -> agree_out [(sp - 192, 80)] m m' -> (forall x, m x <> None -> m' x <> None) -> RI m' s.
Proof.
  intros m m' s HRI HK Hag Hgr. open_fw.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  pose proof HK as (_ & _ & _ & Kin & _). pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  eapply (RI_transport m m' s s [(sp - 192, 80)] HRI HK Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6Ap.LF. cbn [in_franges]. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* E14: the crc32 call (Crc6p.crc32_run6p from rom_local6p's crc-window conjunct,          ) *)
Lemma rb_crc : forall regs m s P (d : list byte) crc,
  RI m s -> CSTL s -> LREGS regs ->
  rdn DPImg.psegs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) <= 65536 -> 0 <= crc < 2 ^ 64 ->
  getr regs 1 = zw (addr! (AddrP.f_fill_window + 0x1f8)) -> getr regs 10 = zw crc -> getr regs 11 = zw P ->
  getr regs 12 = zw (Z.of_nat (length d)) ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_crc32) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x1f8)) : word) m' s6p_rom)
    /\ RI m' s /\ LREGS R /\ getr R 10 = zw (crc32_upd crc (bZ d))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s P d crc HRI HK HL Hrd HP HPl Hdl Hc H1 H10 H11 H12. open_fw. open_lregs HL.
  pose proof HRI as (_ & _ & MF & _ & _ & _ & _ & _ & _ & _ & HROMm).
  apart 0%nat 2%nat.
  destruct (Crc6p.crc32_run6p_rl ROM ROM_local m regs crc P d (sp - 112) (zw (addr! (AddrP.f_fill_window + 0x1f8))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold Crc6p.CRC_FR6P; lia) ltac:(lia)
              ltac:(unfold Crc6p.CRC_FR6P; eapply mapped_sub; [exact MF | lia | lia])
              ltac:(unfold Crc6p.CRC_FR6P; lia)
              HROMm ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 P2 H10 H11 H12)
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  split.
  { apply (RI_below2 m m' s HRI HK); [|exact Hgr].
    unfold Crc6p.CRC_FR6P in Hag. replace (sp - 112 - 80) with (sp - 192) in Hag by lia. exact Hag. }
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  split.
  { change (reg_get R 10 = zw (crc32_upd crc (bZ d))). rewrite A10. reflexivity. }
  exact Hfr.
Qed.

(* E14: rb_st from the crc32 call's return (       : sd a0 -> strm->adler, then next_in / total_in, to        ) *)
Lemma rb_st2 : forall regs m s A len,
  RI m s -> CSTL s -> LREGS regs ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 -> 0 <= ds_lookahead s < 2 ^ 31 ->
  getr regs 27 = zw strm -> getr regs 10 = zw A -> getr regs 18 = zw len -> 0 <= A < 2 ^ 64 -> 0 <= len <= 65536 ->
  let st1 := cset_adler (ds_strm s) A in
  let st2 := cset_next_in st1 (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x1f8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x218)) : word) m' s6p_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s A len HRI HK HL Hni Hnl Hti Hlook H27 H10 H18 HA Hlen st1 st2 st3. open_fw. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & _ & _ & _ & MZ & _).
  cellS Hz dsl_lookahead C180. cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  assert (HRI1 : RI (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm s st1)).
  { eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_adler; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK1 : CSTL (set_strm s st1)) by (unfold FillWin6Ap.CSTL in *; dsred; exact HK).
  assert (HRI2 : RI (wbytes (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (zw strm)
                    (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    change (set_strm s st2) with (set_strm (set_strm s st1) st2).
    eapply RI_updZ; [exact HRI1 | exact HK1 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6Ap.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat.
  run 15%nat NoDirs [RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43); RVal (EVar 44)]
      [(27, EVar 37); (10, EVar 45); (18, EVar 41)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 31); (45%nat, 2 ^ 64)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); ds_lookahead s; A]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6Ap.CSTL in *; dsred; exact HK|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as B10. split; [exact B10|]. fr_weak Hfr.
Qed.

Definition rb_clob : list reg := [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

Lemma rb_run : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 12 = zw (szwrap 32 (cs_avail_in (ds_strm s))) -> getr regs 18 = zw more ->
  getr regs 27 = zw strm -> getr regs 11 = zw (ds_strstart s) ->
  0 <= more <= 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x17c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x218)) : word) m' s6p_rom)
    /\ RI m' (fst r) /\ CSTL (fst r) /\ LREGS R
    /\ getr R 9 = zw (snd r) /\ getr R 10 = zw (ds_lookahead s) /\ getr R 27 = zw strm
    /\ (forall x : reg, reg_in x rb_clob = false -> getr R x = getr regs x).
Proof.
  intros regs m s more HRI HW HK HL H12 H18 H27 H11 Hmore Hai r. open_fw. open_wf HW. open_cstl HK.
  destruct (rb1 regs m s more HRI HW HK HL H12 H18 H27 H11 ltac:(lia) Hai) as (R1 & Hrb1).
  subst r. unfold read_buf. cbv beta iota zeta.
  set (ai := cs_avail_in (ds_strm s)) in *. set (len := if more <? ai then more else ai) in *.
  assert (Hlen : 0 <= len <= ai /\ len <= more) by (subst len; destruct (Z.ltb_spec more ai); lia).
  assert (Elen : len = (if more <? ai then more else ai)) by reflexivity.
  assert (Eai : ai = cs_avail_in (ds_strm s)) by reflexivity.
  clearbody len ai.
  destruct Hrb1 as [(L0 & Hms1 & HL1 & A9 & A10 & A27 & Hfr1) | (Lp & Hms1 & HL1 & A1 & A10 & A11 & A12 & A9 & A18 & A19 & A27 & Hfr1)].
  - (* [comment removed for export] *)
    rewrite L0. cbn [Z.eqb fst snd].
    exists R1, m. split; [exact Hms1|]. split; [exact HRI|]. split; [exact HK|]. split; [exact HL1|].
    split; [exact A9|]. split; [exact A10|]. split; [exact A27|]. fr_weak Hfr1.
  - replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    (* [comment removed for export] *)
    set (m1 := wbytes m (zw (strm + 8)) (Z_to_le_bytes 4 (ai - len))) in *.
    assert (HRIa : RI m1 (set_strm s (cset_avail_in (ds_strm s) (ai - len)))).
    { subst m1. eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
      apply zsl_upd_avail_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI)))))) | lia | unfold zsl_SIZE; lia]. }
    assert (HKa : CSTL (set_strm s (cset_avail_in (ds_strm s) (ai - len)))) by (unfold FillWin6Ap.CSTL in *; dsred; exact HK).
    assert (HWa : fw_wf ws hs (set_strm s (cset_avail_in (ds_strm s) (ai - len)))).
    { destruct HW; constructor; dsred; try assumption; subst ai; lia. }
    (* [comment removed for export] *)
    destruct (rb_copy R1 m1 (set_strm s (cset_avail_in (ds_strm s) (ai - len))) len HRIa HWa HKa HL1 A1
                ltac:(dsred; exact A10) ltac:(dsred; exact A11) A12 ltac:(lia)
                ltac:(subst ai; dsred; lia) ltac:(subst ai; dsred; lia))
      as (R2 & Hms2 & HRI2 & HK2 & HL2 & B10 & Hfr2 & Hrd2 & HbZ & Hlen2).
    revert Hms2 HRI2 HK2 Hrd2 HbZ Hlen2. dsred. intros Hms2 HRI2 HK2 Hrd2 HbZ Hlen2.
    set (bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len)) in *.
    set (bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) in *.
    set (w' := arr_upd (ds_window s) (ds_strstart s + ds_lookahead s) bytes) in *.
    set (m2 := wbytes m1 (zw (W + (ds_strstart s + ds_lookahead s))) bs) in *.
    set (s2 := set_window (set_strm s (cset_avail_in (ds_strm s) (ai - len))) w') in *.
    (* [comment removed for export] *)
    destruct (rb_wrap_cases _ Hwrap) as [W0|[W1|W2]].
    { (* E16: a raw stream, no checksum *)
      destruct (rb_tail0 R2 m2 s2 len W0 HRI2 HK2 HL2
                  ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia)
                  ltac:(rewrite (Hfr2 27%bv eq_refl); exact A27)
                  ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) ltac:(lia))
        as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & Hfr5).
      exists R5, m5.
      split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms5]. }
      cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W0. cbn [Z.eqb Pos.eqb].
      dsred. intros HRI5 HK5.
      split; [exact HRI5|]. split; [exact HK5|].
      split; [exact HL5|].
      split; [rewrite (Hfr5 9%bv eq_refl), (Hfr2 9%bv eq_refl); exact A9|].
      split; [rewrite E10; dsred; reflexivity|].
      split; [rewrite (Hfr5 27%bv eq_refl), (Hfr2 27%bv eq_refl); exact A27|].
      intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity. }
    2: { (* E14: gzip, strm->adler := crc32(adler, buf, len) *)
      pose proof (wf_ad2 _ _ _ HW ltac:(lia)) as Hc2.
      destruct (rb_ck2 R2 m2 s2 len (W + (ds_strstart s + ds_lookahead s)) W2 HRI2 HK2 HL2
                  ltac:(subst s2; dsred; lia)
                  ltac:(rewrite (Hfr2 27%bv eq_refl); exact A27) ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9)
                  ltac:(rewrite (Hfr2 19%bv eq_refl); exact A19) ltac:(lia) ltac:(lia))
        as (R3 & Hms3 & HL3 & C27 & C9 & C19 & C1 & C10 & C11 & C12 & Hfr3).
      replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
      destruct (rb_crc R3 m2 s2 (W + (ds_strstart s + ds_lookahead s)) bs (cs_adler (ds_strm s)) HRI2 HK2 HL3
                  ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                  Hc2 C1 C10 C11 ltac:(rewrite Hlen2, Z2Nat.id by lia; exact C12))
        as (R4 & m4 & Hms4 & HRI4 & HL4 & D10 & Hfr4).
      rewrite HbZ in D10.
      assert (Hcr : 0 <= crc32_upd (cs_adler (ds_strm s)) bytes < 2 ^ 32).
      { apply crc32_upd_range. intros b Hb. rewrite <- HbZ in Hb. try unfold bZ in Hb.
        apply in_map_iff in Hb as (x & <- & _). pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx.
        cbn in Rx. lia. }
      destruct (rb_st2 R4 m4 s2 (crc32_upd (cs_adler (ds_strm s)) bytes) len HRI4 HK2 HL4
                  ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia)
                  ltac:(subst s2; dsred; lia)
                  ltac:(rewrite (Hfr4 27%bv eq_refl); exact C27) D10
                  ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
                  ltac:(lia) ltac:(lia))
        as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & Hfr5).
      exists R5, m5.
      split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
        eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
      cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W2. cbn [Z.eqb Pos.eqb].
      dsred. intros HRI5 HK5.
      split; [exact HRI5|]. split; [exact HK5|].
      split; [exact HL5|].
      split; [rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact C9|].
      split; [rewrite E10; dsred; reflexivity|].
      split; [rewrite (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); exact C27|].
      intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr4 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity. }
    pose proof (wf_ad1 _ _ _ HW ltac:(lia)) as Hcan. pose proof Hcan as ((Hc0 & Hc1) & _ & _).
    destruct (rb_ck R2 m2 s2 len (W + (ds_strstart s + ds_lookahead s)) W1 HRI2 HK2 HL2
                ltac:(subst s2; dsred; lia)
                ltac:(rewrite (Hfr2 27%bv eq_refl); exact A27) ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9)
                ltac:(rewrite (Hfr2 19%bv eq_refl); exact A19) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HL3 & C27 & C9 & C19 & C1 & C10 & C11 & C12 & Hfr3).
    replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
    destruct (rb_adler R3 m2 s2 (W + (ds_strstart s + ds_lookahead s)) bs (cs_adler (ds_strm s)) HRI2 HK2 HL3
                ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                Hcan C1 C10 C11 ltac:(rewrite Hlen2, Z2Nat.id by lia; exact C12))
      as (R4 & m4 & Hms4 & HRI4 & HL4 & D10 & Hfr4).
    rewrite HbZ in D10.
    pose proof (adler32_model_canon (cs_adler (ds_strm s)) bytes) as ((Hn0 & Hn1) & _ & _).
    (* [comment removed for export] *)
    destruct (rb_st R4 m4 s2 (adler32_upd (cs_adler (ds_strm s)) bytes) len HRI4 HK2 HL4
                ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia)
                ltac:(rewrite (Hfr4 27%bv eq_refl); exact C27) D10
                ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
                ltac:(unfold adler32_upd; lia) ltac:(lia))
      as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & Hfr5).
    exists R5, m5.
    split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
      eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
    cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W1. cbn [Z.eqb Pos.eqb].
    dsred. intros HRI5 HK5.
    split; [exact HRI5|]. split; [exact HK5|].
    split; [exact HL5|].
    split; [rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact C9|].
    split; [rewrite E10; dsred; reflexivity|].
    split; [rewrite (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); exact C27|].
    intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr4 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

End Walk.
End FXG.
