(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Crc6p.
(*         (E16 raw deflate,           ;             's               (a)): the inlined read_buf at wrap 0 too. The
   section takes [rb_wrap (ds_wrap ds)] in place of wrap 1: [rb_ck] (the adler32 path) asks wrap 1 itself, [rb_tail0] is
   the raw path (       : wrap neither 2 nor 1 ->        , no checksum store, next_in / total_in, to        ), and
   [rb_run] splits on the wrap.
   E14 (gzip,             's               (a')): wrap 2 too. [rb_ck2] takes `beq wrap, 2` to the crc32 call, [rb_crc]
   is the call (Crc6p.crc32_run6p_rl, from rom_local6p's crc-window conjunct), [rb_st2] the store from its return. *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6Bp () := KReplay.lz_vm "#%$qC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V4D17b3D6P:FillWin6Ap2RI!tzh!sx&Model5fw_wf!trY!u{@9ds_w_size!t%t<ds_hash!t+\!v{74CSTL!ssk5LREGSC9!stU2E1!sn'Mem5fp_sp!td\2DP5DPImg5psegs!}q>Z02!|725Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!uxe4fp_S!u/@1!tP=add!tPZ8DSLayout8dsl_SIZE!uAiW!vi>t!tzdp_window!v0=mul!zTiPV!t|c6p_prev!t]iHD!t]fhead!t]e7fp_strm!t_f!sm_Z!y''z!{#l5fp_IN!t_c5zp_in!#8cf6ZIface7arr_lenI!#3+>!#;#t8cs_input!t$t7ds!xi%!#>'r6wf_wsr!xxiwf!tnxhsr!s~t5wf_ni!wnt:cs_next!{5j!u%4a!u%u;cs_avail!u&w8wf_inle!v+yws!#@072eq!~;j!t?4l!wEt9ds!#=9&!~:yz!u%t>!u%+!#ICl!w03pl!#6Bwprev!{Kxwmask!y3y_!t%$!#CF;sub!wHxhs!s}y!xGyhead!xGxh!xGx!#Qf'!t+l!u-/9!x,$hif!#?ot=!#So'!t,l!#4a2ins!|Wxinser!v0u;!#By$star!v-u7wf_loo!z?ylooka!|Gx5wf_sl!s}xm!y3u>ds_match_!x3y5wf_ih!u,t8!{:%_h!#7Nxw!#3Bxigh_wate!#IIxt!#GFxtota!#GFw7wf_wrap!u+t7ds!t#%8!t#VPropExec4getrK!#joC!#l+,!#HT,4True01!#PhZSymEx2Expr2zw!#`|?3!#I{9x00I!utV6CatSim6msteps00!v`amks!#3WW!#gi'6Segs6p7s6p_rom!#nz;4bool!#en=3eqb!wRe6sz!yl$!soY9!so%Tac6reg_inK!uD<list!#rP-!sF81K!v+A2!#W}d3z!x-b!#lq,3FRM!t`Z6MemRel6mapped!ska9!s7$_ou!uOl2LFC!#mA7notK!#vkB2!#dDb8dsl!#^[$!tR75proj1!t2c;!t2$calars!srh!#SF$A!src9dsl_prev!spiheadA!#fLb;z!vJe!sr'9zsl!#e%%!{Z`4cell!zI<3na!#3s>!sE$1!yt86eq_ind!#6t;7add_0_r!u~c<zsl!#`4+!{N<!#5GeA!#80$32_u64_zero!uS<>pow_pos_nonnegI!#>D<!#:5<:pow!sf&K!#`Z:1!#;;;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vS$!$+R=!#9p$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#?J=!v>$!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#A8A1!sxA=!sx0C!zt<4find!#=y8iff!}/<6modul!#3G<8eqb_spec!zb<7reflec!ze$!sI'5Lists7ListDef6Forall02I!#8oY!#Ej$8sidecond00C!sobc_denot!#GJc3mkEC!#:2;ap!#HTeNoVals!#GLefam!ufeF0'K!x3j5!soZ!#LY,4e!~}%!t`j1K!$AH?5Instr;branch_!sX&!u:j;!sok<!sok!#B'88!#B'$_r!#Sy_3rdn!#K;C1!$Ev:?!s<26BvBase=bytes_le_to_Z!#Eb`<cell_read_at!#9TH!$:/<6of_nat!sF<9mod_small!#8+5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!y$9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#:Q;3na!#B48!#>M13C!|[d2ed!tz69SatDivModCZ_mod!#H,%!#H4'!sW4!#G':2!z[D5Psatz06!sOK4!v5>3Pol!#BLE!sp&2!u>N!s{7!#H]+3!sD@!#F}F9!sJF3!#@NB1!#?]`9scs!#?^i=!t`%_o!~j$!#NT73a!#:>n3!u%d7pins_ok!#LZ<prod00I!u$j0K!t7A!#L0E4!{PK5!sOK7!tCE5!#3zevv!wud8vb_goal!#wqg;Lmatch!$'7%b_range!t#s2wb!tztp!tz{p!#lWe3vf1!xVef!xV'!~?drg!sp$!#OK`6region00K!smh!#7Ya7flat_ok!#OJ<snd!t1a6sok!t0@fs!#8~d8!wb&!xTe;symex!#X#$!#q'kfwC!tgd4RVal!yKa9sym!$f<%1!{+bsentry!#:l[!t_5!#XAa3run!xje!uK$!t_%!zn<6length!$TE=N00C!$$??;bv_unsigned!sPA5bv_eq!~Bbregs_ok!}}c_reg!#6Dechang!#y6[!so-sr_pins!uMa5sr_i!#58binv!v~d4s_pc!sia9mem!#HN_!v2+_log!zWA4BvWf!#p<9x01!#68j9LREGS_via!#ZL;tra!xsc6sr_ge!#9|d:!$,$$_sub!#NME7!#t[75False!$`gyadl!$:Sh!$c&%3arr!w_87f_equal!t:n4par!#zb[!$'-/!$2\]!#~S0!#8w$!spg!w_$!#etS2".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_FillWin6Bp ()) [] "#+zsp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng005OS1Ap,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006Zg0083S1B!sQ$O1g009NS1C!s5&f1O3g00:l!s6$f2O2g00<9S1D!t;-2dsf5O4g00=Gg00>OS1Eg00?WS1F!uv-1!s+1!s%2!sM/!vH&GO1S1HO1S1IO1!s$,S1J!s5/!s9%KQ!t:6!s/%JO1S1L!sW3MQ!tk9!sO4N!sO1!tY+S1O!w=B3HFWO<g00@5S1Pg00@PS1QQ1O!sT$O2S1RQ1Q!s3$g00@lS1S!t:'!ux&T!s6$!vH2!sB&UO1S1V!s2%WO1S1XO2S1YO2S1Z!wm$AIQ1EQ1KQ1MQ1NQ!t}JQ1PQ1Qg00BPS1[p,1SO2S1\!s:&nS1]p,1Sg00CKS1^O2Q1YO!y,%DT!t>Zg00E[S1_Q1[g00F7S1`p,1pO1O2S1aQ1QQ1]Q!s:'g00G@S1bQ1TQ!zt+O2S1c!tZ&S1d!t]$G]!uu]!tX%HeS1e!tX,f!tX'!s:&Q!tA+!t>$Il!t>cK4S1g!t>,h!t>'!s:&Q!uk&C!uk-i!tP/L;!tPcMES1j!tP,k!tP'j!wB+NLS1l!tC/OU!tCcP]S1m!sI$!tD%nQ1_!tD$!s;'g00QcS1og00S6S1pg00STS1qg00TnS1r!v-'!sd$s!xu+t!tn$VG!y=,!vZ,!s,$g00W_!u4WS1uO4!u9'!~{/:!}E%vO1S1wO1S1x!zb1y!sX$!t],!sb/!s%+w!#4+-zO1S1{O1S1|O2S1}!uJ$Xg!uJ<Q!ti23!sH/O2S1~!s@$C!tQ2{O1S20O1S21O2S2!xI%Z?S23!t8C!x3&[VS24Q!wR-S25!sk$]2S26!t}I[g00^IS27!sn18O2Q1_Q28Q1SQ!#5i%9O1S29O2S2:O2S2;!t9$_fS2<!t~F]Q25Q!s}%s!s_$a@!s\7f@f>O4g00bWS2=Q1pQ1Bf@O1!xA-3g00c1!sc8Af?O4Q!s^&oQ!zt$dHS2>fAO1O2Q1c!sd$ec!sd8Bf@!sd'g00g;fB!#3v$3g00h[!sY8CfA!t?4j2S2?fC!t?%!u+0kK!sk8DfB!tF-lefD!}5$n@S2@!zw23O1O2!sr$n]!sr8EfC!t_,CfE!zH03g0104!s^8FfD!u?311KS2AfF!u?%!sk02d!sk8GfE!u?,14>fGO1Q2@!{`2!u:+15\!sm8HfF!z^0177S2BfH!tW%_Q!s2%Q29!#5d$18V!sm8IfG!sm19nS2CfI!sm%QQ!s2%g01;IS2D!s>%!sv$<f!sv8JfH!}2,1>?S2EfJO1!sY$?!wT9KfI!{e,DfKO1Q2EfK!zJ'2g01A!wV9LfJ!u31BKS2FfL!uz+!s2$Q2:!u&&Ck!sm8MfK!sm1EBS2GfM!sm+!s2$!sm,F!wX9NfL!sm1H3S2HfN!sm+!s2$!#31,:O1S2IO2S2JO2O2Q!#5%8fOfM!vq'Q24Q1rfO!#9I$Q!#4m8fPfN!tW-Q27Q1rfP!#4a$K!tZ&K!uE&Q!#4F8fQfO!w[,!tC$QO1O1!ss&Q!tO&!{k$Q1q!s:-!v@$IR!s{8RfP!v@1JiQ1rfR!ti%L!ti&LQ!v-%g01LF!sn8SfQ!sn1M_S2MfS!zs+!s2$Q1TO2O2fPQ!#J23V!se%2!#L@$1O8S2NfWg01P:S2OQ15!wf$8O1S2Pg01P]S2QO3S2R!td$Q9S2Sp,1SO1O3!sn+Q2NfWQ!sd&TQ!sW%TO2Q2SQ2@!tK$!#<E3UO1S2U!#<B'2VO2S2WO1S2X!t$;!sh+4O1S2Y!s^%Z!t=&[!t=%!#G0$!sR-1!#Je,!s8/!sj$\O1S2]O1S2^O!#K$/O1S2_O2O1S2`!t]>1Q!tU'a!tU&b!tU&!x%'O1S2c!uG@2\!sL%d!sh&e!sh&F!#Jv,2fO1S2g!sn=!u;%h!si&i!si&TO1S2j!tL>IO1S2k!s\&l!tG0!vG%9O1S2m!v0'nO1S2o!v-@1H!sQ%p!s{&q!w]'!v1,g01R>S2r!t2&!t,,s!w7%tO3!xk<1Q1GO1S2u!sX%v!t4&w!u1,!vO&xO3O2!s$/g01R\S2yQ1=!s%$Pg01S6S2zQ1Eg01T:S2{p,2fxfY!tA$;!yZC!#S7,!{-'S2|O!yW-}O!yf0~!t{%30fXg01U<S31O5Q!tD'0g01VHS32!}N%VhS33!#3y%W!sf$34Q1!{K$!tk2!tq81Q!tY/!tV035!tV&6!sq7!uF%!u0137!sX&8n010!s#$20000fXQ31O5!x~%!#3o30O4S39!yA00!|I1!x3%3:!t+&;!x3&!#LZ&1S3<O3S3=!sj<HO1S3>!se&?O2S3@Q2Sg01WES3AQ29Q34O2!#4Y$6Q15O1S3BQ2=Q32g01XNS3C!w>$YVS3DQ3BQ3?Q!s/&;g01Z6S3EQ3BO1S3FO3O3S3G!y_$ZVS3HO3S3I!tf,2f1O2S3JQ2Nf[f1O2O3!#[Z$i201rpB1120!zJ'i211RpB0121O2f0!sk,YQ2R!u|$!#6a7ZQ!#6S$X!s>5!y/$`!s>5bO2Q!#4-3ZQ!#3k$g!s>5iO2Q!#383ZQ!~z%o!s>5!~=$!}g0ZQ!}D%!}74!sa0[!uA:[!uA:[!uA:[!uA:[!uA:[!uA:[!uA7[!uA9Q!#3K,Q2zQ1E!}{+]Q30f\Q!~71Q!~2$Q!~,+[!{B%K!~,%36Q!|f4\!|f-!|Q%!{k/!{K$Q!{F&K!{F&3BQ!zL+!zC%_!zC/!z>1!z97]!wX:^!wX:^!wX:^!wX:^!wX:^!wX:^!wX7^!wX:!s_/_!u#:_!u#:_!u#:_!u#:_!u#:_!u#7_!u#7!yW>aQ30f`!yWB_!yW%L!yW=`!yWML!yW<c!yWQa!w>:b!w>:b!w>:b!w>:b!w>:b!w>7b!w>8!s]/c!te:c!te:c!te:c!te:c!te7c!te5!x{>eQ30fd!x{Bc!x{%M!x{=d!x{MM!x{<g!x{Qe!v|:f!v|:f!v|:f!v|:f!v|7f!v|6!s[/g!tK:g!tK:g!tK:g!tK7g!tK3!xG>iQ30fh!xGBg!xG%N!xG=h!xGMN!xG<k!xGQi!vb:j!vb:j!vb:j!vb7j!vb4!sY/k!t1:k!t1:k!t17k!t11!wk>mQ30fl!wkBk!wk%O!wk=l!wkMO!wk<o!wkQm!vH:n!vH:n!vH7n!vH2!sW/o!so:o!so7o!so/!w7>qQ30fp!w7Bo!w7%P!w7=p!w7MP!w7<s!w7Qq!v-:r!v-7r!v-0!sU/s!sU7s!sU,!v[>uQ30ft!v[B!#W6$3Q!v[=t!v[MQ!v[<w!v[Qu!ul7v!ul,ftQ!$&'UvfuO;!#U=$[6S3R!#sY-fw!so%!sj&fvO9!sP%\<S3!#Qz'!sy,fwO4!sG%]HS3Tfw!#]l+OO2S3UQ1O!vR&T!t&%Q1^!s7,!#{m'Q1c!s</e!s<8!#yO'i!s</!#Rs%Q1l!s<$g01^MS3Vg01_U!v43dsO4S3W!vQ%fw!sm%1<g01``S3X!w'$@!sD&0O1g01a9S3YQ1?O1S3ZO3O1S3[Q!sP'fyf1O1Q!s?%!#R2&21x!xH$2!w5&w!#d/$!s$1!zn>zQ30fy!znBx!zn%\!zn=y!znM\!zn<|!znH!yY2y!yY1x!yY$Q!yT8z!#eI$3TfzQ!yB1z!yB3z!yB8z!yB8z!yB8z!yB4Q3VQ!x|+z!x|'Q!xP/|!xP4!xK0z!xK7g01a[!v10{!v1'fzg01bdS3]g01c?S3^!sN;O8!{3%dKS3_Q1E!sB$p!vP&g01eWS3`!s>6faS3a!s>6gkS3b!s>$!u}+!#3,%1SQ1r!u@$6g01i7S3c!sf&2zp!sA'4!uS'f1O3O9g01jAS3d!sw&!#h%%[O2S3eg01kDS3fQ!s%7g01kcS3!#CI%hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3n!#^0+5g01lBQ1pQ3e!s+$!tH$}f0Q!sL0i231z!zX$3f0p,1Sg01l^S3o!#[|%6!s_&|!t~$!t/3m?!s{$!v>9|O1Q3]Q!vb%!sJ=O6S3pQ!v`%}!v`+|O1O4S3qg01nLS3rQ!wi%}!wi$|O4S3s!zM$pQ3qO2S3tQ3rQ!xM%!sJ-u!sJ$sQ3tO2S3v!sJ$_!sJ2w!sJ$uQ3vO2S3x!sJ$!yz1}!yz+|!yz$Q3wQ3xO2!uT$R!sQ9!~$%|!~$>}!~$+}!~$2}!~$3}!~$8}!~$8}!~$8}!~$A}!~$7p+01@!~'A}!~'7f{O3!s$-7!z9'!$3/-Q2PO2S3yQ3j!#7F%!#h1$5g01ng!s9&}!{Y%zg020;S3{Q1TQ1XO2S3|Q1_Q1[Q1TO2S3}!#wH%1X!#uQ$1[Q1YO2!t~%S3~!s/&40!sN'TO2S41g020cS42g021?S43!t,%f1O3pB0000i242Ha!|&$4S44Q41Q42!si'!t-+!v-$4S45Q!to%29O2S46Q!td+29!td+2:!td+47!s/'8!t#&!tO%29!tO,!tI'9!tI0!sk,!tI':!tI'IO2S4;!tI-I!tI,J!tI,<!s/'=!tI1I!tI5>!tI1JO2S4?!tL1@f1g021cS4Ag022=g022c!w,'O2Q3}eS4BO1S4CQ4<f4Q!s3%DQ47f7!s3&EQ3~Q1pQ3Eg023DS4FO1g0240S4GQ!s3'PS4HQ1pf1O2S4Ig024nS4JQ1p!sE$5LS4Kg0260S4L!s;'6[S4Mg027:S4NQ4Ng027ZS4Og028:S4PQ!sQ&Q4MQ!sG$Q!sB%^S4Q!sB:9BS4RQ1pg029mS4SQ1p!#7m$4Tg02:PS4Ug02;7S4V!sA$3O2S4WO4g02;ZS4XO7S4YQ!t,9Q!t$$Q4Wg02<:S4Zg02<aS4[!s<$!t9%!zz$\Q10Q19O1O3O4Q!s{%]O7S4^Q3YQ4NO1Q4^O8g02=D!t7,OO2S4_g02=ff0f2Q4AQ32g02>XS4`O2S4aQ!#o6%2?8f0f2O2Q4`O3dg02?d!u_%f!tA$S4bi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!yo$8S4c!su$!$#a%f0O2S4dQ1_f0!{F$S4e!#L=$!sE%!x`$fQ1_f!$+m&!zA-8S4gf0!#39$p+0!#y'%4hffO2i297__arith!tU$9i2:7__sat32!s7$:i2;!s7&0!s7$;i2<!s7%28!s7$<i2=!s7&7!s7$=!s='>!s=&9!s7$>!se'?!sv&1!s7$?!t5%O2g02@CS4iQ2!$3y$2@\S4j!#E#&zO2!|l$Q1[!#L$%pQ3z!s4$!sa$A<!#5j%~!uT%k!z2$g02A^S4l!sW&!s<%3Q33!s1&!}5$3!v9,@O1O1!#G#%2Q!s^+!sF+A!sF'!#P+=p+01FQ30p+01EQ31O5S4m!#HE2f!#H07!sY,!#H3F!td+D!ui%n!#HB:!xc$!#HE:S4o!#HH,1!uh3B!uh+S4pg02BAS4qg02BbS4rg02CkS4sQ1E!tV$g02E2S4t!u>$g02F7S4u!wp$DQ1!#@a$!s0$Q2W!s/&!#=M'!s5&e!s51g!s51j!s51!$F\&!s6'!$18'!s6&C!s61!uJ+C!vN%vQ3E!~W$!#<|/!s$&g02FTS4w!s0$G\S4xQ2>!sc&Q2A!s0+?!s0'1q!t+/O4g02HbS4yO4S4zO3S4{g02IgS4|g02K0S4}Q!#FN9!s%UnO1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GQ1[Q3nQ!uG5!sF%HO1S5IO1S5JO1S5KO1S5LO1S5MO4S5NQ3DQ4rQ4|Q5MQ2PQ3j!sp3!sT%OO1S5PO1S5QO1S5RO1S5SO4S5T!sh%g02L9S5UQ4`g02MBS5Vg02N4Q2Ig02O=Q29Q5SO2S5WO2S5Xg02PFS5YQ1[O1O4S5ZQ3EQ4rO1O3S5[O3S5\g02QOS5]!z{'1pQ2yQ4G!#Tk$5^Q5^!}Q'>Q5^O1S5_g02QmS5`!{z&FQ2S!#DQ$n!y&$RnQ5^f0O2S5a!#4w&g02SPS5bf0O1!#J]+3O2i2@2bs!}S$@!}[&3g02TMS5c!}&'!#K=2!s/+f6Q!u0$!s@-p!~<&!sI+0O3!s|%Q3|Q40Q44Q45Q46Q48Q49Q4:Q4;Q4=Q4>Q4@Q4CQ4<Q4DQ47Q!#?x,Q4FO1Q!#?n%Q4IQ!#?Z%!#=ZEUXS5dQ4W!#=:%Q4_Q4b!#;w$!#;k$!#;b$!#;Z%5e!u9+f0!u2%1!s>$ff0!vV,!#9M$!#9j$:!#9j$!#:/$!#:;-!#:0-!#9}-Q4j!vN-!$A8$bQ2Pg02V?S5g!|z%5hO2S5iO2S5jO2g02V_S5k!s_,5jg02WBS5lQ1PQ1kQ1_!sC/O2S5m!#=U%!sB1!t@-!#Iw$5nO2S5oO2S5p!t8$WmS5qQ1kQ5m!s+$pg02XVS5r!sq$kQ4Ap-0Q1k!$Hc$2Y<S5s!xa$p!t7$pf!#F8$!#Ft$p!z;%YaQ1_f1f0O2O1i2A1y!sJ$A!sP%S5t!ys5Q4A!y_/O2Q5jQ5og02Z?S5u!t@'!s%/S!tL0!s19!#CH$p!t+%g02ZeS5v!tv+[HS5wQ1S!ty&4O2i2B1m!sc$Bi2C1n!s1$CS5x!ve$T!tt'TO2S5yQ5iQ5nQ!tl9b!tlFb!tl/Q!tg'Q5wQ1b!tb,!t]%!tX'z!x9%!sZ&!xB%{Q5h!yj%[lS5|g02\QS5}!t\,5gQ5g!tT:5}!tN'gf0O1!t>&2S5~Q3nQ2PQ5{O<OBOBO<O6!~5H!#M2$5nO2!#M/+!s4$!#M/$5o!#M/'60!s/%!#M+/5n!#M+2!#M%/!se,!#L~$Q4CQ60Q4DQ4<Q4EQ47f:!#LS$61!#3YEK!#3Y8!#Ko7Q!#JfAg02]0S62!xB$W!#J^%2VO2S63O3Q4UQ!#Jw%!#Jl$WO1O3S64!#Jo&65O7!#Jl+!tPX!tE$Z!t5-;O3S66!t0&O7O8!#5i@!yF$PQ4d!$Lp$f0!u5$!$`L$67!#3i$!#J6'J!#J62!#64,p+01FO!#Ii$9i2D!#Hq%4!s7$D!#6JXi2E!sm&3!s7$E!ss%O4O3O6O8Q3eQ!#_+,2yQ!#<?-5_Q!#<2'E!$Ek$g02]SS68Q!#E7$FQ!#E2~!#E2Q4n!#D{>Q4wO3Q!#Dq'D!#Dq'D!#Dq'D!#Dq-D!#Dq$Q4yO4S69Q5G!#Lg$2!#?-%Q!#>z+Q!#>u%68Q69Q5MO2S6:O3!~u&@O2eQ!#Hn+Q4zQ5NO4eS6;Q4qQ4rQ4{Q5TQ5[Q!#?8+Q!#\d$4vQ4vf5!#?'%4vQ!#>}'4n!#>wc5eQ5f!#QK-MO1O1S6<!#=Ud4v!#<5/5gQ3jO1S6=O2S6>O2S6?O2Q5kQ4vQ6?Q!#=:%QQ1[Q4vO2S6@Q1_!sC%O2S6A!|T%!s<+!t&/1FQ17O1S6BO2S6CO2S6DO2S6EO2Q5qQ6@Q6A!s+$EQ5r!s/$@!#=7%6@O2O3Q!#=2<5t!wG%!#8;%4vO2Q6?Q6DQ!#<L^!#;_'5yQ6>Q6C!#;T_!#:{'5{Q6=Q6BQ5|Q!#:fK~Q3jQ6B!uW&6BO2!#:VE!#:J$6C!#:J-!s4$!#:J$6D!#:J+F!#:J56C!#:J?!se,!#:J&!{'76F!#:V$Q!#:O$4cQ!#YV0!$]X$6Gfn!#6O&!#5O$!{9Y!s+$!#692!#6'DQ6:Q2P!#38$j!#38>SO2!#35?TO4eS6H!#35,!#M?'!wl;g02^X!#WK2G!v4%IO2S6J!#dW$6K!w>'JO2Q4?!}<'j!sb3I!sb%L!#[J%!wk-!xX$M!wn/p-0!z<&3DQ4Fg02_IS6Ng02`5S6O!#>5$`^S6P!s1%aGQ1pQ2r!$iA%S6Qg02ahS6R!sj$hO2S6SO3Q!s6&gO2S6TO3g02bQS6UO2S6V!t9%Q6V!#@I&!#8C$!#ep'c=S6W!{L$W!tC%c[S6XQ1pO1f2!s;%Q!s6=!#fS$2O2S6YO4S6ZO4O4f1!sH'O4S6[!#AWC!#?k?!#e_$2Q1V!uy%\Q5dQ4T!#@w']!#@u+K!#ft9d9!tFVW!t62^Q6]O7S6_!t>B!#BL;!t<@TQ4UQ6\!t<&g02d]S6`!sX7f4O6S6aO7S6b!tY+6^O8O8!#BpBi2F4__x!|^%Fi2G4__p!#fS$G!zY,!#Qz$!#_>%6cQ4iQ6c!s<&!#ci$O2S6d!#f_+3O2f4O2S6e!sL&3!sb&f!{q/!#Cc-!s+$F!s+$Gf0Q1_!|],K!|]%gQ2:O2Q6g!}$,6g!|q&f8f<fiO6S6h!#4q,!#4YG!#3l%68Q4zQ5XO2!s1'!#Ya%2O3S6i!#3n3ZO4eg02eA!#3m$O2S6jO6O6O6g02ebS6k!sU/!#[{$5NQ5\O3O4S6leQ6lg02fjS6m!si$!t,'EQ69O3S6n!s['Z!s/'T!sm,!#[A'O3S6oO3S6pf0O4Q!tD+EQ69Q6pO4S6qeQ6qg02h9S6r!#e>%!#e;$GQ2RO2S6s!$[[9!sJ&TO2S6tQ2XO3S6u!sG6[O2S6vQ2`O3S6w!sG6bO2S6xQ2cO3S6y!sG6eO2S6zQ2gO3S6{!sG6iO2S6|Q2jO3S6}!sG6lO2S6~Q2oO3S70!sG6qO2S71Q2tO3S72!sG6wO2S73Q2xO3S74Q42O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2f\Q6rQ6uQ7;fX!s1$wQ7:fT!s1$yQ79fP!s1${Q78fL!s1$}Q77fHQ6rQ70Q76fD!s1$2Q75f@!s1$4Q42f?Q2QO4!s$3!u-,!w|$Q!#J}'GQ!#i1~!#i1ZEO1O1!#K1ME!#K1'E!#K1'E!#K1-E!#K1-7<Q5G!$eZ&!v6+t!v6&7<Q4}Q5HO1S7=!sL4v!sL+g02hTS7>Q5GQ5YQ2_O1O2S7?!sY4x!t#1PO1S7@!sL4z!sL,5YQ2fO1S7A!sL4|!sL01TO1S7B!sL4~!sr1nO1S7C!sL371!sL,7>Q7@!sR$!%1s$7D!sT43!tH1!$o<'7E!sQ&4!$+/3O2S7FeQ7Feg02i]Q7<!z0%3Dg02jfS7G!#>e$kFS7HO2S7Ig02lOS7JQ1pQ7HQ2PQ5GO4Q3DQ7IQ!s=+1TQ7=!s=52ZQ7?!s=6aQ7@!s=6dQ7A!s=6hQ7B!s=6kQ7C!s=6pQ7D!s=6vQ7EO4Q3EQ7I!{#7S7KO3S7LeS7MQ7!~=$1PQ1\Q1_p!$xy0!s%~!s%N20O1!s$AS7N!sIC!s$AS7OO1S7PO2S7Q!#g\%!%%i'WO2S7RQ1_Q2WQ!sJ%SO2S7T!sM0!%CT,7UQ1_!#4j+!sY%VO2S7W!sY'f!sH$e!sH0XO2S7Y!sH'h!sH$g!sH0ZO2S7[!sH'!#iM0!sH%\O2S7]!sH'!%?J$!#5^'!sI%^O2S7_!u21!$}3'2S7`!s[$!%&H+!$zd$z!vE%aO2S7bO2S7c!sh1C!sh-d!sh$C!sh2{!sh%eO2S7fO2S7g!w,1!#6}&F!sN%hO2S7iQ1_Q7hQ1FQ7NO1S7jO2S7kO2S7l!#;3%mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2!{K$\Q7Q!#YBX!#E+%!#dcn!#G<93O6S7uO7S7v!#Ho+Y!#G8B!#Fz$S7w!#F}&PQ4df!wS$xQ4f!#F23GS7yf!$9@$]!~R8!${{'!%+547z!#d+&7!$F6$+01JO3!#FA,!#\AT!w[~!w[M7u!#LK@!#i;17zO2!#i8$!#h}'O7S7|!w},!#hcE!sp%!}N$}!#Na&7~!x]I!xZ+f1!#hi'!wc+O2S80!#hc$!t,$81!xs5f0Q1\!x1jO4Q6rQ7TQ7t!s/$RQ7S!|z~!|zO!wM@!#ud$OO2Q4U!#{k,7u!#n6-!#RQCg02lo!xE&63O3S82!y%'!x9Q!x7$Of0O2f!%9v%1[Q2@f1!#pB$83!#mt0!x6,Z!$Hk$+01K!}B~!}B~!}BQ4W!}/2!wsI82Q4ZQ!|y+!|vWf0!|n&Q1_Q83!|l$!wY9R!wYk!|j&WQ7s!s/$UQ7V!|j~!|jlTQ4Z!|b<Y!|$T_!$BC%!|$$!#:s6f0Q1d!#BV'p+01I!{r~!{r?!#dO1Q6NQ!#dE&m!#{\%n;!sH$TO2Q!#d&$OQ1p!#d0&fQ3gO1O2Q6TO3S84O3Q6UO2!#d%+S85!x++!#cR%Z!#c5-!#6&}xO2S86Q4U!#cZ&GO2S87!xT'6a!xT/!tLP!#AI95O6S88!#=2Hg02ndS89!s4$\Q87!#T^$!#3187~!#bJD!#bB$!zJ%i2H4__p!#bV$HS8:!xX0!#7c%xf1O2f!$r~$f!%Ld%f!%c\%f2!#3?$!#3F&f2!#3E,S8;!#b::!s+$HS8<f0Q1aQ1}!#Hn-!{U-D!{Z%6!{Z_!#3s%YQ7rQ6rQ1fQ7X!$9px!#jdV\!#==0!#3TLS8!$<D$QQ1Tf0!#3G3S8>f0!#NO'p,3PV2!#s`/!#3B~!#3B,Q8:Q!xU%f!xU2e!xU2H!xUh[Q7q!xU$hQ7Z!u%[=Q!v\%g!v\+HD!v\~!v\=!}F0!#5x4!#rL%1Q6Z!#5x~!#]5&2S8?!#5},UO2S8@!#5}e!#5bJQ!#5]+@!#5]n!#5U$!#5R6!uo%!#5W'!#5#Bf0Q1hQ2!%cr,!yZ,+01Cp+01G!{Mh]Q7p!{M$kQ7\!{MZ7wQ!#S;+!#Yn+!$7s+8A!$7Q1!#HV~!#HV~!#HV065O7S8B!yE0!#G]R67O2S8CQ!#Q<:k!vXo!xb&_Q7o!xb$nQ7^!xbct!#_,+!#l@$!#E-~!#E-F!#E46!#Dl&jO2!s71iO2S8D!s:'SQ84!#o/%!#E'0!#6-2!s+/!#6:%4!$%`%4O2O4f4!sD'Yf4!#ER+!$%o$!s]2!s6%!sc%3O2!sV1!#74E!#5GEVQ1pQ2\O2S8E!#6s&HO2S8F!$DW%!sG%!}a$G!#?$3!$%;r8F!#89'!#FU86O6!tNF!t7FE!uBa!tm:7O6!#9]JGO3Q4Z!#9R=!#9VJi2I4__x!$@E$Ii2J4__x4!s4$J!#9r<!s%%QQ1]f2!yr$1O!$k=,4O2S8Hf5O2Q8HQ1Pf8Q1_Q1]f3f4!#HZ/4!#Ty0!$'wBI!s+$J!#:n2nQ2;Q28Q25Q1s!#3;0@p+01Ap+01B!#3J$:!#3J^!#5<%cQ7n!s/$`Q7b!#Uk~!#Uki!#PH%!#UkkQQ1x!#UkC!#Go,p+01D!#^`~!#^`~!#^`T!#Eh%|O2!#^hQ!#hn/aO2!#^pa|!|t'1!st$!wm9y!wmp!|/&gQ7m!s/$dQ7f!|/~!|/l?!|/t!#He%!|4B!#HV-p+01C!|4~!|4~!|4]21!|4ae!|4c!tO$!|4'e!|4;~!wmp!|4&lQ42!s/$iQ7k!#GSb_Q6G!$@F%Gfn!y]~!y]~!y]5]!y'Xj!y'^!%+n$!x|$j!x|;!$NZ$G!w2hO4!$<m7!&/E%!&/H'2oGS8I!$<q%H!$<q~!$<qR7h!$<eMF!$<e'F!$<e'F!$<e-FO1!$<e+8JQ5FO2S8!&4c%8KQ7P!}e%!$-C,8IQ8JQ5HO2S8!&3I%8L!sO>IO2S8M!sO&M!sO>JO2S8N!sO&N!sO>KO2S8O!sO&O!sO>LO2S8P!sO&P!sO>OO2S8Q!sO&Q!sO>PO2S8R!sO&R!#>t$!sO8QO2S8S!sO&S!#67$!sO8RO2S8T!sO&T!|[%2!$=B7O2S8UeQ8Ueg030LQ8JQ3DQ7G!$^%$O2S8VQ7J!$^7%5FQ7PO4S8!zb$!s@0H!s@&X!s@4I!s@&Y!s@4J!s@&Z!s@4K!s@&[!s@4L!s@&\!s@4O!s@&]!s@4PQ7aO4S8^!s@4QQ7eO4S8_!s@4RQ7jO4S8`Q3EQ8VO1S8a!|&7S8bO2S8ceS8dQ8cQ6rQ!#>~+[!|C,H!|C+H!|C+H!|C/!%9o$8eQ3gf0O6S8f!x,&fQ1FQ1vO1S8gO!$[e$122S8h!t4$!t:O8e!#uw&!t0%i!t0&i!#</%!t$'j!t$Xh!s{%k!s{&k!s{2l!s{Xi!s{%m!s{&mQ!uz1n!$:&$8oO2S8pO2Q1pg031VS8q!t',f0!$a8%2!tN/g032oS8r!sN1S8s!t9&s!t90eQ8heQ6rQ8jQ8p!t5%4BS8t!u0,!t5<5[S8u!sN1S8v!t5&v!vE0eQ8j!t5%lQ8oQ1pQ8t!v0,!t09Q8u!sI1S8w!t'&w!t'3l!t'%nQ4!si$8qQ8e!s|;r!sB&S8x!su&x!v13ne!#;>,!xN2g036nS8y!#;5%J!$u#~!$u#S!#;5N!z]=!#;%'z!}k%3S8{!vI&{!vI0!{a38yQ8z!}B-3S8|!s_&|!wy0!s_:h!sZ%}!sZ&}!sZGi!sZ%~!sZ&~!to1!#8i+S90eQ90eg0384!x'&I!x'~!x'T6I!x'NG!x'+G!x'+G!#6u-G!#@:,Q!#8S13gQ8g!s=6!w~%Q21!sB6h!s=9i!sp%!#9:,2S91eS92Q91Q6rg039>S93!$_w%IQ8zQ7Jg03:GS94Q32g03;NS95Q!%?9$2PO3S96Q3HO4S97O4S98Q1PQ!sh3Q!sc$Q95!%?#&>O3S99!s^&:O4S9;!xk$Q!%=_/!%&U,!s9$2P!$di%S9<!#34%3Q!$IP$9<!#Lda!$FK+L!#L`~!#L`s!$EGJ!%0Q2PO2O3S9=Q4UQ!%/4+!#LRN8!#vJ%f!%^G%9>!%Z?,!#LV2\!v|jO4!%-R1!#3g'1]Q68Q8zQ5GO2S9?!%PJ&!tr$Q9?!yT,O2eg03<US9@Q8zQ96O2eQ32p-0g03=[S9A!zn'7O3g03>8S9B!{7-g03?=S9C!sL-S9DO4Q!sv&DO2!%PB,101eQ98eQ6rQ!{L$!zp$!u%$3y!tn+!#4<+>!%SL&!y^~!y^7v!#R|ITQ4UQ9=!yHW7x!uo&9>!y>:!#|r1H!}A~!}Au!#|S,!}AO3>!$PW'!}>YC!}>+!yS+!#}=FH!}@d!}26MO2S9E!#3e$!}2+E!tg,O2e!|5'9!},+Q!}$,:O3Q!|{0Q!|v,:O3S9F!|v,F!|v6;!#D:&g03?Z!sn/!#P^$!sq$O2S9GQ97Q3DQ9GQ9:Q3EQ9G!#=a$S9HO4S9IeS9JQ9Ig03@dS9Kp,2fxQ1Eg03B1S9LQ50Q3DQ32Q4`Q3EQ32O1O3S9MQ3DQ1>Q7HO1g03C=S9NQ5M!#>v%!s>%Q9NQ5SO!$m{$!s9%!tJ'OQ7KQ8bQ9Hp+01KQ!#@z~!#@zLL!#@z>S9PQ4w!#@{+I!#@{'I!#@{'I!#@{-!',3$4S9QQ4yQ2~!%_o%JQ31g03DCS9RQ5YQ35O1S9!uo$7HQ4}!#@}$!s4,!$GK%!s9'7=!sB-i!sP0j!s40k!s40l!s40m!s4+5G!s=,4~!sK/50!s40!tP,5W!s=-3!sK04!s405!s406!s407!s408!s409!uc,?!s/'@!s/'A!s/'B!s/'C!s/'D!s/'E!tx'M!s|-B!t20C!s40D!s40EO!zq$!zn$3!s$aS9TQ3Eg03EMS9UO1Q3fQ5RO1S9VQ!#F4$!#Z|'!#Zk'!#ZZ'!#ZI'!#Z8'!#Z#'!#Yn'!#Y]'!#YL'8`Q!#H$4!$d#$7OO1O1S9W!#H5<!sB8h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=84~!s=850!s=9!u\952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!#ae8!s$cS9!}J$94Q96!s/'9Q3EQ94!#:g&YQ3E!#<_%94O2O1S9Z!sH'Q3DQ7G!s%'H!#f`$9[Q5}O2S9\Q7HO2S9]Q7JQ!s4$!s/$[Q5}Q7J!sV%!#PV$O4!%Ao%S!uw%!sYBGQ1[O4!%N\%MO4!t]$]!u#'^O9S9_Q6pQ4AQ7Gg03FTS9`Q4G!%3}$2S9a!s|$!s9+Q!sU$O4S9bO2Q2=Q9ag03G^S9cQ1EQ!#>b$4`Q9MQ9Og03H`Q2~!#=v$g03ImQ1pQ9PO2Q9HO5S9dQ3!%58%8Q9bO3dQ4ag03JMS9eQ16!%hH$6f1O1Q!%%P%6f2O1f1f0!%ht+3JkS9ff3f2O2Q!s/$!%7t$9g!#DA$!sN%Q9f!&j~$!s/%0O2!sh&6f3O1!sA$!%t5%S9hQ9g!sB&4O1!t$$!sB&g03KUf2!tO%f0n20!#Bl&12!s-%0i2K2b!#TX$Ki2L2b!%<U$L!s+$CS9iQ!uR49hpB112K!s+$L!s+$CS9jf0Q1;Q30Q2SQ2~O1S9k!%`?&~!wD%!uM$!sK%!uO$Q1;Q9kO2O3dO4i2M1HpB212MS9lf4f3!u/&L!%xt-g03L9S9m!#\_%L!%3f~!%3f[JO!%3fPJ!#Bn'J!#Bn'J!#Bn-J!#v#-9ng03M?S9oQ9_O1S9p!yu$1PQ!&rH&Q!&rC$3NDS9qg03OMQ7Kg03PVO2S9rQ9pO2O2Q3HO3S9s!%19%!%{''N!zO't!#Kj,0!wB%QZS9u!#I&%KQ9nQ9_O4!%}P4L!#D_%K!%}P$9v!%}P,!%2F$!u;$R_S9w!u;&xO2O1g03SbS9yQ9n!se$g03TjS9z!sJ&{O3!%}n%!#ba$!zb$1!&HC1!y2+M!#bk~!#bkSg!x~NK!x~+K!x~+K!x~/K!x~0|Q!xq0!x@5O!x@'}!x@2Q!x;+LQ9|!x;:M!x;&L!x;&~!x;5|Q!x-%Q9yQ9|!sv&!wt9!&'y@N!t:&M!t:%:0!&'y-6!s@,!&'`O!'Ri$!&']=P!&'];:1!y|,f0!yx3O!yx~!yxU<!yxNM!yx+M!yx+M!yx/M!yx/:2!yxCQ!yx&:3!yx<NQ:2!yx:O!xd&N!xd&4!yx4:2!yx-:2!sS%!yx4!wc0P!#8i~!#8i[N!#8iQN!wo+N!wo+N!wo/N!wo05Q9pf1!wo52N!#?N$!wu&R!wu'6!wu<OQ:5!wu:P!wu&O!wu&7!wu+!%Cz&:5!wu/5!sS%!wu2!~gAR!t2&Q!t2&8!~g4Q!~gL6G!~[?T!~[=9!~[0!yp+R!~U~!~UUG!ydNP!yd+P!yd+P!yd/P!yd0:Q9pf3!yd86!yd-U!yd';!yd<R!vY&S!}K~!}K]Q!}KRQ!ve+Q!ve+Q!ve/Q!ve0<!|V:S!{J&R!{J&=!{J+4!|V'<!|V/<!sS%!|V3!wc57!wc-V!wc'>!wc<S!wc&T!wc~!wc]R!wcRR!wc+R!wc+R!wc/R!wc0?!wc:T!wc&S!wc&@!wc+5!wc'?!wc/!t6$S!wc1!#59@V!t0&U!t0&A!#593U!#@zTT!#@zBXf1O2S:B!#5H8C!#5H/!ym29!ym$:BO3S:D!yd<V!yd&W!yd~!yd]U!ydRU!yd+U!yd+U!yd/U!yd0E!yd:W!xZ&V!xZ&F!xZ+8!yd'E!yd/!vh&!yd1!w+/W!w+&X!w+~!w+]V!w+RV!w++V!w++V!w+/V!w+0G!w+:X!w+&W!w+&H!w++9!w+'G!w+/G!sS%!w+-!}hAZ!t-&Y!t-&I!}h4Y!}hUXO1O1S:J!}k?\!#@2<K!#@20!y6'Y!y6&Z!y6~!y6T:J!y&NX!y&+X!y&+X!y&/X!y&0L!y&:[!wz&Z!wz&M!wz+<!y&&!vG%[!|W~!|W]Y!|WRY!vS+Y!vS+Y!vS/Y!vS0N!{t/!z$$Z!{t1!vl3\!vl&[!vl&O!vl+=!{A$5O1S:P!sH,O3S:Q!&-+'!su%!s[3!wI+\!wI~!wI]Z!wIRZ!wI+Z!wI+Z!wI/Z!wI0RQ9S!wI+R!vX&EQ9UO1O3S:S!wQ<]!wQ&!'Lh$S:T!vt+>Q!wI%!'M&&!#3=$ef0O1Q:QQ9iQ!#f''6Q:!&G<&35!#e{26!#e{':P!#e{%!#ev$!#>Q&O!sM$5Q2Qg03UnS:U!s7%O2dO3S:VQ:PO3Q5]Q1<Q:P!sY$!u<3_!u<&^!u<&W!u<+@f!s?-O3i2N1b!y^$NS:Xf1Q36f0O6!sx5^!sx&]!sx&Y!sx+?!#7K%!s@%O3g03VQS:Z!#8@=`!ss&_!ss&[!#8@3_!#8@T^!#8@$\O2O1S:]!#8C:b!#8C<^!#8C&!%wA$!|f&!vZ-!tk&^!tk-!'\\3@O4S:_!tz,2Nf@Q3;O2Q3<!%qR-!s>%?O2!uA6]!uA%`!#:[52NfB!#KN,a!uD9S:aO2S:bf0Q6rQ:_Q:ag03Vk!tz1!w/$f@Q3Gp+01Yf8Q4aO9g03X=S:c!ts+!']}$3:Q2QQ:U!s2%!zJ&dQ3BeS:eO2S:f!#3|/_!#;h~!#;hS`!#3pM]!#3p']!#3p']!#3p-]!#3p,g03X[S:gQ9TQ:e!y_$1Q3<f<Q:eO!&VH$<Q3<O2O6!x/&:f!xw%!w#+A!w#'>!w#->!w#&h!w#%iO2S:j!w#0`!w#~!w#U\!w#N^!w#+^!w#+^!w#/^!w#-Q!vz&i!vz&:]f=Q:i!vz+:]!vz/jQ!~W$!&-y,fB!}3:B!}3;_!#OR+S:k!}33D!}3-!'W>5S:lO2f1!}+$kQ:l!#OU$3If<f1g03Y`f1Q3GQ3GQ4af0O5O2i2O2HrpB012O!s+$0O4O4i2P3A1!%J%$Pi2Q3A2!&t/$QO4S:m!sI%R3Hms!s<$R!#98$i2S4__rc!s4$S!st$Ri2T4Hinv!s4$T!&Zi$n211100001012!s/$0!#?3$Mi2U3Hf!t]%U!sSEV2H!'ge$V!sRC!#6W%!sL&0!sL-122000i2W1e!u-$Wi2X4Hsok!s4$Xi2Y3Hf!$CX$Yi2Z3Hv!s3%Zi2[5Hpin!uy%[i2\4Hsc!&wp$\i2]3Hs!v$%]!#KF5!&te06p!&tL-!&s<-ei2^2E!u;%^f0O1Q3XQ4pO1!&Dc,!&lV&!&6s+UQ3HQ5VQ5X!&8i'4S:n!$$w'3S:oO3S:pQ!&Qc1:oQ!&Ef-!sY,!$Ha;6KQ!&DS?!%@t+8DQ6PQ1pQ6QQ6T!}O$6UO2S:q!sP&:qQ!%@b'O!%@d,!&B`Bg03ZlS:r!$I176]O6!%<PB!&AKD!&@:,!t6;^O6!%;xL!s+$!&@C,6cg03[PS:s!~+%Q6dQ6eQ6fQ!s8'!s+8!$JD&!%N]%Q!&?8U3XQ6iO1!&>r2:nO4eQ!&>e&Q!&>`9:pO3O4S:teQ:tQ!&>[$!&>K':nQ6!y|$u!&>,5:uO4S:veQ:vQ!&-M$!$og$!$]h$9JQ9IQ!$I3+Q!$I--3HQ!$I-+:wQ!$HJ3!$FV$!$E|5Q!$Ew%7O1S:xQ9T!#Hb&Q9VQ9XQ9YQ!$5C,9^O9S:yQ:uQ4AQ!$3K3!s@$O4S:z!$3K&Q!$3F1!tj%!$2~/:z!$2~$Q!$/2<Q9mQ9nQ9oQ:yO1S:{!$+67Q9qQ9rQ:{O!$'z':|Q!$'c3Q!$'^0:y!#SS'!$'D7Q9w!tD&}!#L+&!$':%Q9z!s@&~!$'5I9|Q!u20:|Q!$$8B!tm/!$#v7!te-!$#v%!t]:!#6p5!$#\08p!$#\-!#~O::2!u:4!#{RB!u:-!#{88!u:,!#{8&!u:4!tL'5Q:{!#xF,:|Q!#x%B!tL/!#wg7!tL-!#wg%!tL2!vX78!vX4!#wM'!#vL4::Q:{!#sf,:|Q!#sI?:<!u+0!#p=7!u+-!#p=%!u+3!t:,!#ox>:?!t:0!#ll7!t:-!#ll%!t:0!v>7A!v>4!#lR'!#kB4:|Q!#k-?:E!tr0!#gz7!tr-!s\'~!#gz<:G!sx0!#dn7!sx-!#dn%!sx-!uj7I!uj4!#dT'!#cD<:L!tX0!#`D4:N!tX/!#]R%!tX0!s`%!#]827O1S;!#]Z,O3S;1!#]8D:RQ:!#^i$!#Z12!#Yo/;!#Z1,!#Yo0;1!#Yo/8Q;0!#Yo&7!#Yo28!#Yo';0!#Yo=7!#NE&;!sj$dO3S;2Q;0!#Yj';0Q!#Xy$8!#Xy,!#X_0!wV$!#X_&Q!#XZ4!#X@0!sT$!#X@'!#W,F!sX$!#W,':bf0Q!#J3$!uG$!#J+%!s+$!#I|%!s+$T!#HsGU!sLH!#Igc!tl$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#I4D!v+$!#I4:_2N!t`%_f0O1n10212N12001021112W1112C!t8$N!s+$0i2`3Hsw!s3$`i2a2Z!'CS$ai2b2C!u/%!#E5$bi2c2_H!t,$ci2d2H!'X\$d!v;?!#Ng$e3P26!sS$ei2f3P25!s3$f!s`+0!vu9i2g3P2!%Zz$g!#N_Dh3P2!%[]$h!wQ7!sS1i3P2!vY%i!sSEj3P2!$K[$j!sSEk3P2!s3%k!u&El2P!tT%l!t#Em2P!#IH$m!sR=i2n3HL'!w@$ni2o5Vwr!'K/%oi2p3Vti!s3$pi2q6Vinlen!s6$qi2r3Va!sC%ri2s3Vn!s3%si2t3Vh!y9%ti2u3Vi!#Ip$ui2v3V!#TD%vi2w3Vsl!s3$wi2x5Vlo!#R6%xi2y4V!#Qs&yi2z7Vhshif!'La$zi2{6Vhmas!sU%{i2|3Vh!sq%|i2}3Vh!sa%}i2~6Vw!sP+~i303Vp!sP$30i314Vwsz!s4$1i323Vw!sA%2i333Vw!sk$3!'r/>C!#5o%2~!#5o+2~O2dO3Q1<efB!}/$!}F/!'jZ0AO1O1S;3!'JY$:VQ1<eQ;2Q1<e!$nD0!sp&!#fs-!#Ym'0Q:d!#Zd60Q:h!#Zd-;3!#db+!#H{,!+AB$:h!s/'dQ!+A>$!#I1%!#gJ-fE!#gG:!#3]-344Lil!~+$34i354Lai!s4%5i364Ln!s4&6i373L!wq%37i383L!w9&8i393LIN!s3$9i3:5Lstrm!s5$:i3;3LHD!s3$;i3<3LPV!s3$<i3=2LW!s2$=i3>2LS!s2$>i3?3Ls!{<$3?i3@2HLpB013@i3A2HK!s2$Ai3B2HW!s2$Bi3C3HRI!s3$Ci3D1s!s1$D!uZ$Bi3E4reg!s:%Eo").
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.szwrap32_u64 (cs_avail_in (ds_strm s)) ltac:(lia)) as Hu.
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
      refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w' bytes.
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
  ltac2:(KReplay.run1z (kr_t_FillWin6Bp ()) [] "#,kbp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng00S6S1BQ1Bg00bWS1C!s1$1M_S1Dp,2dsO1g00?WS1E!tS%3g005OS1Fp,3memp,1Sp,2spp,1pp,2zp!s\$p,2rap,5regs0p,3ROMf4f3O;g00:lS1G!sL$f4O2g00<9S1H!so-2dsf7O4g00@5S1Ig00@PS1Jg00BPS1Kg03[mS1Lg00TnS1Mf6!uT%N!ss$E[S1OQ1Ng00@lS1PQ1E!v_/Q!s6$!vQ$RO2S1SO2O2Q1C!vS$1O8S1Tf9g01P:S1UQ15!sU$1!s%$2!s+$!sn&VO1S1W!s2%Xg01P]S1Yg03UnS1Z!s^$XO2dO3S1[O2g01Q9S1\g00MES1]p,1p!sa%^O3!tK%Q1Tf:Q!tA0!xZ$_O1S1`Q1YQ!s}&`!s}&aO2Q1\f7O1!si/;!si1_!t4%b!sf-b!sf&c!sf0IQ1JQ1Kf9O2S1dQ1Jf9!vW'!s%>;!t,%eO1S1fO1!s$'S1gO1S1hO1S1iO1S1j!w'%IQ1dQ1Of9Q1PQ!wP&1!s%1!v|&kO1S1l!s2%mO1S1nO2S1oO2!xQ$=Gg00>OS1p!tr11!s+1!s%2!sJ%!w~$qO1S1r!u#,O1S1s!s5/!s9%t!t,7!s/%sO1S1u!sW3v!t^:!sO4w!sO1rO1S1xO1S1y!sF%z!|kB3HFWO<!w}'z!sJ$O2S1{Q1J!s3$Q1oO2S1|!vN$AIQ1pQ1tQ1vQ1wQ!t+RKp,1SO2S1}Q!}:%nS1~p,1Sg00CKS20O2Q!wa+DT!t9\OQ1Kg00F7S21!|/&2S22!tR$~Q!s:'g00G@S23Q1Qg0083S24!#4U%O2S25!tZ&S26!t]$G]!up`g00HeS27!t],8!t]'!s:&Q!tA+!t>$Il!t>cK4S29!t>,:!t>'!s:&Q!up'9NS2;!up-<!tU/L;!tU`Q!#4P'2S2=!tP&!s:'g00NLS2>!t>/OU!umcP]S2?!sI$!tD%@!x~$~Q!s;+g00QcS2A!#:H$STS2BQ1M!uw'1S2CO2S2D!xn+E!tg$VGQ!y6+Q!vN+!s,$g00W_!u,WS2FO4!u2'EQ1fO1S2!t6-O2S2HQ1J!tH-1EQ1hO1S2IO2S2J!ti$Xg!ti<Q!t023!sH/O2S2K!t,$!s8'Q1jO2S2L!s}$Z?!s}C!w8&[V!v^1M!se$]2!tdIKg00^I!sh1NO2Q1OQ2N!#8,,:O1S2OO2S2PO2S2Q!t3$_f!trF~Q2MQ!sz$2DO2fBQ!#>a3J!t]&!#;B&K!#;B,8O1S2RQ1YO3S2SO2Q1\p,1S!#;3'!sZ4Q!sR&T!sR$g00n@S2U!#6J%!#;O1kO1S2V!uk%!#>A$2XO2S2YO1S2Z!t0;!sk+4O1S2[!s^%\!tE&]!tE$Q!#6W$!sR-1!#:t0!s8+!sj$^O1S2_O1S2`O!#:[22aO2O1S2b!t]>1Q!tU'c!tU&d!tU%!{2,1S2e!uG@2^!sL%f!sh&g!u?&!#=q$!#=e$2!{b$i!sn=!u;%j!si&k!si&QO1S2l!tL>rO1S2m!s\&n!tG0!vG%!z<$o!v0'pO1S2q!v-@1q!sQ%r!s{&s!w]'!v1,g01R>!t/&!t&,t!w4%u!#Bj-!xh2WO1S2vO1S2w!t+&x!u%,!vG&yO3O2!s$/g01R\S2zQ1>!s%$Ig01S6S2{Q1pg01T:S2|p,2fxfM!t<$<!zk42!ya7!s%$!{%%!yJ/}!s73~!tx%30fLg01U<S31O5Q!tA'0!tA4!#BZ:1Q!|7%!s$7S32!t4&3fLQ31O5!wi&!~N30O4S3!~Q10!w%'X!si&5O2Q1^O3S36!sO9`!sO&7O2S38Q1\fJ!~s4!sS+b!sS&9O2S3:Q1\fI!sS=!#7O%!sX%;!xI,!wM4!w,43<O1S3=O3S3>!t&;2[O1S3?!t,&@O2S3A!t0$LQ1MfK!sr&!ti<2^O1S3B!se&CO2S3D!uFEqO1S3E!s[&FO2S3G!vP-6Q15O1S3HQ1Cg01VHS3Ig01XNS3Jf0g01YVS3KQ3HQ3;Q!s/&@!s/'C!s/'Fg01Z6S3LQ3HO1S3MO3!s$%S3N!{f$ZVS3OO3S3P!ts,2f1O2S3QQ1TfOf1O2O3!#R4$i201rpB1120!|W1O2O2i211RpB0121O2f0!su,MQ!#8r>NQ2TO2Q!#8$3NQ2]O2Q!#6a3NQ2dO2Q!#673NQ2gO2Q!#5_3NQ2kO2Q!#5A3NQ2nO2Q!#4a3NQ2sO2Q!#3s0NQ2xO2Q!#3H4!sa0O!uA:O!uA:O!uA:O!uA:O!uA:O!uA:O!uA7O!uA9Q!#5\,Q2{Q1p!#47'QQ30fPQ!#4K133!s:&!tC%!#3A$!~v/!~^%N!x_1!~F%M!s;'!}H/!}$/O!}$5!|`%M!s;2G!t2,3HQ!{'+!zz%S!zz/!zu;!zp7Q!x7:R!x7:R!x7:R!x7:R!x7:R!x7:R!x77R!x7:!s_/S!u#:S!u#:S!u#:S!u#:S!u#:S!u#7S!u#7!z6>UQ30fT!z66T!z6FR!z67Q!z6CS!z6;Q!z67R!z6:W!z6[U!wu:V!wu:V!wu:V!wu:V!wu:V!wu7V!wu8!s]/W!te:W!te:W!te:W!te:W!te7W!te5!yZ>YQ30fX!yZ6X!yZFV!yZ7U!yZCW!yZ;U!yZ7V!yZ:[!yZ[Y!w[:Z!w[:Z!w[:Z!w[:Z!w[7Z!w[6!s[/[!tK:[!tK:[!tK:[!tK7[!tK3!x~>]Q30f\!x~6\!x~FZ!x~7Y!x~C[!x~;Y!x~7Z!x~:_!x~[]!wA:^!wA:^!wA:^!wA7^!wA4!sY/_!t1:_!t1:_!t17_!t11!xJ>aQ30f`!xJ6`!xJF^!xJ7]!xJC_!xJ;]!xJ7^!xJ:c!xJ[a!w#:b!w#:b!w#7b!w#2!sW/c!so:c!so7c!so/!wn>eQ30fd!wn6d!wnFb!wn7a!wnCc!wn;a!wn7b!wn:g!wn[e!ve:f!ve7f!ve0!sU/g!sU7g!sU,!w:>iQ30fh!w:6h!w:Ff!w:7e!w:Cg!w:;e!w:7f!w::k!w:[i!vK7j!vK,fdQ!#{n&i!w-,BQ!#i{&dHS3RfjO1O2Q25!u#,!sH,j2S3S!sH'!#`b'!sO511KS3T!sO';!sO2g03]GS3UQ2BQ1M!sL$1Q2C!sn/1DfjO1Q!#~q'!t204!sB$!tN0!s?%;!s?%!t>,!vN,!y?>nQ30fm!y?6m!y?Fk!y?7j!y?Cl!y?;j!y?7k!y?:p!y?V!wi&Q3R!tS$!xW8Q3Sfm!xRBQ3T!sJ'!xM3Q!xH+m!xH9m!xH>m!xH;m!xH<!u35n!u3Fn!u3Cn!u39n!u3>n!u3;n!u39!zS>rQ30fq!zS6q!zSFo!zS7n!zSCp!zS;n!zS7o!zS:t!zS_S!tS$!x%Cq!x%Cq!x%9q!x%>q!x%;q!x%:!te5r!teCr!te9r!te>r!te;r!te7!yf>vQ30fu!yf6u!yfFs!yf7r!yfCt!yf;r!yf7s!yf:x!yf_T!tS$!w[@u!w[9u!w[>u!w[;u!w[8!t?2v!t?9v!t?>v!t?;v!t?5!xr>zQ30fy!xr6y!xrFw!xr7v!xrCx!xr;v!xr7w!xr:|!xrU!w5+x!w59y!w5>y!w5;y!w56!s{/z!s{>z!s{;z!s{3!x0>~Q30f}!x06}!x0F{!x07z!x0C|!x0;z!x07{!x09p+01A!~#X1Df|!vt>}!vt;}!vt4!s]/~!s];~!s]1!wQ=p+01CQ30p+01B!wW5!s=,!wZ@p+01@!w]7~!w]B!vo$!w`;~!w`6!t8,!wc8E!#6dX4!tV&!vk8!uz$!vn1g03^Vg03_3Q!sA$!#7P&O1!}d%!vt$O1O1S3VQ2Cf9O6!su'!#7w$VO2Q2DO!v~$@Q!$IjT!ub$p+01DO;!$%3$[6S3W!$6u-p+01F!sx%!ss'+01EO9!sV%\<S3X!$#'&!t,-+01!$4=$g01]HS3Y!s8$Q!$1i'zO2S3ZQ1z!xF&Y!t6+Q20!s:0!$?A'!#Hj'!s?+7!s?;!$<|'<!s?1!$;k&Q2>!s?$g01^MS3[g01_U!vU3dsO4S3\!vr&!uG$!y]%=g01``S3]!wS$A!sG%f0O1g01a9S3^Q1@O1S3_O3O1S3`Q!sP++01Hf1O1Q!sB%!#|B&21x!y{$2!w\,FO1!z05!}6AI!}6&H!}69H!}6IF!}66!x`%!}9EG!}9:!sf0!}<2F!}<=K!}<R!zw5H!zw4G!zw$Q!zr;I!$:R$!yF%IQ!z`4I!z`6I!z`;I!z`;I!z`;I!z`4Q3[Q!zB/I!zB'Q!yn2K!yn4!yi3I!yi7g03`C!vU3J!vU++0!|3$bdS3ag01c?S3b!sTAO8!|f%dKS3cQ!s;%J!sD,!~q&eWS3d!sD<faS3e!sD<gkS3f!sD'!vO+!#5>%1S!zJ&IO1O6g01i7S3g!sr,2zp!sG-4!u}'f1O3O9g01jAS3h!t',!$>-+xO1S3iO2S3jg01kDS3kQ!s%'g01kcS3!$Ro$3mO1S3nO1S3oQ1D!t9'5g03aL!t$&K!u,<JO1Q3aQ!uW+!sP@O6S3pQ!uU+K!uU/JO1O4S3qg01nLS3rQ!vp+K!vp'JO4S3s!y{$pQ3qO2S3tQ3rQ!w`+!sP1u!sP$sQ3tO2S3v!sP$c!sP8w!sP$uQ3vO2S3x!sP$!yM4K!yM/J!yM$Q3wQ3xO2!ux$W!sW=!~''J!~'AK!~'/K!~'5K!~'6K!~';K!~';K!~';K!~'DK!~';M!~'DK!~'7p!#:C$!s$-7Q!{4+K!$P4-Q1EQ2WO1S3yO2S3zQ!{4-Q3oO1S3{O1S3|O1S3}O1S3!{p$!{+$bV!sx&L!zZ<K!{+2!sP@O6S40!{+,L!{+/K!{+$41Q!{#/L!yL'KO4S42Q1IQ40Q41O2S43!{#0!sP1!x|$42Q43O2S45!{#0!sP16!sP$4Q45O2S47!{#9L!{#/K!{#%46Q47!{#;L!{#4K!{#AL!{#/L!{#5L!{#6L!{#;L!{#;L!{#;L!{#DL!{#;N!{#DL!{#;G!{#;L!{#31yO1S48O2S49Q3~!#?n+!$BM$5g01lBS4:!#MO$!tC&Q1B!sy,NQ3jQ3of0O5i231zpB0123f2!#Mw+f>O6!sV,M!sV%!#N>,5Q!t-+!s8%!t-0O!t-,!t%&0!$E_&p+01J!t&/!tZ&!$K5'5g02BAS4;g02BbS4<g02CkS4=!t&'g02E2S4>p+01Pg02F7S4?!tM$KQ1B!y1$!s0$Q2Y!s/'!y0'!s5&7!s519!s50!w0+!sD&!$[0&!s6'!#LQ&!s6';!s611K!tV&!vU%!s1'L!sE'!wr'NO1O1S4@Q3LQ1BO1!xl0!s$0g02FTS4A!s0$G\S4BQ3R!si&Q3T!s0+S!s0'!#MZ'!t2$O4g02HbS4CO4S4DO3S4Eg02IgS4Fg02K0S4G!#5]0!s%n~O1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eQ3yQ3~Q4GQ!sP%fO4S4gQ3KQ4<Q4FQ4fQ3iQ3og02PFS4h!$Rj,4iO4S4j!sR%g02L9S4kQ3Og02MBQ4iQ4h!$Uy$4lO4S4m!s{'!sJ%3c`!sJ$!sk$n!t?-eQ48!ta&!vh8!u/%oO1S4pO1S4!$Ug$4rO1S4sO1S4tO1S4uO4S4vQ3LQ4<O1O3S4wO3S4xO3S4yO3S4zg02TMS4{!}_,zQ!#;&$p,1Sf3g02QOS4|!|X'1B!#T$$!sD$0O3!~,%g020;S4}Q1QQ1nO2S4~!$jG$Q1QO2S50!$f/&nO2!s?'oO2!#5h$S5!#5q%S52!sN'!s\$!s}$cS54g021?S5!$^=$nf1!tE$000i242Ha!tQ$4S56Q53Q5!$ap%!t--pB1!sF$7Q!to%2OO2S58Q!td+2O!td+2P!td,9!s/':!t#&!tO%2O!tO,!tI';!tI0!sk,!tI'<!tI&1RO2S5=!tI,1R!v/,S!tI,>!s/'?!tI01R!tI5@!ul1S!tI3Af1g021cS5Bg022=g022c!w&'O2Q50eS5CO1S5DQ5>f4Q!s3%EQ59f7!s3&FQ5!#7v$Lg023DS5GO1g0240S5HQ!s3'PS5IQ1Bf1O2S5Jg024nS5KQ1B!sE$8^S5Lg0260S5M!s;'6[S5Ng027:S5OQ5Og027ZS5Pg029BS5QQ1Bg02;7S5R!z7$3O2S5Sg02UXS5TQ5SO4g02;ZS5UO7g02=DQ!t'&Q5PO2S5Vg02=ff0f2Q5BQ3Ig02>XS5WO2S5XQ1C!s9%?8f0f!v&$WO3dg02?d!#7`$f1O3O4S5Yi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!wj$8S5Z!|E+f0!|C%1!s>$[f0p,1SO1i297__arith!sh$9i2:7__sat33!s7$:i2;!s7&1!s7$;i2<!s7%29!s7$<i2=!s7&8!s7$=!s='>!s_&0!s7$>!se'?!s=&2!s7$?!t5%g02@\S5\!~J%P!{V$3Q2Rg02V?S5]!#7h$5^O2S5_O2S5`O2g02V_S5a!sZ$5`g02WBS5bQ1IQ1}Q1O!s>&O2S5c!#eG%!s=+!t1-Q2!|'$dO2S5eO2S5f!t%$WmS5gQ1}Q5c!s+$fg02XVS5h!sl$}Q5Bp-0Q1}O2O3g02Y<S5i!w5$B!|f$Bf!|8%!|t%!%+o$2YaQ1Of1f0O2O1i2@1y!sJ$@!sP%S5j!#5V&Q5B!#5B%O2Q5`Q5eg02Z?S5k!t1'!s%/P!t=0!s19P!sS&5!tY&ZeS5l!tg+[HS5mQ1P!tj&4O2i2A1m!sc$Ai2B1n!s1$BS5n!~n$Q!sn%!#6-%oQ5_Q5dQ!tl823!tlE!sJ$!tl+Q!tg'Q5mQ23!tb,!t]%!tX'p!x&%!sZ&!x3%qQ5^!yL%[lS5rg02\QS5s!t\,5]Q5]!tT:5s!tN']f0O1!t>&2S5tQ3~!t8$qO<OBOBS5uO<O6Q4~Q52Q56Q57Q58Q5:Q5;Q5<Q5=Q5?Q5@Q5A!#6~%!yt%v!#6~+5d!#6~'5e!#6~+w!s/'x!#6~/5d!#6~4y!#6~/!sk,!#6~&zQ5DQ5wQ5EQ5>Q5FQ59f:!#6V%{!#6V'Q5GO1Q!#6L%Q5JQ!#68+5LS5|!#5-+NQ5O!s%$Pg028:S5}!sB7Q5L!s=9!#6R%9mS5~!wR$KO2S60g02:PS61Q5SO4Q5UO7S62!skC]0S6!yH$5SQ!st&E!$l:3!$gq$!$rW464O2O3Q61g02<aS65!so$!sl%QO2S6!%7x$mO1O3S67!td+8O7Q3^Q5OO1Q!ur:!u0BQ5Sg02<:S69Q!tE%66Q1<O3S6:!t5+;O7S6<O8Q5VQ5Y!#8F$!#8:$!#81$!xm$8!t|$!%3Z&0O2S6!%#m%f0Q64O!$}{%6>!#5M%!sM$1O2S6?Q1Of1Q!%7=$S6@!yJ-8!#8c$p+01MO2!#8]&C!#7T%!tS%C!#7T$!#7q$!#86$!#8B-!#87-!#8+-i2D!sm&4!s7$D!ss%O4O3O6O8Q2zQ5H!#k{$6AQ6AQ!#hu%?Q6AO1S6Bg02QmS6C!#D\%PQ1\Q1~g02]SS6DQ!#NB$QQ!#N=~!#N=]NQ!#NH2!#N=+O!zS%E!#N=DQ4AO3Q!#N3'O!#N3'O!#N3'O!#N3-!$eX$4Q4CO4S6FQ4eO2S6GQ3yO2O1Q3~O4g02RnQ6A!yY%HO!#v'%g02SPS6If0O1Q6DQ6FQ4fO2S6JO3O2i2E2bs!zF$EO2eQ!#Ro+Q4DQ4gO4eQ4;Q4<Q4EQ4jQ4yQ!#I]-!#Sj-!s-'f0Q4|Q!}~&!s>$!#@E%!sG,!#Ih&!#6sG5DQ5>Q5EQ59Q!#Ds$!#5@1g02c[S6!#5B$!#5J&!}sB~!t^-O2S6LQ5TQ6L!}p&!}f;!u>1!sf+3f!#AL$9!|_YQ5!${]'!#@Y/5]!#as$6MO2S6NO2S6OO2Q5a!sT+6OQ!#AY%!#I-$!uF,PQ1O!sM-O2S6Q!#3F$!sA1!t>/1E!%A}$6RO2S6SO2S6TO2S6UO2Q5gQ6PQ6Q!s+$UQ5h!s/$P!#Ao%6PO2O3Q!#Aj<5j!vS3!#?Z&!u%,VQ6OQ6TQ!#AM^!#@`+oQ6NQ6S!#@U_!#?|+qQ6MQ6RQ5rQ!#?gKtQ3o!sZ$!sQ$6RO2!#?W$!#?T?!#?H$6SO2!#?E+!s4$!#?E$6T!#?E'6W!s/%!#?B/6S!#?B2!#??/!se,!#??$!|v96W!#?H$Q!#?A$!#?>2!|w4!#>zTQ60Q61!|~/!sS@LQ!#<S/0Q1:O1O3!sc&!}e?!{U32PO2O2!}e0!#;LY!s+$!#;A5!#;9-6BQ!#;+2Q6JQ3i!#7Z$oO4Q!#7N+Q!#7I0iO2O3!#F4%!#7@6j!#7@0mQ4x!#6Lh!xN3g03Zl!xPV!#6P$6!wk'6!#6RJQO3g03[P!zf%!#6Xa!#jd%BQ6D!vT$iO2S6X!s4'l!w&$1!vz4m!vz1nQ4wQ6V!sp'XQ6XO3!s[4n!s[1!#^n'!#;v-!#jx$4@Q4@f2!#;l%4@!uu$!t&%E!#;bc5ZQ5[f0!#?z+X!#?z$YO1!vh`5\Q4@Q5`!#9w$!s1$!#9r/4@O2S6ZQ1O!sN'S6[!#9h%!s<+eO2S6\!#9E%ZQ6[!s+$\Q5h!s/$Z!#9E&Z!#9ED!vc$!#6Z%4@!#S_&Q!#O3M5vQ5xQ5yQ!#Mt6Q!#MmEQ!#Mh8Q6<!#Jz'!#IsK6=Q1Of0Q1SO2S6]O2Q!#IE2!x@,!%?m$6^p+01T!#IS&!s+$!#4z~!#4z6GQ48!#EV'!#4z<u!#4zAvO4eg02eA!|K%O2O6!s$'g02ebS6_!sV/!#iV%gQ4zO3O4S6`eQ6`g02fj!s?$!t''PQ6FO3!sU'v!s/'!#j?'!#jd'j!sy,!#i['!s$'S6af0O4Q!tQ+PQ6FQ6aO4S6beQ6bg02h9S6c!up$=!$6'%RQ2!x7$d!%5}9!sJ&TO2S6eQ2ZO3S6f!sG6]O2S6gQ2bO3S6h!sG6dO2S6iQ2eO3S6j!sG6gO2S6kQ2iO3S6l!sG6kO2S6mQ2lO3S6n!sG6nO2S6oQ2qO3S6p!sG6sO2S6qQ2uO3S6r!sG6xO2S6sQ2yO3S6t!sG535O2S6u!%?r$6v!sG67O2S6w!$:C%O!#T|$x!sN69O2S6y!sN&N!sN%zQ54O2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2fsQ6cQ6fQ75fo!s1$hQ74fk!s1$jQ73fg!s1$lQ72fc!s1$nQ71f_!s1$pQ70f[!s1$rQ6~fW!s1$tQ6}fV!s1$vQ6|p+01H!s4$xQ6{p+01G!s4$zQ54p!$AZ$YO4!s$9!ut,!y|$Q!#S@'R!#S@~!#S@^OQ!#SK2!#5&+PO1O1!#S=SP!#S='P!#S='P!#S=-P!#S=-76Q4fO2!}B16e!v[&76Q4GQ4`O1S77!sL4g!sL+g02hTS78Q4fQ4hQ2aO!yV$9!sY4i!t#1pO1S7:!sL4k!sL-hQ2hO1S7;!sL4m!sL-l!sD4o!sj1!t8$<!sL4q!sL,78Q7:!sR$t!u4%=!sT4s!sz-i!sD4u!sD-e!sD4w!up1rO1S7>!sL4y!sL1sO1S7?!sL&54!$-M4!s$%S7@eQ7@eg02i]Q76!~W&Kg02jfS7!$rA$2kFS7BO2S7Cg02lOS7DQ1BQ7BQ2RQ4fO4Q3KQ7CQ!s=+1QQ77!s=52\Q79!s=6cQ7:!s=6fQ7;!s=6jQ4l!s=6mQ7<!s=6rQ7=!s=6wQ4i!u-6XQ4e!s=6`Q7>!s=6bQ7?O4Q3LQ7C!|u=S7EO3S7FeQ7FQ6c!wy$!#pz+!%oNC!s%~!s%7i!#g;2!s$qS7GO1S7HO2S7I!#eX%!#Fr&2YO2S7JQ1OQ2YQ!sJ%KO2S7L!sM1!%kh+7M!sS$!#7#&!sY%NO2S7O!sY&28!sH$7!sH0PO2S7Q!sH':!sH$9!sH0RO2S7S!sH'=Q1O!#7`+!sH%TO2S7U!sH'@!sj$!#7s'!sI%VO2S7W!u21!$Y2'2S7X!s[$!#8@'1!%[L$g!vE%!v&$ZO2S7[!sh1;!sh-\!sh$;!sh2h!sh%]O2S7^O2S7_!sh/!#7n$2S7`Q1O!s3$Q!sQ%aO2S7b!sQ3OO2S7c!sQ&O!uP&dO2S7e!tf0!#9q'Q!tL%fO2S7gQ1OQ7f!{L&7G!sA%hO2S7iO2S7j!#?2$7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2!|U$}Q7I!#O<Xp-0Q!#KQW!#oB;g02d]S7u!sE7f3O6S7vO7S7w!#L8+2!#L8Bi2F4__p!$$>$FS7x!u+&1IQ6=f!xm$yQ6?!#LD-!s+$FS7zf!#^&$!$OG$!#oZ+7{!#o'+3!#LV,!#QuT!w=~!w=M7vQ68O7S7|!#t'+!#si@Q69!#hz%!{-%}!#sa&7~!wUC!wM%!wJ+f1Q6>O2S80!#s;$!sv$81!wT5f0Q1}!w=jO4Q6cQ7LQ7t!s/$JQ7K!wQ~!wQN!#m4FzO2Q!#zk-Q7v!#y,-!#cfCg02loQ!#zx-2XO2S82O3S8!#cD'!x5Q!|5$zf0O2f1O!$:G&2Uf1!t&&4!#f_/!xA-|!$LC$+01N!|Y~!|Y~!|Y4!|ID1Q!#~0'!w~K83Q69Q!|u+!|rU1Jf0!%~%%Q1OQ84!|w$!wY9{!wYk!|u&OQ7s!s/$MQ7N!|u~!|uk60Q69!|m;!#9fD!|$4O!$%v%!|$$!#9_6f0Q26!#B\'p!$S9$!w?_!w'\!u+'BQ3KQ5Gg02_IS85g02`5S86!#L3$mR!s-%n;!sR$QO2g02ahS87!s_$mO2S88O3Q!sV$Q!s<&kQ3!%;B$!s6&lO2O3S89O3g02bQS8:O2!xN'O3S8;!#|4-=S8<!sr$!s+$!#lw%f2!s6&!$B8$2O2S8=f2!sE'O4O4S8>f!#mO'O4!#7:|2GO2S8?Q61Q!$Bl$2[O2S8@!yY+!#@_84O6S8A!~c/!#3sP!s|95O6S8B!{JB!$4I%g02ndS8!#dK$6Q8@O3O3!#4Q:7~O8!#BLDG4__x!#e'$G!{r%i2H4__p!s:%HS8D!z$0!#93$2Gf1O2f!%+L$f!&+l%f!&5A%f2!#4g$!#4n&f2!#4m,S8E!|a4G!|g%!s+$HS8!|p$2Q2!&1E-!|}/G!}&%6!}&_!#5C%QQ7rQ6cQ28Q7P!#p:Y!#5@X!x]@6!#>p0!#4|LS8G!wk$JQ1Qf0!#4o3S8Hf0!#O}'p,3PV2!#li/!#4j~!#4j,Q8DQ!xU%8!xU27!xU2K!xUhSQ7q!xU$:Q7R!u%[GQ!v\%9!v\+HD!v\~!v\=!}F0!#6y+!#6n11Q8>!#6Cx6L!#68,^O2S8I!zh'!#5u]!#5ZJQ!#5U+I!#5Ub!#5M-!#5E$!#5B5!$#:%!#5G'!#4oBf0Q2:Q2L!#WH,!yJ++01Fp!$gL$!yN_!{=&UQ7p!{=$=Q7T!{=Z7xQ!#S?+!$m3,X!#SD&8!$|~,!%$;$!u0_!#In~!#Inl!z&,2!yw4S8K!yz0!#IRT!$Gz$!w$+O2S8LQ!#SK92=!wDo!yN&WQ7o!yN$@Q7V!yNb2E!#a7+p+01H!#G2~!#G2G!#G8,Q85!#FV0oO2!s71n!s7,8Q89!#r~%!#F]0!#6_1!s+5!#FQ$4O2f4!#F=+!s22!#7C04Q8=O4O4f1!s?5!s62!t'%3O2!#wW%!#??_!{>%!$b`$lO2S8M!s4'9O2S8N!{T%!#8%%VO2S8O!#?k2!#Nyq1Q8N!#HFA6O6!tNF!t7FM!uBa!tm:7O6!#3TJOO3Q69!#:M=!#:QJi2I4__x!$7K$Ii2J4__x4!s4$J!#:m<!s%%JQ1~f2f3!#[C&!$T{&4O2S8Pf5O2Q8PQ1If8Q1OQ1~f3f4!#IE/!#W41!s+5!#;]0I!s+$J!#;i2@Q2QQ2NQ2MQ2D!#3J0Cp+0!$}s$E!#3Y$:!#3Y^!#5K%[Q7n!s/$XQ7Z!#W~~!#W~i!#QV%!#W~kJQ2G!#W~C!#HZ,p!%'>$!w@_!#`s~!#`sr!#Up%IO2O!#`{P!#j}/Y!se,!#a'X!tO$2!#j{%Y!#a&92H!wmp!|/&_Q7m!s/$\Q7^!#a/~!#a/jL!|/s!#I`&!|4C!#IQ,p!%<M$!wE_!|4~!|4z1j!|4a]!|4RS8Q!|74!&tO&!|7$]!|77S8Rf0Q2K!wsp!|:&bQ7l!s/$`Q7a!#N8cp+01Z!uH$!s0$p+01P!yj~!yj<Q8QQ!vS$!$%='Z!tam!vX&eQ7k!s/$cQ7d!vXcOp+01Y!%/F$+01Yp+01O!}D~!}D~!}DU!#Dv<!#9pSO!#su+!#}c:!y$'Y!w1m!y$&jQ5!s/%gQ7i!y$dQ6^Q1SO2Q!$QP&!$'x~!$'x~!$'x1;!#6hWh!#?v]6]!#6^'h!#ys:!$fN$^!w5kO4!$K1B!#Ks%g02oGS8S!$K3%S!$K3~!$K3^PQ!$K>2Q7fQ!$K#RQ!$K#'Q!$K#'Q!$K#-QO1!$K#+8TQ4_O2S8U!#~|%UQ7HO2!$>t18SQ8TQ4`O2S8V!sO&V!sO>aO2S8W!sO&W!sO>bO2S8X!sO&X!sO>cO2S8Y!sO&Y!sO>dO2S8Z!sO&Z!sO>oO2S8[!sO&[!sO>pO2S8\!sO&\!#I,$!sO8qO2S8!{n%Q8]!#@H$!sO8rO2S8^!sO&^!sO>sO2S8_!sO&_!tr>tO2S8`!sO&`!~%%2!$KY>8aeQ8aeg030LQ8TQ3KQ7A!$s/$O2S8bQ7D!$s=%4!tF$4S8cQ3KQ!s@0`!s@&d!s@4a!s@&e!s@4b!s@&f!s@4c!s@&g!s@4d!s@&h!s@4o!s@&i!s@4pQ7YO4S8j!s@4qQ7]O4S8k!s@4r!s@&l!s@4s!t6&m!s@4tQ7hO4S8nQ3LQ8bO1S8o!}`;S8!yb$qeQ8qQ6cQ!#Jj+K!}v,S!}v+S!}v+S!}v/SO1O1S8rQ3lf0O6S8s!xf&sQ1EQ1eO1S8tO2O2pB1122S8u!t4$!t:O8r!$'\&!t0%v!t0&v!#Gp%!t$'w!t$Xm!s{%x!s{&x!s{2y!s{Xn!s{%z!s{&zQ!uz1{!$G+$8|O2S8}O2Q1Bg031VS8~!t',f0!$fp%2!tN/g032oS90!sN1S91!t9%91!t90eQ8ueQ6cQ8wQ8}!t5%4BS92!u0,!t5<5[S93!sN1S94!t5&4!vE0eQ8w!t5%yQ8|Q1BQ92!v0,!t09Q93!sI1S95!t'&5!t'3y!t'%{Q54Q1BQ8~Q8r!s|;0!sB&S96!su&6!v13{e!#=B,!xN2g036nS97!#=5%U!#=5~!#=5^R!s1,Q!sE'L!}J/!#=AS!{6=!#=5&98!~D%3S99!vz&9!vz0!|:397Q98!}s-3S9:!s_&:!xR0!s_:m!sZ%;!sZ&;!sZGn!sZ%<!sZ&<!to1!#9{+S9=eQ9=eg0384!x\&T!x\~!x\`Q!s1,P!x\3R!x\XR!x\+R!x\+R!#8#-R!#Bw,Q!#9^13lQ8t!s=6!xW%Q1j!sB6m!s=9n!sp%!#:E,2S9>eQ9>Q6cg039>S9?!$s@%TQ98Q7Dg03:GS9@Q3Ig03;NS9AQ!%a3$!$_B'2vO1S9BO1O1S9CO3S9DQ3OO4S9EO4S9FQ1IQ!s}3Q!sx$Q9A!%a^%1EQ9BO1S9GO3S9H!sf&IO4S9J!y^$Q6c!z9&3zO!'Ip&!xc+9CO2!#O5$!#NG~!#NG4!$Vq,!#s_E!%Ip13yO2O!$MpW7y!v&&1~f1!sn%!#N78!$&s1K!#RD~!#RDs!$%w,!#v6H!vu%9C!%M<%Q!%Kb'!v{P8L!yt%f!ym-!$&RFK!#R2d!#6\&1~Q6DQ98!%Fw$9K!xQ&!{\&9K!tg,O2eg03<US9LQ98Q9DO2eQ3Ip-0g03=[S9M!|x'EO3g03>8S9N!}A-g03?=S9O!sL-S9PO4Q!sv&PO2n010!s#$20101eQ9FeQ6cQ!}N$!}L-j!tn'p,1SQ9G!}G~!}G|i!}Gji!}G<!$aZ+!#b^~!#b^t!$a;J!}B3G!}Bb0!}B,G!}B?!$a;+O!}=wfO2S9Q!xG&!}='Q!tb,O2e!|@'H!}8+Q!}3,IO3Q!}-0Q!}%,IO3S9R!}%,R!}%6J!#Gk&g03?Z!sn/!#Tl$!sq$O2S9SQ9EQ3KQ9SQ9IQ3LQ9S!#@6$S9TO4S9UeQ9Ug03@dp,2fxQ1pg03B1S9VQ4NQ3KQ3IQ3O!s/-LQ3I!sh'WQ3KQ1?Q7!%A_$C=S9XQ4f!#A{%!s>%Q9XQ4i!s95u!#Am%!s9%!#Ar&S9YQ7EQ8pQ9Tp+01VQ!#D<~!#D<WS!s1,!#I}%!#D<+T!#D<HS9ZQ4A!#D=+T!#D='T!#D='T!#D=-T!#D='Q2~!&H%%UQ31g03DCQ4hQ32O1S9[Q3KQ7BQ4G!#D9$!s4&hQ3<!s4+77!sK-n!sK,GQ3o!s40{!s40|!s40}!s4,f!s~'>!s8'u!s8'?!sA4GQ4L!so/4M!s40N!s40O!s40P!s40Q!uF,!t4+9!s/':!s/';!sX'l!s8'<!s/'=!sA'i!s/'e!t,-[!t;0\!s40]!s40^O!x^$7!x^@!s$IS9\Q3Lg03EMS9!t4$kQ4t!t<%8bQ!#_['!#_J'!#_9'!#_$'!#^o'!#^^'!#^M'!#^<'!#^''!#]r'!#]a'8nQ!#K247h!#K2<!sB8m!s=9n!s=9o!s=9{!s=9|!s=9}!s=9~!s=84H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=%!#em<!s$cQ3KQ9@Q9D!s/'HQ3LQ9@!~|%Q3L!#=3%9@!%JW$!sB%Q3KQ7A!s%'B!#k?$9^Q5sO2S9_Q7!s6$`Q7DQ!s4$!s/$^Q5sQ7D!sV%!&4[$O4!%KQ$4u!ur%!sYBfQ3iO4!%Z$$!%6]&!t4D3y!t4+fO4!u8$`!#5R'9S9aQ6aQ5BQ7Ag03FTS9bQ5H!%Jt$2S9c!s{$!s9+Q!sU$O4S9dO2Q1CQ9cg03G^Q1pQ!#?h$5WQ9WQ9Yg03H`Q2~!#>\$g03ImQ1BQ9ZO2Q9TO5Q!%L%&8Q9dO3dQ5Xg03JMS9eQ16f0O1Q16f1O1Q1!%<q$6f2O1f1f0!%m@+3JkS9ff3f2O2Q!s/$1O2O3S9g!#E9$!sN%Q9f!'\B$!s/%0O2!sh&6f3O1!sA$!&[m%S9hQ9g!sB&4O1!t$$!sB&g03KUf2!tO%f0n20!#Ci&12!s-%0i2K2b!#e<$Ki2L2b!%,r$L!s+$BS9iQ!uR49hpB112K!s+$L!s+$BS9jf0Q1<Q30Q1\Q2~O1S9k!&#Q&~!w>%!uM$!sK%!uO$Q1<Q9kO2O3dO4i2M1HpB212Mf4f3!u+&L!&a8-g03L9S9l!#`Y%W!#`Y~!#`Y^TQ!#CN2!#CC+U!#`YWUO!#CB&!s0$S!s0'!#CB'U!#|R-9mg03M?Q9aO1S9nf!&ME&HQ1CQ3IQ!'d<$3NDg03OMQ7Eg03PVO2Q9nO2O2Q3OO3S9o!%Ds%!&b|'Y!&b|4!w[%QZS9p!#J=%VQ9mQ9aO4!&f,4W!#E&%V!&f,2!%Ez$!u+$R_!u+&qO2O1g03SbS9rQ9m!s_$g03Tj!sG&sO3!&f^%!#fk$!zo$1!&gY1!yB+X!yB~!yB`U!yM4!yB,V!yBXV!yB+V!yB+V!yB/V!yB0tQ!y80!xe5Z!xe8Q!x`+WQ9t!x`:X!x`&W!x`:tQ!xV%Q9rQ9t!ss&!xG9!&lx@Y!t7&X!&lx8X!&lxH!'Wc6p!|k&!sb%!&lx<!'Wi:!sf0!s>&G!t>0!&lx7!'WrS!{U1Z!{U~!{U`W!s1,!#S|%Q6Y!{ITX!{I+X!{I+X!{I/X!{I0u!{IC\!{IBYQ9u!{I:Z!z8&Y!{I:u!{I/u!ss&!{I3!x&0[!x&~!x&`X!x54!{e,Y!#4YWY!x6+Y!x6+Y!x6/Y!x60vQ9nf1!x651T!#A|$!x<&]!x<BZQ9v!x<:[!x<&Z!x<11!x<'v!x</v!ss&!x<1!#4W@]!t/&\!#4W8\!#4WHZ!#4W9!'_?=6^!#4K9Y!#4K9Z!#4K<!'_?R!{A+]!{A~!{A`Z!s1,!tY'6^!{5T[!{5+[!{5+[!{5/[!#|_-9nf3!{286!{2-`!{2B]!vx&^!vx~!vx`[!w'4!#3;+\!#3;W\!w++\!w++\!w+/\!#3;/w!~I:^!}@&]!}@14!~I'w!~I/w!sP%!~I3!x&57!x&-a!x&B^!x&&_!x&~!x&`\!x54!x&,]!x&X]!x&+]!x&+]!x&/]!x&0x!x&:_!x&&^!x&15!x&'x!x&/!x\&!x&0!#7K@a!t,&`!#7K8`!#7KH^!#7K9]!#D|E_!#D|=]!#7W9^!#7W<cf1O2S9y!#7ZM!{>29!#W2$y!{5>a!{5&b!{5~!{5`_!s1,^!{53`!{5X`!{5+`!{5+`!{5/`!{50z!{5:b!z-&a!z-18!{5'z!{5/z!sP%!{51!wN/b!wN&c!wN~!wN``!wY4!wN,a!wNXa!wN+a!wN+a!wN/a!wN0{!wN:c!wN&b!wN19!wN'{!wN/{!sP%!wN-!#3[@e!t'&d!#3[8d!#3[Hb!#3[9a!#3[EcO1O1S9|!#3^9a!#3^9b!#3^<!'r<R!zb+d!zb&e!zb~!zb`b!s1,a!sE&9|!zVTc!zV+c!zV+c!zV/c!#D?/!zS8f!yN&e!yN1<!zS&!vf%f!vf~!vf`c!vq4!zN,d!~JXd!vr+d!vr+d!vr/d!~J0}!}j/}!vg%!}j0!w63g!w6&f!sH$S9~!w9+=Q1\!$%:$:!sH-O3S:1!&QH+!su$!s[3!wn+g!wn~!wn`d!wy4!wn,e!wnXe!wn+e!wn+e!wn/e!wn/:2Q9[!wn':2!v}&LQ9!#@|$!ws;h!ws&g!|'1>Q:!s=-!#4O&ef0O1Q:1Q9iQ!#nm'3Q:0!#ne%32!#ne23!#ne':0!#ne%!#n`$!#AO&U!sM$2!+t<&<!sj$dO3S:3Q:0O3Q4|Q1=Q:0Q1=!u45j!u4&i!z%%:4!u7+@f!s?-O3i2N1b!yx$Nf1Q33f0O6!su5i!su&!+$B1?!#9X%!+$E&g03VQ!#:G=k!sm&j!#:G8j!#:GHh!#:G9g!#:GEiO1O1S:5!#:G9g!#:G9h!#:G<m!#:GLf@Q6c!v4&!wX/!uu&i!uu-!+Zo3@O4S:!v+-1Tf@Q!+Za'!s>37O2!uH9!sE%9!sE+f!sE7;O2Q3=!s>5@!s]$!vk,!&+#$:7!sj7C!t1AF!to2!vy/1TfB!#RJ,l!w#CS:8O2f0Q6cQ:6Q:8g03Vk!v]1!yt$f@Q3Np+01bf8Q5XO9g03X=S:9!te+1[Q3HeS::O2S:;!#6]/j!#6]~!#6]^g!s1,f!sE&:7!#6QSh!#6Q'h!#6Q'h!#6Q-h!#6Q,g03X[S:<Q9\Q::!wK$1Q1^f<Q::O!&fY$=Q1^O2!'dQ%=Q:;!ze%!w2+AQ1a!w2%=O2S:>!w20k!w2~!w2`h!w=4Q:5!w2Ti!w2+i!w2+i!w2/i!#CA-!w,&=!w,'!#4>&f=Q:=!w4,!#4U'2S:?!w>,>!#4o/!wE+BQ1c!wE%@O2S:A!wE0l!wE~!wE`i!wP4!#4:+j!#?0Wj!wQ+j!wQ+j!wQ/j!wQ6@!wQ4>Q:@O1Q!w?/A!w?9C!+ix3!,32&!&op&dO3S:B!wc%CO2S:D!wc0m!wc~!wc`j!wn4!wc,k!wcXk!wc+k!wc+k!wc/k!wc6C!wc&3=f?Q:C!|/+3=!#4=-D!#:~$!w]+D!w]&3?!wX,3?!wS&E!wS%FO2S:G!wS0n!wS~!wS`k!w^4!wS,!'dH$:H!wVTl!wV+l!wV+l!wV/l!wV6F!|;+Q:HO1S:If@Q:F!w^+:I!w^/GQ:I!w^/E!w^'B!w^-B!w^&J!w^%KO2S:L!w^0o!w^~!w^`l!wi4!w^,m!|3Xm!w[+m!w[+m!w[/m!w[6K!#4p/kO1fAQ:K!#9C1kO1!wa/L!s=-!wh-F!wh'E!wh-E!wh&M!wh%NO2S:O!wh/20!wh~!wh`m!ws4!wh,n!whXn!wh+n!wh+n!wh/n!wh6N!wh0mO1fBQ:N!wh2m!wh1O!s=-3Q!&ha,fG!#JH9G!#JH-nO1O3S:P!sH3!#JK+!';N$:Q!sH3!#JN&S:R!sA3!#JQ2!,+3%O3S:S!sR3C!t73T!sH3F!t{3U!#JW2I!#JW+23!#JW4S:VO2S:WO2S:XO2S:YO2S:ZO2S:[O2f6Q6cQ:PQ:[f5!s1$QQ:Zf4!s1$RQ:Yf!vu$:SQ:Xf2!s1$TQ:Wf1!s1$UQ:V!#oD$3PfAf1g03Y`f1Q3NQ3NQ5Xf0O5O2i2O2HrpB012O!s+$0!%BK0i2P3A1!&$k$Pi2Q3A1!&w`$Qi2R3A1!&{W$Ri2S2A!s?%Si2T3A1!$f]$Ti2U2A!s2%Ui2V3A27!s3$V!t,'W3Hms!s9$W!#Vo$i2X4__rc!s4$X!tb$Wi2Y4Hinv!s4$Y!'HD$n211100001012!s/$0!#]1$Mi2Z3Hf!uK%Z!sSE[2H!,#@$[!sRC!#S=%!sL&0!sL-122000i2\1e!u-$\i2]4Hsok!s4$]i2^3Hfb!s3$^i2_3Hv!s3%_i2`5Hpin!uy%`i2a4Hsc!vt%ai2b3Hs!v$%b!#k:@Q!#Wq%P!#Wq8P!#WqH!+|>6p+01!+|A=6!+'C2D!sZ3!s>&G!t20!#Wb7!+|AOei2c3C4!'U/$!vB%ci2d3Z9!$nm$di2e3Z5!s3%e!sF'f2_H!sh$fi2g2H!'lD$g!xg?!zR%h3KIL!s3$hi2i3Kh!'?L$ii2j3Kw!s3%j!y0+0!z&;k3Kw!zW%k!sSEl3Ki!'R;$l!sSEm3Khl!s3$m!sSEn3Kp!sS%n!sSEo3Kw!sS%o!{a7!sS'!vF%p3P26!sS$pi2q3P2!'oC$q!w$+!t5<r3P2!%th$r!}jEs3P2!%uK$s!tb?!sS%t3P2!yM%t!sSEu3P2!$U/$u!sSEv3P2!s3%v!u&Ew2P!tT%w!t#Ex2P!$vg$x!sR=i2y3HL'!w@$y!+FH=!,?r$<Q2~!#f;+2~O2dO3Q1=efJ!#392:!s>/!#3:-!#:u'0Q1[!#=W60Q!,]2&HO1!sB5!,\f%G!sB6:B!#`s60Q:E!#=H,fIO!$+[3!sL%J!t$>M!t`/!$U0/Q!,9~$:B!s/'E!s/'J!s/'MQ!,:4+!$UF%!#4d-fM!#4aQz4Lil!|<%zi2{4Lai!s4%{i2|4Ln!s4&|i2}3Lh!#8d$}i2~3Lw!s3%~i303LINpB2130i315Lstrm!s5$1i323LHD!s3$2i333LPV!s3$3i342LW!s2$4i352LS!s2$5i363Lsp!s3$6i374HdstpB0137i384Hlen!s4$8i393H19!s3$9i3:2H!s2%:i3;3H!$~[$3;i3<3Had!s3$<i3=2HL!s2$=i3>2HK!s2$>i3?3HRI!s3$?i3@6Hwra!&f$$3@i3A3!tQ'Ai3B3!tP'Bi3C1s!s1$C!vo$Ai3D4reg!s:%Do").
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
  ltac2:(KReplay.run1z (kr_t_FillWin6Bp ()) [] "#,e}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng00S6S1BQ1Bg00bWS1C!s1$1M_S1Dp,2dsO1g00?WS1E!tV/FO3g005OS1Gp,3memp,1Sp,2spp,1pp,2zp!sd$p,2rap,5regs0p,3ROMf4f3O;g00:lS1H!sL$f4O2g00<9S1I!so-2dsf7O4g00@5S1Jg00@PS1Kg00BPS1Lg03[mS1Mg00TnS1Nf6!tj%O!ss$E[S1PQ1Og00@lS1QQ1FQ1EQ!vL%RO2S1SO2O2Q1C!vN$1O8S1Tf9g01P:S1UQ15!sU$1!s%$2!s+$!ur&VO1S1W!s2%Xg01P]S1Yg03UnS1Z!s^$XO2dO3S1[O2g01Q9S1\g00MES1]p,1p!sa%^O3!tK%Q1Tf:Q!tA0!xU$_O1S1`Q1YQ!s}&`!s}&aO2Q1\f7O1!si/;!si1_!t4%b!sf-b!sf&c!sf0JQ1KQ1Lf9O2S1dQ1Kf9Q!x[&!s%>;!t,%eO1S1fO1!s$'S1gO1S1hO1S1iO1S1j!w'%JQ1dQ1Pf9Q!wP,1!s%1!v|&kO1S1l!s2%mO1S1nO2S1oO2!xD$=Gg00>OS1p!tr11!s+1!s%2!sJ%!w~$qO1S1r!u#,O1S1s!s5/!s9%t!t,7!s/%sO1S1u!sW3v!t^:!sO4w!sO1rO1S1xO1S1y!sF%z!|^B3HFWO<!w}'z!sJ$O2S1{Q1K!s3$Q1oO2S1|!vN$AIQ1pQ1tQ1vQ1wQ!t+RLp,1SO2S1}Q!},%nS1~p,1Sg00CKS20O2Q!wa+DT!t9\PQ1Lg00F7S21!|/&2S22!tR$~Q!s:'g00G@S23Q1Fg0083S24!#4P%O2S25!tZ&S26!t]$G]!up`g00HeS27!t],8!t]'!s:&Q!tA+!t>$Il!t>cK4S29!t>,:!t>'!s:&Q!up'9NS2;!up-<!tU/L;!tU`Q!#4P'2S2=!tP&!s:'g00NLS2>!t>/OU!umcP]S2?!sI$!tD%@!x~$~Q!s;+g00QcS2A!#:C$STS2BQ1N!uw'1S2CO2S2D!xn+E!tg$VGQ!y6+Q!vN+!s,$g00W_!u,WS2FO4!u2'EQ1fO1S2!t6-O2S2HQ1K!tH-1EQ1hO1S2IO2S2J!ti$Xg!ti<Q!t023!sH/O2S2K!t,$!s8'Q1jO2S2L!s}$Z?!s}C!w8&[V!v^1M!se$]2!tdILg00^I!sh1NO2Q1PQ2N!#8,,:O1S2OO2S2PO2S2Q!t3$_f!trF~Q2MQ!sz$2DO2fBQ!#>T3J!t]&!#;B&K!#;B,8O1S2RQ1YO3S2SO2Q1\p,1S!#;3'!sZ4F!sR&T!sR$g00n@S2U!#6J%!#;O1kO1S2V!uk%!#>A$2XO2S2YO1S2Z!t0;!sk+4O1S2[!s^%\!tE&]!tE$Q!#6W$!sR-1!#:t0!s8+!sj$^O1S2_O1S2`O!#:[22aO2O1S2b!t]>1Q!tU'c!tU&d!tU%!{2,1S2e!uG@2^!sL%f!sh&g!u?&!#=q$!#=e$2!{b$i!sn=!u;%j!si&k!si&FO1S2l!tL>rO1S2m!s\&n!tG0!vG%!z<$o!v0'pO1S2q!v-@1q!sQ%r!s{&s!w]'!v1,g01R>!t/&!t&,t!w4%u!#Bj-!xh2WO1S2vO1S2w!t+&x!u%,!vG&yO3O2!s$/g01R\S2zQ1>!s%$Jg01S6S2{Q1pg01T:S2|p,2fxfM!t<$<!zk42!ya7!s%$2VO1S2}!yM1~O!y^130!t{%31fLg01U<S32O5Q!tD'0!tD=!zy52Q!t<1!t933!t9&4fLQ32O5!wq&!~V30O4S35!x400!w1'X!si&6O2Q1^O3S37!sO9`!sO&8O2S39Q1\fJ!~{4!sS+b!sS&:O2S3;Q1\fI!sS=!#7W%!sX%<!xQ,2!v'-!wF%!w24=O1S3>O3S3?!t&;2[O1S3@!t,&AO2S3B!t0$MQ1NfK!sr&!ti<2^O1S3C!se&DO2S3E!uFEqO1S3!#5x%3GO2S3H!vP-6Q15O1S3IQ1Cg01VHS3Jg01XNS3Kf0g01YVS3LQ3IQ3<Q!s/&A!s/'D!s/'Gg01Z6S3MQ3IO1S3NO3!s$%S3O!{n$ZVS3PO3S3Q!ts,2f1O2S3RQ1TfOf1O2O3!#R7$i201rpB1120!|_1O2O2i211RpB0121O2f0!su,MQ!#8z>NQ2TO2Q!#803NQ2]O2Q!#6i3NQ2dO2Q!#6?3NQ2gO2Q!#5g3NQ2kO2Q!#5I3NQ2nO2Q!#4i3NQ2sO2Q!#3{0NQ2xO2Q!#3P4!sa0O!uA:O!uA:O!uA:O!uA:O!uA:O!uA:O!uA7O!uA9Q!#5d,Q2{Q1p!#4<'QQ31fPQ!#4P134!s:&!tC%!#3A$!~v/!~^%N!x_1!~F%M!s;'!}H/!}$/O!}$5!|`%M!s;2H!t2,3IQ!{'+!zz%S!zz/!zu;!zp7Q!x7:R!x7:R!x7:R!x7:R!x7:R!x7:R!x77R!x7:!s_/S!u#:S!u#:S!u#:S!u#:S!u#:S!u#7S!u#7!z6>UQ31fT!z66T!z6FR!z67Q!z6CS!z6;Q!z67R!z6:W!z6[U!wu:V!wu:V!wu:V!wu:V!wu:V!wu7V!wu8!s]/W!te:W!te:W!te:W!te:W!te7W!te5!yZ>YQ31fX!yZ6X!yZFV!yZ7U!yZCW!yZ;U!yZ7V!yZ:[!yZ[Y!w[:Z!w[:Z!w[:Z!w[:Z!w[7Z!w[6!s[/[!tK:[!tK:[!tK:[!tK7[!tK3!x~>]Q31f\!x~6\!x~FZ!x~7Y!x~C[!x~;Y!x~7Z!x~:_!x~[]!wA:^!wA:^!wA:^!wA7^!wA4!sY/_!t1:_!t1:_!t17_!t11!xJ>aQ31f`!xJ6`!xJF^!xJ7]!xJC_!xJ;]!xJ7^!xJ:c!xJ[a!w#:b!w#:b!w#7b!w#2!sW/c!so:c!so7c!so/!wn>eQ31fd!wn6d!wnFb!wn7a!wnCc!wn;a!wn7b!wn:g!wn[e!ve:f!ve7f!ve0!sU/g!sU7g!sU,!w:>iQ31fh!w:6h!w:Ff!w:7e!w:Cg!w:;e!w:7f!w::k!w:[i!vK7j!vK,fdQ!#{i&i!w-,BQ!#j'&dHS3SfjO1O2Q25!u#,!sH,j2S3T!sH'!#`j'!sO511KS3U!sO';!sO2g03]GS3VQ2BQ1N!sL$1Q2C!sn/1DfjO1Q!#~t'!t204!sB$!tN0!s?%;!s?%!t>,!vN,!y?>nQ31fm!y?6m!y?Fk!y?7j!y?Cl!y?;j!y?7k!y?:p!y?V!wi&Q3S!tS$!xW8Q3Tfm!xRBQ3U!sJ'!xM3Q!xH+m!xH9m!xH>m!xH;m!xH<!u35n!u3Fn!u3Cn!u39n!u3>n!u3;n!u39!zS>rQ31fq!zS6q!zSFo!zS7n!zSCp!zS;n!zS7o!zS:t!zS_T!tS$!x%Cq!x%Cq!x%9q!x%>q!x%;q!x%:!te5r!teCr!te9r!te>r!te;r!te7!yf>vQ31fu!yf6u!yfFs!yf7r!yfCt!yf;r!yf7s!yf:x!yf_U!tS$!w[@u!w[9u!w[>u!w[;u!w[8!t?2v!t?9v!t?>v!t?;v!t?5!xr>zQ31fy!xr6y!xrFw!xr7v!xrCx!xr;v!xr7w!xr:|!xrU!w5+x!w59y!w5>y!w5;y!w56!s{/z!s{>z!s{;z!s{3!x0>~Q31f}!x06}!x0F{!x07z!x0C|!x0;z!x07{!x09p+01A!~#X1Df|!vt>}!vt;}!vt4!s]/~!s];~!s]1!wQ=p+01CQ31p+01B!wW5!s=,!wZ@p+01@!w]7~!w]B!vo$!w`;~!w`6!t8,!wc8E!#6dX4!tV&!vk8!uz$!vn1g03^Vg03_3Q!sA$!#7P&O1!}d%!vt$O1O1S3WQ2Cf9O6!su'!#7w$WO2Q2DO3!uE$Q!$IeT!ub$p+01DO;!$%;$[6S3X!$6}-p+01F!sx%!ss'+01EO9!sV%\<S3Y!$#'&!t,-+01!$4E$g01]HS3Z!s8$Q!$1q'zO2S3[Q1z!xF&Z!t6+Q20!s:0!$?I'!#Hj'!s?+7!s?;!$=+'<!s?1!$;s&Q2>!s?$g01^MS3\g01_U!vU3dsO4S3]!vr&!uG$!y]%=g01``S3^!wS$A!sG%f0O1g01a9S3_Q1@O1S3`O3O1S3aQ!sP++01Hf1O1Q!sB%!#|B&21x!y{$2!w\,FO1!z05!}6AI!}6&H!}69H!}6IF!}66!x`%!}9EG!}9:!sf0!}<2F!}<=K!}<R!zw5H!zw4G!zw$Q!zr;I!$:Z$!yF%IQ!z`4I!z`6I!z`;I!z`;I!z`;I!z`4Q3\Q!zB/I!zB'Q!yn2K!yn4!yi3I!yi7g03`C!vU3J!vU++01Ig01bdS3bg01c?S3c!sTAO8!|f%dKS3dQ!s;%J!sD,!~q&eWS3e!sD<faS3f!sD<gkS3g!sD'!vO+!#5>%1S!zJ&IO1O6g01i7S3h!sr,2zp!sG-4!u}'f1O3O9g01jAS3i!t',!$>6+xO1S3jO2S3kg01kDS3lQ!s%'g01kcS3m!#7Q$nO1S3oO1S3pQ1D!t9'5g03aL!t$&K!u,<JO1Q3bQ!uW+!sP@O6S3qQ!uU+K!uU/JO1O4S3rg01nLS3sQ!vp+K!vp'JO4S3t!y{$qQ3rO2S3uQ3sQ!w`+!sP1v!sP$tQ3uO2S3w!sP$d!sP8x!sP$vQ3wO2S3y!sP$!yM4K!yM/J!yM$Q3xQ3yO2!ux$X!sW=!~''J!~'AK!~'/K!~'5K!~'6K!~';K!~';K!~';K!~'DK!~';M!~'DK!~'7p!#:C$!s$-7Q!{4+!$P</Q1EQ2WO1S3zO2S3{Q!{4-Q3pO1S3|O1S3}O1S3~O1S40p,1S!{+$bV!sx&L!zZ<K!{+2!sP@O6S41!{+,L!{+/K!{+$42Q!{#/L!yL'KO4S4!va$41Q42O2S44!{#0!sP15!sP$3Q44O2S46!{#0!sP17!sP$5Q46O2S48!{#9L!{#/K!{#%47Q48!{#;L!{#4K!{#AL!{#/L!{#5L!{#6L!{#;L!{#;L!{#;L!{#DL!{#;N!{#DL!{#;G!{#;L!{#31yO1S49O2S4:Q40!#?n+!$BM$5g01lBS4;!#MO$!tC&Q1B!sy,NQ3kQ3pf0O5i231zpB0123f2!#Mw+f>O6!sV,M!sV%!#N>,5Q!t-+!s8%!t-0O!t-,!t%&0Q1Fp+01J!s}/!tU&Q1FO5g02BAS4<g02BbS4=g02CkS4>!sx'g02E2S4?p+01Pg02F7S4@!tC$LQ1B!y#$!s0$Q2Y!s/'!x~'!s5&7!s519!s50!v~+!sD&!$[-&!s6'!#LG&!s6';!s611L!tV&!vK%!s1'!s<&!wh,NO1O1S4AQ3MQ1BO1!xb0!s$0g02FTS4B!s0$G\S4CQ3S!si&Q3U!s0+T!s0'!#MP'!t2$O4g02HbS4DO4S4EO3S4Fg02IgS4Gg02K0S4H!#5S0!s%m40O1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fQ3zQ40Q4HQ!sP%gO4S4hQ3LQ4=Q4GQ4gQ3jQ3pg02PFS4i!$UI$4jO4S4k!sM%g02L9g02>XS4lg02MBQ4jQ!sI%m!sp-fQ49!t:&!vA9!t`$nO1S4oO1S4!$q5$4qO1S4rO1S4sO1S4tO4S4uQ3MQ4=O1O3S4vO3S4wO3S4xg02TMS4y!}%,{Q!#:L$p,1Sf3g02QOS4z!|+'1B!#SJ$!sD$0O3!}O%g020;S4{Q1FQ1nO2S4|!$iq$Q1FO2S4}!$eY&nO2!s?'oO2!#52$S4~!s/&50!sN'FO2S51g020cS52g021?S53!t,%f1!tE$000i242Ha!tQ$4S54Q51Q52!si'!t-+pB1!sF$5Q!to%2OO2S56Q!td+2O!td+2P!td+57!s/'8!t#&!tO%2O!tO,!tI'9!tI0!sk,!tI':!tI&1RO2S5;!tI,1R!v/,S!tI,<!s/'=!tI01R!tI5>!ul1S!tI3?f1g021cS5@g022=g022c!w&'O2Q4}eS5AO1S5BQ5<f4Q!s3%CQ57f7!s3&DQ4~Q1BQ3Mg023DS5EO1g0240S5FQ!s3'PS5GQ1Bf1O2S5Hg024nS5IQ1B!sE$8^S5Jg0260S5K!s;'6[S5Lg027:S5MQ5Mg027ZS5Ng029BS5OQ1Bg02;7S5P!z7$3O2S5Qg02UXS5RQ5QO4g02;ZS5SO7g02=DQ!t'&Q5NO2S5Tg02=ff0f2Q5@Q3JQ4lO2S5UQ1CQ3Jg02?8f0f!u}$lO3dg02?d!#7/$f1O3O4S5Vi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!we$8S5W!|@+f0!|>%1!s>$Xf!#DA$1i297__arith!sh$9i2:7__sat33!s7$:i2;!s7&1!s7$;i2<!s7%29!s7$<i2=!s7&8!s7$=!s='>!s_&0!s7$>!se'?!s=&2!s7$?!t5%g02@\S5Y!~E%Q!{Q$3Q2Rg02V?S5Z!#77$5[O2S5\O2S5]O2g02V_S5^!sZ$5]g02WBS5_Q1JQ1}Q1P!s>&O2S5`!#dd%!s=+!t1-Q2!{~$aO2S5bO2S5c!t%$WmS5dQ1}Q5`!s+$cg02XVS5e!sl$}Q5@p-0Q1}O2O3g02Y<S5f!w5$B!|a$Bf!|3%!|o%!%+7$2YaQ1Pf1f0O2O1i2@1y!sJ$@!sP%S5g!#5Q&Q5@!#5=%O2Q5]Q5bg02Z?S5h!t1'!s%/Q!t=0!s19Q!sS&!t#$g02ZeS5i!tg+[HS5jQ1Q!tj&4O2i2A1m!sc$Ai2B1n!s1$BS5k!~i$F!sn%!#6%%lQ5\Q5aQ!tl823!tlE!sJ$!tl+Q!tg'Q5jQ23!tb,!t]%!tX'm!x&%!sZ&!x3%nQ5[!yL%[lS5og02\QS5p!t\,5ZQ5Z!tT:5p!tN'Zf0O1!t>&2S5qQ40!t8$nO<OBOBS5rO<O6Q4|Q50Q54Q55Q56Q58Q59Q5:Q5;Q5=Q5>Q5?!#6y%!yt%s!#6y+5a!#6y'5b!#6y+t!s/'u!#6y/5a!#6y4v!#6y/!sk,!#6y&wQ5BQ5tQ5CQ5<Q5DQ57f:!#6Q%x!#6Q'Q5EO1Q!#6G%Q5HQ!#63+5LS5y!#5%+LQ5M!s%$Ng028:S5z!sB7Q5J!s=9!#6M%9mS5{!wR$LO2S5|g02:PS5}Q5QO4Q5SO7S5~!skC]0S60!wo$QQ!st&E!$jG3!$md$!$q|461O2O3Q5}g02<aS62!so$!sl%FO2S63Q10Q1mO1O3S64!td'65O7Q3_Q5MO1Q!ur;!u0AQ5Qg02<:S66Q!tE%63Q1<O3S67!t5+8O7S69O8Q5TQ5V!#8F$!#8:$!#81$!xm$8!t|$!%3#&0O2S6!%$d%f0Q61O!$}H%6;!#5M%!sM$1O2S6<Q1Pf1Q!%6b$S6=!yJ-8!#8c$p+01MO2!#8]&C!#7T%!tS%C!#7T$!#7q$!#86$!#8B-!#87-!#8+-i2D!sm&4!s7$D!ss%O4O3O6O8Q2zQ5F!#k@$6>Q6>Q!#h:%?Q6>O1S6?g02QmS6@!#DW%PQ1\Q1~g02]SS6AQ!#Mi$QQ!#Md~!#Md]NQ!#Mo2!#Md+O!zS%B!#MdDQ4BO3Q!#MZ'O!#MZ'O!#MZ'O!#MZ-!$du$4Q4DO4S6CQ4fO2S6DQ3zO2O1Q40O4g02RnQ6>!yY%EO!#uH%g02SPS6Ff0O1Q6AQ6CQ4gO2S6GO3O2i2E2bs!zF$EO2eQ!#R>+Q4EQ4hO4eQ4<Q4=Q4FQ4kQ4wQ!#IX-!#S4%Q1Ff0Q4z!}-%!s+$!#{l$F!#IO+!#6_G5BQ5<Q5CQ57Q!#DZ$!#5+1g02c[S6H!}L&!#56$!}_A63Q5RQ63!}L&!}B;!u%+Q1FO3f!#@v$9!|1YQ5Y!so$!#?~,5Z!#`]$6IO2S6JO2S6KO2Q5^Q1FQ6KQ!#@y$51Q1P!s8%O2S6L!~Q%!s<+!sw/1E!%@P$6MO2S6NO2S6OO2S6PO2Q5dQ51Q6L!s+$PQ5eQ51!s%$@p-0Q5!#63%!#@p;5g!#>V&lQ6KQ6OQ!#@9^!#?L+lQ6JQ6N!#?A_!#>h+nQ6IQ6MQ5oQ!#>SKqQ3p!sZ$@Q1BQ6MO2!#>C$!#>@?!#>4$6NO2!#>1+6N!#>1'6O!#>1'6Q!s/%!#>-/6N!#>-2!#>'/!se,!#>'$!{v96Q!#>4$Q!#>,$!#>&2!{w4!#=fTQ5|Q5}!|6/!|cB!#;?/0Q1:O1O!sc'!|u?!{6-2PO2O2!|z0!#:3Y!s+$!#:$5!#9x-6?Q!#9k2Q6GQ3jO2O1Q3pO4Q!#65+Q!#600jO2O3!#Ds%!#6#6k!#6#0mQ4vQ5l!sq'A!sJ$jO2S6RQ6RO3!sf4m!sf1!#YZ'!#6l-!#e3$4AQ4Af2!#6l%4A!{]$!t5%B!#6lc5WQ5Xf!#f@,X!#:p$SO1!wj-!#5fW4AQ5]!#5H$!s1$!#5H%!{k%4AO2S6TQ1P!sN'S6U!#5S$!s<,bO2S6V!#55$6TQ6U!s+$VQ5e!s/$T!#55%6T!#55D!vc$!~d&4A!#NU&Q!#J%M5sQ5uQ5vQ!#Hj6Q!#HcEQ!#H^8Q69!#Ep'!#DiK6:Q1Pf0Q1SO2S6WO2Q!#D;2!x@,!%:0$6Xp+01T!#DI&!|G%!xKY!s+$!}1WDQ49!#@L'!}1=t!}1BuO4eg02eA!|K%O2O6!s$%g02ebS6Y!sT/!#d@%hQ4xO3O4S6ZeQ6Zg02fj!s?$!t%'PQ6CO3!sU'u!s/'!#e%'k!sp,!#d<'!s$%S6[f!uF$Y!sq-Q6[O4S6\eQ6\g02h9S6]!uc$=!$01%RQ2!x&$^!%0'9!sJ&TO2S6_Q2ZO3S6`!sG6!|H$aQ2bO3S6b!sG6dO2S6cQ2eO3S6d!sG6gO2S6eQ2iO3S6f!sG6kO2S6gQ2lO3S6h!sG6nO2S6iQ2qO3S6j!sG6sO2S6kQ2uO3S6l!sG6xO2S6mQ2yO3S6n!sG536O2S6o!%9x$6p!sG68O2S6q!$4I%O!#Oe$r!sN6:O2S6s!sN&N!sN%tQ52O2S6uO2S6vO2S6wO2S6!tc$yO2S6zO2S6{O2S6|O2S6}O2S6~O2fsQ6]Q6`Q6~fo!s1$bQ6}fk!s1$dQ6|fg!s1$fQ6{fc!s1$hQ6zf_!s1$jQ6yf[!s1$lQ6xfW!s1$nQ6wfV!s1$pQ6vp+01H!s4$rQ6up+01G!s4$tQ5!$#[$Q1YO4!s$9!ut,!y|$Q!#N%'R!#N%~!#N%^OQ!#N42!#4u+PO1O1!#M~SP!#M~'P!#M~'P!#M~-P!#M~-70Q4gO2!}B16_!v[&7!#qp$aO1S71!sL4a!sL+g02hTS72Q4gQ4iQ2aO1O2S73!sY4c!t#1oO1S74!sL4e!sL-iQ2hO1S75!sL4g!sL-j!sD4i!sj1pO1S76!sL4k!sL,72Q74!sR$t!u4%7!sT4m!sz0!%HB+78!sQ4o!sQ-f!sD4q!u}1qO1S79!sL4s!sL1rO1S7:!sL&5!$$^3!s$'S7;eQ7;eg02i]Q70!~d&Lg02jfS7<!#S6$kFS7=O2S7>g02lOS7?Q1BQ7=Q2RQ4gO4Q3LQ7>Q!s=+1FQ71!s=52\Q73!s=6cQ74!s=6fQ75!s=6!#wt$!s=4mQ76!s=6rQ77!s=6wQ78!u-6XQ4f!s=6`Q79!s=6bQ7:O4Q3MQ7>!}&=S7@O3S7AeQ7AQ6]!wy$!#kp+!%iiC!s%~!s%7i!#b12!s$qS7BO1S7CO2S7D!#`N%!#Fr&2YO2S7EQ1PQ2YQ!sJ%FO2S7G!sM1!%f'+7H!sS$!#74&!sY%IO2S7!sV%JQ28!sH$7!sH0KO2S7L!sH':!sH$9!sH0MO2S7N!sH'=Q1P!#7m+!sH%OO2S7P!sH'@!sj$!#8$'!sI%QO2S7R!u21!$SE'2S7S!s[$!#8M'!%Ug%g!vE%TO2S7UO2S7V!sh1;!sh-W!sh$;!sh2h!sh%XO2S7!vq$Z!sh/!#7{$2S7[Q1P!s3$Q!sQ%\O2S7]!sQ3!u^$^!sQ&O!uP&_O2S7`!tf0!#9~'Q!tL%aO2S7bQ1PQ7a!{L&7B!sA%cO2S7dO2S7e!#??$7fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7oO2!|U$}Q7D!#O<Xp-0Q!#KQW!#j8;g02d]S7p!sE7f3O6S7qO7S7r!#k&+~!#L8Bi2F4__p!#{4$FS7s!u+&1JQ6:f!xm$tQ6<!#LD-!s+$FS7uf!$'s$!$IZ$!#jP+7v!#iy+3!#LV,!#QuT!w=~!w=M7qQ65O7S7w!vu,!#n_@Q66!#os%!{-%x!#nW&7y!wUC!wM%!wJ+f1Q6;O2S7z!#n1$!sv%{!wT5f0Q1}!w=jO4Q6]Q7GQ7o!s/$EQ7F!{h~!{hO!w>@!#t,$zO2Q!#ua-Q7q!#s{-!#_pCg02loQ!#un-2XO2S7|O3S7}!#_N&!x5Q!|5$zf0O2f!|4$!#6a$Uf1!t&&~!#bi/!xA-|!$FV$+01N!|Y~!|Y~!|Y4!|IC5}Q!#x~'!w~K7}Q66Q!|u+!|rU1Kf0!%xD%Q1PQ7~!|w$!wY9{!wYk!|u&JQ7n!s/$HQ7I!|u~!|ul|Q66!|m<~!|$TP!#|l%!|$$!#9_6f0Q26!#B\'p!$ML$!w?_!w'\!u+'BQ3LQ5Eg02_IS80g02`5S81!#L3$mR!s-%n!$LE$FO2g02ahS82!s_$nO2S83O3Q!sV$Q!s<&lQ3!%4l$!s6&mO2O3S84O3g02bQS85O2!xN'O3S86!#w>-=S87!sr$!s+$!#nQ%f2!s6&!$=%$2O2S88f2!sE'O4O4S89f!#o%'O4!#7:|2GO2S8:Q5}Q!$=]$2[O2S8;!yY+!#@_84O6S8<!yt/!#3sP!s|95O6S8=!#ptA!$/?%g02ndS8>!s:$3Q8;O3O3!#4Q:7yO8!#BLDG4__x!#e'$G!{r%i2H4__p!s:%HS8?!z$0!#93$2Gf1O2f!$~_$f!&#/%f!&/\%f2!#4g$!#4n&f2!#4m,S8@!|a4G!|g%!s+$HS8Af0Q22Q2J!#JD,!|}/G!}&%6!}&_!#5C%LQ7mQ6]Q28Q7K!#p:Y!#5@X!$$8B!#>p-!#4|LS8!wk%K!$&Q$!#4o2S8Cf0!#O}'p,3PV2!#li/!#4j~!#4j,Q8?Q!xU%8!xU27!xU2K!xUhNQ7l!xU$:Q7M!u%[BQ!v\%9!v\+HD!v\~!v\=!}F0!#6y+!#6n11Q89!#6C~!#`h&2S8D!#6H,^O2S8E!zx'!#6,]!#5jJQ!#5e+E!#5eb!#5]-!#5U$!#5R5!uo&!#5W'!#5#Bf0Q2:Q2!#Wj,!yZ,+0!$at'!y^_!{M&PQ7k!{M$=Q7O!{MZ7sQ!#SO+!$gV,X!#ST&8!%&T+p!$z^$!u0_!#I~~!#I~l!z&+7|!yw4S8G!yz0!#IbT!$C$$!w$+O2S8HQ!#S[92=!wDo!yN&RQ7j!yN$@Q7Q!yNb2E!#aG+p+01H!#GB~!#GBG!#GH,Q80!#Ff0pO2!s71o!s7,3Q84!#sC%!#Fm0!#6o1!s+5!#Fa$4O2f4!#FM+!s22!#7S04Q88O4O4f1!s?5!s62!t'%3O2!#wt%!#?O_!{>%!$W2$lO2S8I!s4'9O2S8J!{T%!#8%%VO2S8K!#?{3!#O1o5}Q8J!#HVA6O6!tNF!t7FI!uBa!tm:7O6!#:XJKO!$;E$!#:M;!#:QJi2I4__x!$7[$Ii2J4__x4!s4$J!#:m<!#DZ'~f2f3!#[S&!$P%&4O2S8Lf5O2Q8LQ1Jf8Q1PQ1~f3f4!#IU/4!#WD0!s+5!#;]0I!s+$J!#;i2@Q2QQ2NQ2MQ2D!#3J0Cp+0!$x>$E!#3Y$:!#3Y^!#5K%VQ7i!s/$SQ7U!#X6~!#X6i!#Qf%!#X6kKQ2G!#X6C!#Hj,p!$}a$!w@_!#a'~!#a'r!#V$%IO2O!#a3P!#k5/T!se,!#a;X!tO$2!#k3%T!#a:92H!wmp!|/&ZQ7h!s/$WQ7Y!|/~!|/lD!|/s!#I`&!|4C!#IQ,p!%6p$!wE_!|4~!|4z1j!|4aX!|4RS8M!|74!&nz&!|7$X!|77S8Nf0Q2K!wsp!|:&]Q7g!s/$[Q7\!#N8cp+01Z!uH$!s0$p+01P!yj~!yj<Q8MQ!vS$!$%M'Z!tam!vX&`Q7f!s/$^Q7_!vXcPp+01Y!%&G$+01Yp+01O!}D~!}D~!}DT!#Dv=!#9pSP!#t,+!#}s:!y$'Y!w1m!y$&eQ52!s/$bQ7d!y$dQ6XQ1SO2Q!$Q`&!$+0~!$+0~!$+018!#6hWc!#?v]6W!#6^'c!#z':!$bh$X!w5kO4!$KNB!#Ks%g02oGS8O!$KP%S!$KP~!$KP^PQ!$K[2Q7aQ!$KDRQ!$KD'Q!$KD'Q!$KD-QO1!$KD+8PQ4`O2S8Q!$#4$8QQ7CO2!$?+18OQ8PQ4aO2S8!%7h%8R!sO>bO2S8S!sO&S!sO>cO2S8T!sO&T!sO>dO2S8U!sO&U!sO>eO2S8V!sO&V!sO>nO2S8!zt%Q8W!sO>oO2S8X!sO&X!#I,$!sO8pO2S8Y!sO&Y!#@H$!sO8qO2S8Z!sO&Z!sO>rO2S8[!sO&[!tr>sO2S8\!sO&\!~%%2!$Ki>8]eQ8]eg030LQ8!z8$7<!$oI$O2S8^Q7?!$oW%4`Q7CO4S8_Q3LQ!s@0a!s@&`!s@4b!s@&a!s@4c!s@&b!s@4d!s@&c!s@4e!s@&d!s@4n!s@&e!s@4oQ7TO4S8f!s@4pQ7XO4S8g!s@4q!s@&h!s@4r!t6&i!s@4sQ7cO4S8jQ3MQ8^O1S8k!}`;S8lO2S8meQ8mQ6]Q!#Jj+L!}v,S!}v+S!}v+S!}v/SO1O1S8nQ3mf0O6S8o!xf&oQ1EQ1eO1S8pO2O2pB1122S8q!t4$!t:O8n!$'l&!t0%r!t0&r!#Gp%!t$'s!t$Xn!s{%t!s{&t!s{2u!s{Xo!s{%v!s{&vQ!uz1w!$G<$8xO2S8yO2Q1Bg031VS8z!t',f0!$g$%2!tN/g032oS8{!sN1S8|!t9&|!t90eQ8qeQ6]Q8sQ8y!t5%4BS8}!u0,!t5<5[S8~!sN1S90!t5%90!vE0eQ8s!t5%uQ8xQ1BQ8}!v0,!t09Q8~!sI1S91!t'&1!t'3u!t'%wQ5!si$8zQ8n!s|;{!sB&S9!#M{$Q92!v13we!#=B,!xN2g036nS93!#=5%U!#=5~!#=5^R!s1,Q!sE'M!}J/!#=AS!{6=!#=5&94!~D%3S95!vz&5!vz0!|:393Q94!}s-3S96!s_&6!xR0!s_:n!sZ%7!sZ&7!sZGo!sZ%8!sZ&8!to1!#9{+S99eQ99eg0384!x\&T!x\~!x\`Q!s1,P!x\3R!x\XR!x\+R!x\+R!#8#-R!#Bw,Q!#9^13mQ8p!s=6!xW%Q1j!sB6n!s=9o!sp%!#:E,2S9:eQ9:Q6]g039>S9;!$s]%TQ94Q7?g03:GS9<Q3Jg03;NS9=Q!%[`$!$_R'2vO1S9>O1O1S9?O3S9@Q3PO4S9AO4S9!yL$!s}3Q!sx$Q9=!%\3%1EQ9>O1S9CO3S9D!sf&EO4S9F!y^$Q6]!z9&3{O!'DC&!xc+9?O2!#O5$!#NG~!#NG4!$W%-!#s_D!%Dv13zO2!%-P+!#N6N7t!v&&1~f1!sn%!#N78!$&s1K!#RD~!#RDs!$%w,!#v6H!vu%9?!%HB%Q!%Fh'!v{P8H!yt%f!ym-!$&RFK!#R2d!#6\&1~Q6AQ94!%A}$9G!xQ&!{\&9G!tg,O2eg03<US9HQ94Q9@O2eQ3Jp-0g03=[S9I!|x'AO3g03>8S9J!}A-g03?=S9K!sL-S9LO4Q!sv&LO2n010!s#$20101eQ9BeQ6]Q!}N$!}L-k!tn'p,1SQ9C!}G~!}G|j!}Gjj!}G<!$aj+!#b^~!#b^t!$aKJ!}B3C!}Ba7z!}B,C!}B?!$aK+O!}=wgO2S9M!xG&!}='M!tb,O2e!|@'D!}8+Q!}3,EO3Q!}-0Q!}%,EO3S9N!}%,N!}%6F!#Gk&g03?Z!sn/!#Tl$!sq$O2S9OQ9AQ3LQ9OQ9EQ3MQ9O!#@6$S9PO4S9QeQ9Qg03@dp,2fxQ1pg03B1S9RQ4OQ3L!%g`$Q3MQ3JO1O3S9!#Bu$?Q7=O1g03C=S9TQ4g!#Ap%!s>%Q9TQ4j!s95t!#Ab%!s9%!#Ag&S9UQ7@Q8lQ9Pp+01VQ!#D1~!#D1WS!s1,!#Ir%!#D1+T!#D1HS9VQ4B!#D2+T!#D2'T!#D2'T!#D2-T!#D2'Q30!&BA%UQ32g03DCQ4iQ33O1S9WQ3LQ7=Q4H!#D-$!s4&iQ3=!s4+71!sK-oO!s4/p!s40|!s40}!s40~!s4,g!s~'9!s8't!s8':!sA4HQ4M!so/4N!s40O!s40P!s40Q!s40R!uF,!t4+3!s/'4!s/'5!sX'j!s8'6!s/'7!s/'8!sJ'f!t,-\!t;0]!s40^!s40_O!x^$7=!x^?!s$IS9XQ3Mg03EMS9YO1Q3lQ4!zB&8^Q!#_P'!#_?'!#_-'!#^u'!#^d'!#^S'!#^B'!#^1'!#]x'!#]g'!#]V'8jQ!#K#47c!#K#<!sB8n!s=9o!s=9p!s=9|!s=9}!s=9~!s=840!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=%!#eb<!s$cQ3LQ9<Q9@!s/'DQ3MQ9<!~|%Q3M!#=$%9<!%Tg$!sB%Q3LQ7<!s%'=!#k4$9ZQ5pO2S9[Q7=O2S9\Q7?Q!s4$!s/$ZQ5pQ7?!sV%!&/L$O4!%KV$4t!ur%!sYBgQ3jO4!%V<$!%7O&!t4D3z!t4+gO4!u8$\!#5R'9S9]Q6[Q5@Q7<g03FTS9^Q5F!%K+$2S9_!s{$!s9+Q!sU$O4S9`O2Q1CQ9_g03G^Q1pQ!#?]$4lQ9SQ9Ug03H`Q30!#>\$g03ImQ1BQ9VO2Q9PO5Q!%L9&8Q9`O3dQ5Ug03JMS9aQ16f0O1Q16f1O1Q1!%<v$6f2O1f1f0!%h;+3JkS9bf3f2O2Q!s/$1O2O3S9c!#E-$!sN%Q9b!'VZ$!s/%0O2!sh&6f3O1!sA$!&V,%S9dQ9c!sB&4O1!t$$!sB&g03KUf2!tO%f0n20!#C^&12!s-%0i2K2b!#e1$Ki2L2b!%,w$L!s+$BS9eQ!uR49dpB112K!s+$L!s+$BS9ff0Q1<Q31Q1\Q30O1S9g!%V?%30!w>%!uM$!sK%!uO$Q1<Q9gO2O3dO4i2M1HpB212Mf4f3!u+&L!&[P-g03L9S9h!#`N%W!#`N~!#`N^TQ!#CN2!#CC+U!#`NWUO!#CB&!s0$T!s0'!#CB'U!#|G-9ig03M?Q9]O1S9jf!&G]&IQ1CQ3JQ!'^T$3NDg03OMQ7@g03P!{J$!#J}$3PO3S9k!%Dx%!&]<'Y!&]<4!w[%QZS9l!#J2%VQ9iQ9]O4!&`E4W!#E&%V!&`E2!%F#$!u+$R_!u+&mO2O1g03SbS9nQ9i!s_$g03Tj!sG&oO3!&`v%!#f`$!zo$1!&aq1!yB+X!yB~!yB`U!yM4!yB,V!yBXV!yB+V!yB+V!yB/V!yB0pQ!y80!xe5Z!xe8Q!x`+WQ9p!x`:X!x`&W!x`:pQ!xV%Q9nQ9!ss'!xG9!&g8@Y!t7&X!&g88X!&g8H!'Q{6p!|k&!sb%!&g8<!'R%:!sf0!s>&H!t>0!&g87!'R2S!{U1Z!{U~!{U`W!s1,!#S|%Q6S!{ITX!{I+X!{I+X!{I/X!{I0q!{IC\!{IBYQ9q!{I:Z!z8&Y!{I:q!{I/q!ss&!{I3!x&0[!x&~!x&`X!x54!{e,Y!#4YWY!x6+Y!x6+Y!x6/Y!x60rQ9jf1!x651T!#A|$!x<&]!x<BZQ9r!x<:[!x<&Z!x<11!x<'r!x</r!ss&!x<1!#4W@]!t/&\!#4W8\!#4WHZ!#4W9!'YW=6X!#4K9Y!#4K9Z!#4K<!'YWR!{A+]!{A~!{A`Z!s1,!tY'6X!{5T[!{5+[!{5+[!{5/[!#|T-9jf3!{286!{2-`!{2B]!vx&^!vx~!vx`[!w'4!#3;+\!#3;W\!w++\!w++\!w+/\!#3;/s!~I:^!}@&]!}@14!~I's!~I/s!sP%!~I3!x&57!x&-a!x&B^!x&&_!x&~!x&`\!x54!x&,]!x&X]!x&+]!x&+]!x&/]!x&0t!x&:_!x&&^!x&15!x&'t!x&/t!sP%!x&0!#7K@a!t,&`!#7K8`!#7KH^!#7K9]!#D|E_!#D|=]!#7W9^!#7W<cf1O2S9u!#7ZM!{>29!#W2$u!{5>a!{5&b!{5~!{5`_!s1,^!{53`!{5X`!{5+`!{5+`!{5/`!{50v!{5:b!z-&a!z-18!{5'v!{5/v!sP%!{51!wN/b!wN&c!wN~!wN``!wY4!wN,a!wNXa!wN+a!wN+a!wN/a!wN0w!wN:c!wN&b!wN19!wN'w!wN/w!sP%!wN-!#3[@e!t'&d!#3[8d!#3[Hb!#3[9a!#3[EcO1O1S9x!#3^9a!#3^9b!#3^<!'lTR!zb+d!zb&e!zb~!zb`b!s1,a!sE&9x!zVTc!zV+c!zV+c!zV/c!#D?/!zS8f!yN&e!yN1<!zS&!vf%f!vf~!vf`c!vq4!zN,d!~JXd!vr+d!vr+d!vr/d!~J0y!}j/y!vg%!}j0!w63g!w6&f!sH$S9z!w9+=Q1\!$%:%{!sH,O3S9|!&MW+!su$!s[3!wn+g!wn~!wn`d!wy4!wn,e!wnXe!wn+e!wn+e!wn/e!wn0}Q9W!wn+}!v}&MQ9!#QU$!ws;h!ws&g!|'1>Q!wh%!s=%!#4O&ef0O1Q9|Q9eQ!#nm'4Q9{!#ne&3!#ne24!#ne+{!#ne%!#n`$!#AO&U!sM$3!+n\&<!sj$dO3S9~Q9{O3Q4zQ1=Q9{Q1=!u45j!u4&i!z%%:0!u7+@f0!s?,O3i2N1b!yx$Nf1Q34f0O6!su5i!su&!'zZ1?!#9X%!'z]&g03VQ!#:G=k!sm&j!#:G8j!#:GHh!#:G9g!#:GEiO1O1S:!#G#:g!#:G9h!#:G<m!#:GLf@Q6]!v4&!wX/!uu&i!uu-!+U/3@O4S:2!ti,1Tf@Q!+Ty'!s>38O2!uH9!sE%:!sE+f!sE7<O2Q3>!s>5A!s]$!vk,!&++$:3!sj7D!t1AG!to2!vy/1TfB!#RJ,l!w#CS:4O2f0Q6]Q:2Q:4g03Vk!v]1!yt$f@Q3Op+01bf8Q5UO9g03X=S:5!te+1[Q3IeS:6O2S:7!#6]/j!#6]~!#6]^g!s1,f!sE&:3!#6QSh!#6Q'h!#6Q'h!#6Q-h!#6Q,g03X[S:8Q9XQ:6!wK$1Q1^f<Q:6O1Q5@!vo$^O2!'^i%=Q:7!ze%!w2+AQ1a!w2%9O2S::!w20k!w2~!w2`h!w=4Q:!#:]Ti!w2+i!w2+i!w2/i!#CA-!w,&9!w,'!#4>&f=Q:9!w4,!#4U'2S:;!w>,:!#4o/!wE+BQ1c!wE%<O2S:!#?00l!wE~!wE`i!wP4!#4:+j!#?0Wj!wQ+j!wQ+j!wQ/j!wQ6<!wQ4>Q:<O1Q!w?/=!w?9C!+d83!,,R&!%fY&dO3S:>!wc%?O2S:@!wc0m!wc~!wc`j!wn4!wc,k!wcXk!wc+k!wc+k!wc/k!wc6?!wc&3>f?Q:?!|/+3>!#4=-@!#:~$!w]+D!w]&3@!wX,3@!wS&A!wS%BO2S:C!wS0n!wS~!wS`k!w^4!wS,!,2Y$:D!wVTl!wV+l!wV+l!wV/l!wV6B!|;+Q:DO1S:Ef@Q:B!w^+:E!w^/CQ:E!w^/E!w^'C!w^-C!w^&F!w^%GO2S:H!w^0o!w^~!w^`l!wi4!w^,m!|3Xm!w[+m!w[+m!w[/m!w[6G!#4p/kO1fAQ:G!#9C1kO1!wa/H!s=-!wh-F!wh'F!wh-F!wh&I!wh%JO2S:K!wh/20!wh~!wh`m!ws4!wh,n!whXn!wh+n!wh+n!wh/n!wh6J!wh0mO1fBQ:J!wh2m!wh1K!s=-3Q!&hs,fG!#JH9G!#JH-nO1O3S:L!sH3!#JK+!'6I$:M!sH3!#JN&S:N!sA3!#JQ2!+~S%O3S:O!sR3D!t73P!sH3G!t{3Q!#JW2I!#JW+23!#JW4S:RO2S:SO2S:TO2S:UO2S:VO2S:WO2f6Q6]Q:LQ:Wf5!s1$MQ:Vf4!s1$NQ:Uf!vu$:OQ:Tf2!s1$PQ:Sf1!s1$QQ:R!#oD$3QfAf1g03Y`f1Q3OQ3OQ5Uf0O5O2i2O2HrpB012O!s+$0!%B@0i2P3A1!&$p$Pi2Q3A1!&we$Qi2R3A1!&|^$Ri2S2A!s?%Si2T3A1!$fR$Ti2U2A!s2%Ui2V3A27!s3$V!t,'W3Hms!s9$W!#Vo$i2X4__rc!s4$X!tb$Wi2Y4Hinv!s4$Y!'C?$n211100001012!s/$0!#]1$Mi2Z3Hf!uK%Z!sSE[2H!+yX$[!sRC!#S=%!sL&0!sL-122000i2\1e!u-$\i2]4Hsok!s4$]i2^3Hfb!s3$^i2_3Hv!s3%_i2`5Hpin!uy%`i2a4Hsc!vt%ai2b3Hs!v$%b!#k:@Q!#Wq%P!#Wq8P!#WqH!+vV6p+01!+vY=6BO!#Wb8!+vS6!t2,!#Wb7!+vYOei2c3C4!'P&$!vB%ci2d3Z9!$nb$di2e3Z5!s3%e!sF'f2_H!sh$fi2g2H!'f\$g!xg?!zR%h3KIL!s3$hi2i3Kh!':G$ii2j3Kw!s3%j!y0+0!z&;k3Kw!zW%k!sSEl3Ki!'M6$l!sSEm3Khl!s3$m!sSEn3Kp!sS%n!sSEo3Kw!sS%o!{a7!sS'!vF%p3P26!sS$pi2q3P2!'i[$q!w$+!t5<r3P2!%t]$r!}jEs3P2!%u@$s!tb?!sS%t3P2!yM%t!sSEu3P2!$U/$u!sSEv3P2!s3%v!u&Ew2P!tT%w!t#Ex2P!$v\$x!sR=i2y3HL'!w@$y!+@`=K!#f;&0!#f;,0O2dO3Q1=efJ!#3929~!s>-!#3:-!#:u'0Q1[!#=W60Q!,WR&HO1!sB5!,W-%G!sB6:>!#`s60Q:!#=H-fI!#=E&!sL3F!t$>I!t`/!$U0/Q!,4>$:>!s/'!,4Y&:F!s/'IQ!,4L+!$UF%!#4d-fM!#4aQz4Lil!|<%zi2{4Lai!s4%{i2|4Ln!s4&|i2}3Lh!#8d$}i2~3Lw!s3%~i303LINpB2130i315Lstrm!s5$1i323LHD!s3$2i333LPV!s3$3i342LW!s2$4i352LS!s2$5i363Lsp!s3$6i374HdstpB0137i384Hlen!s4$8i393H19!s3$9i3:2H!s2%:i3;3H!$~P$3;i3<3Had!s3$<i3=2HL!s2$=i3>2HK!s2$>i3?3HRI!s3$?i3@6Hwra!&JK$3@i3A3!tQ'Ai3B3!tP'Bi3C1s!s1$C!vo$Ai3D4reg!s:%Do").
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
