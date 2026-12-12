                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Crc6u.
(*         (E16 raw deflate,           ): read_buf at wrap 0 too. The section takes [rb_wrap (ds_wrap ds)] (wrap 0 or 1)
   in place of wrap 1: [rb_ck] (the adler32 path) asks wrap 1 itself, [rb_tail0] is the raw path (+0x60 -> +0xac, no
   checksum store, on to fill_window + 0x200), and [rb_run] splits on the wrap.
           (E14 gzip,           ): and wrap 2. [rb_ck2] +0x60 -> crc32 (`beq wrap, 2` at +0x78 taken, ra := +0xa8),
   [rb_crc] the call (Crc6u.crc32_run6u, from the ROM predicate's DU/Ck window: rom_local6u's last conjunct,             's
            ), [rb_st2] +0xa8 -> fill_window + 0x200 (rb_st's code after its jump), and rb_run's third case. *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6uB () := KReplay.lz_vm "#%8\C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V4D17b3D6U:FillWin6uA2RI!tzh!sx&Model5fw_wf!trY!u{@9ds_w_size!t%t<ds_hash!t+\!v{74CSTL!ssk5LREGSC9!stU2E1!sn'Mem5fp_sp!td`6Segs6u8s6u_segs!}v>Z02!|<25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!u}e4fp_S!u/@1!tP=add!tPZ8DSLayout8dsl_SIZE!uAiW!vi>t!tzdp_window!v0=mul!zYiPV!t|c6p_prev!t]iHD!t]fhead!t]e7fp_strm!t_f!sm_Z!y''z!{#l5fp_IN!t_c5zp_in!#8hf6ZIface7arr_lenI!#3+>!#;+t8cs_input!t$t7ds!xi%!#>0r6wf_wsr!xxiwf!tnxhsr!s~t5wf_ni!wnt:cs_next!{5j!u%4a!u%u;cs_avail!u&w8wf_inle!v+yws!#@072eq!~;j!t?4l!wEt9ds!#=9&!~:yz!u%t>!u%+!#IHl!w03pl!#6Bwprev!{Kxwmask!y3y_!t%$!#CF;sub!wHxhs!s}y!xGyhead!xGxh!xGx!#Qk'!t+l!u-/9!x,$hif!#?ot=!#St'!t,l!#4a2ins!|Wxinser!v0u;!#By$star!v-u7wf_loo!z?ylooka!|Gx5wf_sl!s}xm!y3u>ds_match_!x3y5wf_ih!u,t8!{:%_h!#7Nxw!#3Bxigh_wate!#IIxt!#GFxtota!#GFw7wf_wrap!u+t7ds!t#%8!t#VPropExec4getrK!#jtC!#l1,!#HT,4True01!#PhZSymEx2Expr2zw!#`|?3!#I{9x00I!utV6CatSim6msteps00!v`amks!#3WW!#f027s6u_rom!#o#;4bool!#en=3eqb!wRe6sz!yl$!soY9!so%Tac6reg_inK!uD<list!#rU-!sF81K!v+A2!#W}d3z!x-b!#lv,3FRM!t`Z6MemRel6mapped!ska9!s7$_ou!uOl2LFC!#mA7notK!#vpB2!#dDb8dsl!#^[$!tR75proj1!t2c;!t2$calars!srh!#SF$A!src9dsl_prev!spiheadA!#fLb;z!vJe!sr'9zsl!#e%%!{Z`4cell!zI<3na!#3s>!sE$1!yt86eq_ind!#6t;7add_0_r!u~c<zsl!#`4+!{N<!#5GeA!#80$32_u64_zeroI!#=t<0I4!uo&9micromega:ZM!s1';!v+%!tV$!$&Z=!#7s$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#=M=!v>$!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#FL72eq!#?UC1!t:A=!t:0C!{6<4find!#<>8iff!#3q;6modulo!#=jj5ub_S8!stp1!stk8ub_strm!swt!ufl6ub_hd2!suopv!supinp!ya<8eqb_spec!#5?;7reflect00!{z,5Lists7ListDef6Forall02I!#=OY!#JJ$8sidecond00C!sobc_denot!#L&c3mkEC!#>j;ap!#M4eNoVals!#L+efam!ufeF0'K!x3j5!soZ!#Q9,4e!#9Z$!t`j1K!$F,?5Instr;branch_!sX&!u:j!tIU2!tIk;!sok<!#:G78!#G=$_r!#Y3_3rdn!#PMC1!$K5:?!s<26BvBase=bytes_le_to_Z!#Jt`<cell_read_at!#F=?3!sD@!#D?F9!#AkH!$@I<6of_nat!sF<9mod_small!#BVD3C!yUd2ed!ulF3!sJF7!#Kg75False!#HZ7!#Kh:2!w%D5Psatz06!sOK4!vi>3Pol!#G1E!sp&2!u>N1!#=&B1!#<9`9scs!#<:i=!t`%_of_rev!#HH73a!#6rn3!u%d7pins_ok!#Ok<prod00I!u$j0K!t7A!#OAE4!y|K5!sOK7!tCE5!#3&evv!wud8vb_goals!wv<3nat!$8>h;Lmatch!$+j%b_range!t#s2wb!tztp!tz{p!#n2e3vf1!xuef!xu&!~^erg!sp$!#LF`6region00K!smh!#7xa7flat_ok!#LE<snd!t1a6sok!t0@fs!#9Ed8!wb&!xTe;symex!#[W$!#r^kfwC!tgd4RVal!yKa9sym!$gt%1!{+bsentry!#;3[!t_5!#U<a3run!xje!uK$!t_%!zn<6length!$Ux=N00C!$%r?;bv_unsigned!sPA5bv_eq!~Bbregs_ok!}}c_reg!#6Dechang!#zi[!so-sr_pins!uMa5sr_i!#58binv!v~d4s_pc!sia9mem!#Hm_!v2+_log!zWA4BvWf!#jO9x0!#evk9LREGS_via!#Vm;tra!xsc6sr_ge!#9|d:!$-[$_su!#A4Z!#}+':!#~j+!sqc=dsl!$C9+!#\iS!#`Hk8!sok=!#Wq;4lxor!$4x<ltb!#Xt<ltb_ge!sFAltC3!{|%7tactics<f_equal_helpC<!{\hB3FXG4Walk6RBREGS!#s9'!#U+$4List7forallb!#:F;4neg!sD>and!sD-7Classes9MorphismsDiff_impl_subrelation!tW+4Bool!s'$=andb_true_iff!sx?NReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4impl!sk?B!u?-_proper!sU5>!sU+_Prop@and_iff!ttHF!t//!u$8!sY4@!sY1f!sS@Fr!v_,!u5$_proxy!sY?I!sY,!sc0!s\7?R!xT'!s6%=iff_!wz+!xi7neg!xi-!#PQe!$Km0cs_adl!$Igh!$r>%3arr!#9@77!}~&!t:n4parr!#7cb8dsl_!$Ap]!$5g0!#FX$!spg!w_%!#5Fr:!#5F$_via".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Local Abbreviation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis HUB : ub_pre S p zp.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation RI := (FillWin6uA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6uA.CSTL ds).
Local Abbreviation LREGS := (FillWin6uA.LREGS S sp ds).
Local Abbreviation LF := (FillWin6uA.LF S sp p ds).
Local Abbreviation moreof := (FillWin6uA.moreof ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6U_LO <= x < IMG6U_HI -> False.

(* [comment removed for export] *)
Local Abbreviation RI_updW := (FillWin6uA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updZ := (FillWin6uA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_transport := (FillWin6uA.RI_transport mem S sp p zp ds ra regs0 ROM HFW ROM_local HLFimg).
Local Abbreviation zst_keep_S := (FillWin6uA.zst_keep_S mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_W := (FillWin6uA.zst_keep_W mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PV := (FillWin6uA.zst_keep_PV mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HD := (FillWin6uA.zst_keep_HD mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_Z := (FillWin6uA.zst_keep_Z mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_IN := (FillWin6uA.zst_keep_IN mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_window := (FillWin6uA.CSTL_set_window ds).
Local Abbreviation LREGS_via := (FillWin6uA.LREGS_via S sp ds).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold FillWin6uA.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].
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
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(* [comment removed for export] *)
Local Ltac runx fuel dirs rds pins vbx pvx F1 :=
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(* [comment removed for export] *)
Local Ltac cellZ HRI acc name :=
  pose proof (acc s6u_segs _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI))))))) as name.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ns_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m s6u_rom)
              (mkst R (if cs_avail_in (ds_strm s) =? 0 then ((waddr! (AddrU.f_fill_window + 0x364)) : word) else ((waddr! (AddrU.f_fill_window + 0x1c8)) : word)) m s6u_rom)
    /\ LREGS R /\ getr R 10 = zw strm /\ getr R 12 = zw (szwrap 32 (cs_avail_in (ds_strm s)))
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_FillWin6uB ()) [] "#,<Wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng005OS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006Zg0083S1C!sQ$O1g009NS1D!s5&f1O3g00:l!s6$f2O2g00<9S1E!t;-2dsf5O4g00=Gg00>OS1Fg00?\S1G!u|11!v971!s/11!vK+HO1!s$1S1IO1S1J!s<3KQ!t761Q!sO5LQ!t`91Q1IO!t;4M!sT78!sJ1N!wAB3HFWO<g00@:S1Og00@US1PQ1N!sT$O2S1QQ1P!s3$g00A1S1R!tD'!u|&S!s6$1!s%1!sB&TO1S1U!s2%VO1O2S1WO2S1X!wn$ANQ1FQ1KQ1LQ1MQ!tzJQ1OQ1Pg00BUS1Yp,1SO2S1Z!s:%C3S1[p,1Sg00CPS1\O2Q1WO!y-%DY!t>Zg00E`S1]Q1Yg00F<S1^p,1p!uG%_Q1PQ1[Q!s:'g00GES1`Q1SQ!zu+O2S1a!tZ&S1b!t]$Gb!uu]!tX%HjS1c!tX,d!tX'!s:&Q!tA+!t>$J1!t>cK9S1e!t>,f!t>'!s:&Q!uk&D!uk-g!tP/L@!tPcMJS1h!tP,i!tP'h!wB+NQS1j!tC/OZ!tCcPbS1k!sI$!tD%lQ1]!tD$!s;'g00QhS1mg00S;S1ng00SYS1og00U3S!t,$!v-$!sd$q!tk/VL!y:,!vW,!s,$g00Wd!u1WS1rO4!u6'!#3#-;!}?%sO1S1tO1S1u!z_1v!sX$!t],!#3c1!s%%t!#3d-wO1S1xO1S1yO2S1z!uJ$Xl!uJ<Q!ti23!sH/O2S1{!s@$D!tQ2!t0$|O1S1}O2S1~!t5$ZDS20!t8C!x0&[[S21Q!wO-S2!wF%]7S23!t}IYg00^NS24!sn15O2Q1]Q25Q1RQ!#5c%:O1S26O2S27O2S28!t9$_kS29!t~F[Q22Q!s}%q!s_$aE!s\7f@f>O4g00b\S2:Q1nQ1Cf@O1!xA-3g00c6!sc8Af?O4Q!s^&mQ!zq$dMS2;fAO1O2Q1a!sd$eh!sd8Bf@!sd'g00g@fB!#3s$3g00h`!sY8CfA!t?4j7S2<fC!t?%!u+0kP!sk8DfB!tF-ljfD!}2$nES2=!zw23O1O2!sr$nb!sr8EfC!t_,DfE!zH03g010!ws8fFfD!u?311PS2>fF!u?%!sk02i!sk8GfE!u?,14CfGO1Q2=!{`2!u:+15a!sm8HfF!z^017<S2?fH!tW%]Q!s2%Q26!#3t$18[!sm8IfG!sm1:3S2@fI!sm%PQ!s2%g01;NS2A!s>%!sv$<k!sv8JfH!}2,1>DS2BfJO1!sY$?!wT9KfI!{e,AfKO1Q2BfK!zJ'2g01A!wV9LfJ!u31BPS2CfL!uz+!s2$Q27!u&&D!#3:7fMfK!sm1EGS2DfM!sm+!s2$!sm,F!wX9NfL!sm1H8S2EfN!sm+!s2$!#31,;O1S2FO2S2GO2O2Q!#5%8fOfM!vq'Q21Q1pfO!#9F$Q!#4m8fPfN!tW-Q24Q1pfP!#4a$H!tZ&H!uE&Q!#4F8fQfO!w[,!tC$QO1O1!ss&Q!tO&!{k$Q1o!s:-!v@$IW!s{8RfP!v@1JnQ1pfR!ti%I!ti&IQ!v-%g01LK!sn8SfQ!sn1MdS2JfS!zs+!s2$Q1SO2O2fPQ!#J03V!se%2:Q1=g01O=S2KfWg01P?S2LQ15!wf$8O1S2Mg01PbS2NO3S2O!td$Q>S2Pp,1SO1O3!sn+Q2KfWQ!sd&SQ!sW%QO2Q2PQ2=!tK$!#<E3HO1S2RO1S2S!#<E%2TO2S2UO1S2V!t';G!#If&7O1S2W!s^%X!t@&Y!t@%!#G0$!t?-1!#Jn,!s8/4O1S2ZO1S2[O1S2\!#=y+!t`']O2O1S2^!t]>1Q!tU'_!tU&`!tU&!x+'O1S2a!uGA2!t[&b!sT%c!sp&d!sp&G!#J{,2eO1S2f!t`A!sn&g!sn&h!wQ&6O1S2i!tY@2Z!sa%j!sa&k!tQ&SO1S2l!sa=!va%m!s\&n!u/0!w7%:O1S2o!vx'pO1S2q!sv>!t?$r!sv&s!xH'!vt,g01RCS2t!t,&!t$,u!wz%vO3!v=<!}+&w!t+&x!t|,!w&&yO3O2!s$1g01RaS2zQ1>!s%$Og01S;S2{Q1Fg01T?S2|p,2fxfY!t;$<!{X1!z921!s812Q1TO1S2}O1S2~O1S30!zE-3!zV332!u0%33fXg01UAS34O5Q!tO'0g01VMS35!~A%VmS36!#4l%!zi%37Q1!|;$!tv21!tm4!s+'!t^/!t[38!t[&9!un7!t#'!u:5:!s]&;n010!s#$20000fXQ34O5!y0%!#4l30O4S3<!yK00!yK-bO1S3=!t#&>!xE&!#MO&1S3?O3S3@!se<RO1S3A!se&BO2S3CQ2Pg01WJS3DQ26Q37O2!#5Q$6Q15O1S3EQ2:Q35g01XSS3F!wC$Y[S3GQ3EQ3>Q!s/&Bg01Z;S3HQ3EO1S3IO3O3S3J!yo$Z[S3KO3S3L!tf,2f1O2S3MQ2Kf[f1O2O3!#\P$i201rpB1120!zZ'i211RpB0121O2f0!sk,YQ2O!u|$!#7Y7ZQ!#7K$V!s>5!y4$^!s>5`O2Q!#4{3ZQ!#4X$f!s>5hO2Q!#3x3ZQ!#3]$l!s>5nO2Q!~u4ZQ!~_%!~10ZQ!}n%!}a6!sc0[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[7[!u[;Q!#47,Q2{Q1F!~\+]Q33f\Q!~p1Q!~k$Q!~f+[!{v%N!~f%39Q!}=4\!}=-!}$%!|G/!|#$Q!{z&N!{z&3EQ!{$+!zw%_!zw/!zr1!zm7]!wr:^!wr:^!wr:^!wr:^!wr:^!wr:^!wr:^!wr7^!wr<!sa/_!uA:_!uA:_!uA:_!uA:_!uA:_!uA:_!uA7_!uA9!z3>aQ33f`!z3B_!z3%O!z3=`!z3MO!z3<c!z3Qa!wX:b!wX:b!wX:b!wX:b!wX:b!wX:b!wX7b!wX:!s_/c!u#:c!u#:c!u#:c!u#:c!u#:c!u#7c!u#7!yW>eQ33fd!yWBc!yW%P!yW=d!yWMP!yW<g!yWQe!w>:f!w>:f!w>:f!w>:f!w>:f!w>7f!w>8!s]/g!te:g!te:g!te:g!te:g!te7g!te5!x{>iQ33fh!x{Bg!x{%Q!x{=h!x{MQ!x{<k!x{Qi!v|:j!v|:j!v|:j!v|:j!v|7j!v|6!s[/k!tK:k!tK:k!tK:k!tK7k!tK3!xG>mQ33fl!xGBk!xG%R!xG=l!xGMR!xG<o!xGQm!vb:n!vb:n!vb:n!vb7n!vb4!sY/o!t1:o!t1:o!t17o!t11!wk>qQ33fp!wkBo!wk%S!wk=p!wkMS!wk<s!wkQq!vH:r!vH:r!vH7r!vH2!sW/s!so:s!so7s!so/!w7>uQ33ft!w7B!#\7$3T!w7=t!w7MT!w7<w!w7Qu!v-:v!v-7v!v-0!sU/w!sU7w!sU,!v[>yQ33fx!v[Bw!v[%U!v[=x!v[MU!v[<{!v[Qy!ul7z!ul,fxQ!$2bUzfyO;!#]6$[;S3V!#|:-f{!so%!sj&fzO9!sP%\AS3W!#Y^&!sy,f{O4!sG%]MS3Xf{!#fM+NO2S3YQ1N!vR&X!t&%Q1\!s7,!$+K'Q1a!s</c!s<8!$&,'g!s</!#Z\%Q1j!s<$g01^RS3Zg01_Z!v43dsO4S3[!vQ%f{!sm%1=g01`eS3\!w'$A!sD&0O1g01a>S3]Q1@O1S3^O3O1S3_Q!sP'f}f1O1Q!s?%!#Ys&21x!xH$2!w5&{!#lh$!s$1!zn>~Q33f}!znB|!zn%`!zn=}!znM`!zn;p+01A!zqH!y\2}!y\1|!y\$Q!yW8~!#n,$3Xf~Q!yE1~!yE3~!yE8~!yE8~!yE8~!yE4Q3ZQ!y#+~!y#'Q!xS-!u{'!xV1!xQ0~!xQ7g01a`!v4/p+01@!v7'f~g01biS3ag01cDS3b!sQ>O8!{?%dPS3cQ1F!sE'p!v\&g01e\S3d!sA9ffS3e!sA9h0S3f!sA'!v:+!#3E%1SQ!sR$1O6g01i<S3g!sl,2zp!sD'4!uh'f1O3O9g01jFS3h!s},!#p}%YO2S3ig01kIS3jQ!s%7g01khS3!#Cg%lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3r!#f7+5g01lGQ1nQ3i!s+$!tK'Bf0Q!sO0i231z!zv$3f0p,1Sg01lcS3s!#d-%6!sb,A!u+$!t53mD!t%'!vM8!s_$O1Q3aQ!vw+!sP@O6S3tQ!vx+B!vx'!sE'4S3ug01nQS3vQ!x5+B!|j$!sI$4S3w!{-$tQ3uO2S3xQ3vQ!xz+!sP1y!sP$wQ3xO2S3z!sP$c!sP8{!sP$yQ3zO2S3|!sP$!za4B!~E+!s]$8!sZ${Q3|O2!ux$V!sW=!v$$!s\$!~y<!sW$!~|'!vg%!#3#/!sw+!#3&,!sM%!#3,5!s?&c!s?;!#334p!x%0!#366!to%!#399D!#39?!sa%!#3<5p+01@O3!s$-7!{5-!$=&-Q2MO2S3}Q3n!#8c$!vm%1!zg&nl!s<,B!|^%~Q2Ng020@S40!|5$Hg020\S41O1g021HS42Q!s3'hS43Q1nf1O2g022FS44Q1n!sB$2dS45g023HS46!s;'43S47g024RS48Q48g0252S49g025RS4:Q!sQ&Q47Q!sG$Q!sB$66S4;!sB;ZS4<Q1ng027ES4=Q1n!#3L$4>g027hS4?g028OS4@!sA$3O2S4AO4g0292S4BO7S4CQ!t,9Q!t$$Q4Ag029RS4Dg02:9S4E!s<$!t9%SO2S4FQ10Q1:O1O3O4Q!s{%GO7S4HQ3]Q48O1Q4HO8S4Ig02:\!t:,9O2S4Jg02;>f0f2g02<0S4KQ35g02<JS4LO2S4MQ!#r|%2<jf0f2O2Q4LO3dg02=V!ug%f!tI$S4Ni244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!sr$!$+D%f0O2S4OQ1]f0!$-j&!sB+1O2S4PQ1]f!$1M$S4QO2S4R!{'-7f0!ys,DO1O1fbO2i287__arith!tO$8i29;liafast_de!ts%9!ye$>5S4S!|:$ng02>NS4T!#?s&~O2Q2GO2Q1Y!#Ft%nQ3~!s4$!sa%n!#3J0,3HU!$:\'Q4T!~o$2M!sg&g02@<!sW91]Q!$LU&g02AJ!sL>!#8Q+2g02B[!tPA!}X1!tU'Cl!s\C!#41'S!s\,E;!s\Cc!s\6F!uC;lg02GY!x&,J!~w$4!#Le$g02H;S4V!t''!s<$3Q36!s1&2O2!#EW'p+01KO1O1!#EW%5Q!s^+!sF+L!sF'!#N\=p+01QQ33p+01PQ34O5S4W!#Fu2f!#F`7!sY,!#FcF!td+O!ui%X!#Fr>S!#Fr:S4Y!#Fu,1!uh3M!uh+S4Zg02H^S4[g02I?S4\g02JHS4]!#7r%Og02KOS4^!u>$g02LTS4_!{T$GQ1!{K$!s0%Q2U!s/&!#:u'!s5&c!s51e!s51h!s51!$Mj&!s6'!$8I'!s6&D!s61!uJ+N!vN%`Q3HQ1nO1!#::/!s$&g02M1S4a!s0$N9S4bQ2;!sc&Q2>!s0+<!s0'1o!t+/O4g02O?S4cO4S4dO3S4eg02PDS4fg02QMS4gQ!#D`9!s%UrO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4!s]$sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51Q1YQ3rQ!uG5!sF%2O1S53O1S54O1S55O1S56O1S57O4S58Q3GQ!y`$RVS59Q3Kg02S_S5:Q57g02TQS5;Q1YO1O4S5<!sT%Q!sO'UZg02VLS5=Q2eQ57O2S5>Q!sW-?!sW&4fQ57Q2MQ3n!tw3!t[%@O1S5AO1S5BO1S5CO1S5DO4S5E!tA,4LQ5:Q5=Q2Fg02WUQ26Q5DO2S5FO2S5G!tG/HQ3HQ4\O1O3S5IO3S5JO3S5KO3S5Lg02X^S5M!{{'1nQ2zQ42!#TC$5NQ5N!~Q'?Q5NO1S5Og02Y<S5P!|z&QQ2P!#Bm$r!z&$Z=Q5Nf0O2S5Q!#9[&g02Z_S5Rf0O1!#8>+3O2i2:2bs!~S$:!~[&3g02[\S5S!~&'p!#JI1!s/+f=Q!u0$!s@-n!#3<%!sI+0O3!s|%Q2NQ!#Bx$!s%%3HQ41O1Q!#Bt+\gS5T!t{%]ES5U!}H$f1Q!s;$!s+6!#CI$3O2S5Vf3Q!sW&O4!s23!sY%!su&3!s]&2O2S5WO4!sU1O4S5XQ!#D;%Q45!#CB9]cS5Y!#BW8!#Bn?!#CP$1Q19!#<\%^GS5ZQ4>!#B[&5[!shG2~O2S5\Q!sa1]O7S5^!#C>+!#DH@!sc$A!sc+_O8Q4JQ4N!#B]$!#BQ$!#BH$!#B@$i2;4__x!y9%;i2<4__x!xI%<!xC,!#A-&f!#=D$S5`!s6&!#9/%5aO2S5b!s;'f!{z$c!#B[-!s+$;!s+$<f0Q!#Aq'!#7Y'!$KU$5d!#B$%S5eQ5d!zQ-O!u3%8!#Bo$!#@@/!$MW%`Q2Mg02^nS5fQ3r!#Ko$S5g!wX$_NS5h!sY,5g!zvBQ!yFDQ!w[/!sH9!#J_8Q!#IVAg02`1S5i!x?&!#IN%!$>},2}O!$>n&5jO2O3Q4?Q!#I{%!#Ip$V!#4D$k!xv+lO7!t{,!tdX!tY$D!t5-<O3S5m!t0&O7O8!z%C!yy%!yq35bQ1OQ4P!$Pi$f1Q5!$f/&S5n!#IY-!x;$oQ1]f!y8%O2!yv+!y|;!yZ3p+01FO5!y_/O3O6O8Q3iQ!#YE,2zQ!#7I-5OQ!#7<'P!$H@$g02`TS5pQ!#AA$QQ!#A<~!#A<Q4X!#A,>Q4aO3Q!#@{'O!#@{'O!#@{'O!#@{-!$VY$4Q4cO4S5qQ51!#I%$2!#:8%Q!#:++Q!#:#%5pQ5q!#=B%rO3!#9v%:O2eQ!#Dx+Q4dQ58O4eS5sQ4[Q4\Q4eQ5<Q5K!}Q%p-!}T`!{2A>!{2$!#5~+t!~%C!~K]!tVC?Q5\!tV+ug02aYS5v!s[7f5O6S5w!~%,g02b=S5x!tGVA!#9\1yO6S5zO8!}}Qi2=4__p!#T\$=!wx01]!#Tb%!#93+3!#8{%{Q5`!~8/3O2S5|f5O2Q5{g02baS5}!~5%S5~!~D2!~J8!s+$=f0Q1]Q5d!#UX$6!~^4:f=fnO7!#9>/!#^<%nQ5p!zP$7O2!s1'!#Cq%2S61O3O1!z{4<O4eS62!z{-?Q5Jf7!sw1>O2Q61O3!se4?!se$3!se-EQ5IQ!#B~+Q!#^e$4`Q4`f<!#Bq%4`Q!#Bk'4X!#Be9!|<4!#Aa/!#BX<5Wf2!#BB,!s2FO4S64!#;oC!#B285[Q5yO7S65!|i+!#@>D!z<%!u^&4SQ5a!ys&0!ys$O2S66Q!#?a6!#8]&f=O3!#?024`!#?&-Q5fQ3n!#>}%6!y#$hQ4`Q67!w'@!u~E!u_-4I!u_P66Q4RQ1OQ!#;G'7!#;G>!ub,fn!#An0!#;5%!#;#DQ5rQ2M!#84$n!#84>DO2!#81?E!{M$8!{M-!#MO'!#8623GQ41g02c>S69g02cjS6!#LT%dSS6;!s1%e<Q1nQ2t!$oy%S6<g02e]S6=!sj$lO2S6>O3Q!s6&kO2S6?O3g02fFS6@O2S6A!t9%Q6A!x4'!#;`$!|=1!|C02!s6EWO4O4O4f1!|,,S6B!#:F`!#Jx$2Q1U!ub%C!#7]06D!#:VC!}2:yQ6DO7S6E!#:u|6C!tu&Q!#:m94O6S6FO7S6G!~`,y!#9zQ!#9l,5a!~p&5`O2S6H!|?$|f4O2S6IQ5{!#9@E=f0Q60Q5dQ5ef2!|N$6S6J!#37/!#8,/G!#8,%S6K!{a4HO4eg02g2!{`%O2S6LO6!s$'g02gSS6M!sY/!#W/%8Q5LO3O4S6NeQ6Ng02h[S6O!sm$!t1'PQ5qO3S6P!s['H!s/'!#Wv'!#Xi&!#YK+8!#WZ+!s$%S6QO3S6Rf0O4Q!tZ+PQ5qQ6RO4S6SeQ6Sg02ijS6T!uq$=!#bN%RQ2OO2S6U!$_/9!sJ&QO2S6VQ2VO3S6W!sG6YO2S6XQ2^O3S6Y!sG6!x;$ZQ2aO3S6[!sG6dO2S6\Q2fO3S6]!sG6hO2S6^Q2iO3S6_!sG6kO2S6`Q2lO3S6a!sG6nO2S6bQ2!w9$c!sG6sO2S6dQ2vO3S6e!sG6xO2S6fQ2yO3S6gQ40O2S6!tg$iO2S6jO2S6!tU$lO2S6mO2S6!tC$oO2fgQ6TQ6WQ6ofc!s1$YQ6nf_!s1$[Q6mf[!s1$]Q6lfW!s1$_Q6kfS!s1$aQ6jfO!s1$cQ6ifK!s1$eQ6hfG!s1$gQ40fFQ2N!#4n$!s$1!u@,!xW$Q!#La'R!#La~!#LaR5d!#LaMP!#La'P!#La'P!#La-P!#La-6pQ51!$iU&!v&+V!v&&6pQ4gQ52O1S6q!sL4X!sL+g02jES6rQ51Q5;Q2]!#7u$s!sY4Z!t#1AO1S6t!sL4\!sL,5;Q2eO1S6u!sL4^!sL16O1S6v!sL4`!sL01SO1S6w!sL4b!sr1pO1S6x!sL4d!sL,6rQ6t!sR$u!ub%y!sT4f!tH1!$so'6z!sQ&40!$#R4O2S6{eQ6{eg02kNQ6!wy$RQ3Gg02lWS6|!#>e$m7S6}O2S6~g02n@S70Q1nQ6}Q2MQ51O4Q3GQ6~Q!s=+1SQ6q!s=52XQ6s!s=6_Q6t!s=6cQ6u!s=6gQ6v!s=6jQ6w!s=6mQ6x!s=6rQ6y!s=6wQ6zO4Q3HQ6~!{f9S71O3S72eS73Q72Q6TQ1OQ1ZQ1]p!$~R0!s%~!s%O|O1!s$AS74!sIC!s$AS75O1S76O2S77O2S78!v1$!%/H'UO2S79Q1]Q2UQ!sM%:O2S7;!sM0!%I0,7<Q1]!#5J+!sY%=O2S7>!sY'd!sH$c!sH0?O2S7@!sH'f!sH$e!sH0AO2S7B!sH'i!sH$h!sH0CO2S7D!sH'!%D~$!#6>'!sI%EO2S7F!u21!%&g'2S7G!s[$!%0#+!%$0$!$J>$7HO2S7IO2S7J!sh1D!sh-K!sh$D!sh2x!sh%LO2S7MO2S7N!w,1!#f{&Q!sN%OO2S7PQ1]Q7OQ1GQ74O1S7QO2S7RO2S7S!#;}$7TO2S7!wi$VO2S7WO2S7XO2S7YO2S7ZO2S7[O2S7\!{Q$ZQ77!#\Ag!#fo^5wO7S7]!sg,C!#Y`P!#Fj$S7^!u:0!#dk&f4O2S7_Q5o!#XvFS7`f0!#eF$!~^8!%$m&!%1r57!%Q-'7b!#l35S!sK%c!#l3&7dQ7cp,1Sf@p+01MO6!#Gp0!w[~!w[D5w!#L3@!#kG17a!#k0&!#ju'O7S7e!#qOK4D!sp'!}I$f!#O&&7g!xxW!xu5f4!#ja'!wl+O2S7h!#V0$!tD%i!#_-JZQ!x&AO4S7jQ6TQ7;Q7[!s/$9Q7:!|v~!|vG!wI@!#pV$NO2Q4?!#fz+Q!#e#-!#R5Eg02n`!y002TO2O3S7!y,+!x=h!x;$Nf1O2f4O2!#6/&=f2!t>$S7l!#ofB!x:,X!x:'2sp!x;%N!}?~!}?t4A!}+2!wtI7kQ4DQ!|v+!|snf1!|k&Q1]Q7l!|i$!wRKQ!wRCO4S7m!|^$>Q7Z!s/$<Q7=!wi~!wiGt!|52C!{Kk]!$B\%!{K$!#:]Hf0Q1b!ve%!#BO'!vi%L!vi1S7n!vU+!s%%!tM,!#bM&Q69Q!#bC&oC!s-&l!sH$SO2Q!#b$$:Q1n!#b-&jQ3kO1O2Q6?O3S7oO3Q6@O2S7p!sw&7p!#b3-S7q!#b68!#k7&4!#jw,!s2/!$/FB4O2S7r!sY/S7s!st3!#c%/4Q5VO4S7t!t81O4S7u!yPD]!#bGC!yr\u!#aV:6O6O7S7v!#8\}uO2S7wQ4?!#eA&8O2S7x!#c?A7O6S7y!{v/!uhQ!s|98O6S7z!#?{Hg030US7{!s4$FQ7x!#X6$!#5}8!#?H$O8O8S7|!#x,P>4__x4!s4$>!}{%i2?4__p!#l_$?i2@4__p!#t3$@S7}!|y95`!#xT+4!#xT$7~Q5{O2S80!#J-'f4O2f6O2S81!s:'u!s:$8O2Q1Of:!#@o%4!%m2$f5!#7&$!#71&f5!#70,S82!#fm4S83!#3a?>!#3g$!s+$?!s+$@S84f0Q1_Q1zQ1]Q7c!#yS$85!#4/&!#MK+!#49&5f@fqp+01G!#4B$<S8!#801Q6TQ7@Q7YQ6TQ1dQ7?!$3T~!$3T'!{v@F!#AL0!#88ZS87Q!#82/PQ!$Jx$!#8'CS88f0!vt'c!#7}',3PV2!$1&0S8!#@@%Q7}Q!wf%dQ1zQ!w[7c!w[8KO<S8:!w[6BQ7X!w[$fQ7A!t3&87Q!ti/e!ti-HD!ti4;!#9i>!#8[4!#}&=7s!#|d/4Q!#7`58<!#7`~!#7`&!#7%~!#a,&2S8=!#7-+2WO2S8!#u>&Q!#6k]!#6PJQ!#6K'8>!#6KI8?!#A:S!#6C%!#6;$!#63$!#60;80Q!#5_+!vD%!#5d'!#548@!#54Rf0Q1fQ1~!|I-!#Za+e!|I3Fp+01JO<S8A!|I6DQ7W!|I$iQ7C!}V'^Q!#Vj+!$At,!$=9'8B!tF'h!#CO-I!#Kf~!#KfU5lO7S8C!xs2!#Jmg5nO2S8DQ!#TILi!vQGO4S8E!w^$FQ7V!w^$lQ7Ef7!#4M>!vy&!#G>/!#Fv&!tu$F!s:1mO2S8G!s:'>Q7o!#q#%6@O2S8!#z0$1Q8H!$&ED!$&'17rO4f6!#G5M6O2!sV0!s22!t,06!sZ&5O2O4!sF/V!s]/!#6^$I!#G@~!#G@D7z!#5OE!#55E!#6S$ZO2S8J!s4'RO2S8K!$It%!#F|$7O2S8L!#>B3!#8Bm>Q4?Q8K!#H/A9O6!unb!t7&J!uBa!tm::O6!#9KI8LO3Q4D!#9@A!#9D$M!#9DTi2A4__x5!s4$Ai2B4__x!sT%B!#9`J!s%%7~!#Hp+6Q!$nE+f5!$;^%!#Ht+6!#H`&PQ1[f5!s6$4!sG/!y\$Nf;O2Q8NQ1Of>Q1]Q1[f6f7!#I#/7!#Y16!s+8S8O!#:zEA!s+$B!#;-8lQ28!#;-+25Q22Q1q!#p9+!#;-+Cp+01Dp+01Ep+01HO@S8P!#;85JQ7U!s/$GQ7I!#d$~!#d$a!#R?%!#cx9C!#c6mu!#ZiUz!#I'2!#:n$G!#c%~!#c%x!#FO%yO2!#c1Q!#m4/H!se,!#c9py!},'2!t3$!wfKv!wfH!{y&NQ7T!s/$KQ7M!{y~!{yc!#K2%!{y~!{y'!#I/%!{~U~!#H`2!w>%F!{~~!{~~nQ1}!{~aL!{~{}!{~-L!{~M{!wfH!{~&SQ40!s/$PQ7R!wz33!$Op_!{{QCQ6F!{Q]!ve-66!$#a%3!{<E=f0!#<h'f@fq!#Y&0!v,~!v,C6FQ4G!zLXQ!zLY!v_3f3Q4Q!z<+Q!z<B=!#SQ%YQ7cO2!vn;O4!$Bj'S8Q!$Bm4!#C-&g0318S8R!$Bo%S!$Bo~!$BoR7OQ!$BoLQ!$Bo'Q!$Bo'Q!$Bo-!&>H$!$Bo%8SQ50O2S8T!#wg$8TQ76O!%7t&!$3a&8RQ8SQ52O2S8U!sO&U!sO>3O2S8V!sO&V!sO>4O2S8W!sO&W!sO>5O2S8X!sO&X!sO>6O2S8Y!sO&Y!sO>@O2S8Z!sO&Z!sO>AO2S8[!sO&[!#?y$!sO8BO2S8\!sO&\!#7J$!sO8CO2S8]!sO&]!|M%2!$B~:8^eQ8^eg032=Q8!zF$6|g033GS8_Q1nO2S8`Q70Q!s4$Q50Q76O4S8aQ3GQ!s@02!s@&b!s@43!s@&c!s@44!s@&d!s@45!s@&e!s@46!s@&f!s@4@!s@&g!s@4AQ7HO4S8h!s@4BQ7LO4S8i!s@4CQ7QO4S8jQ3HQ8`O1S8k!|/7S8lO2S8meQ8mQ6T!|p$!wX'!|E+S!|E+S!|E+S!|E/!$74$8nQ3kf0O6S8o!x/&oQ1GQ1sO1S8pO!$a~$122S8q!t4$!t:O8!#|@'!t0%r!t0&r!#=,%!t$'s!t$Xl!s{%t!s{&t!s{2u!s{Xm!s{%v!s{&vQ!uz1w!$?J$8xO2S8yO2Q1ng033fS8z!t',f0!$cx%2!tN/g035?S8{!sN1S8|!t9&|!t90eQ8qeQ6TQ8sQ8y!t5%6RS8}!u0,!t5<7kS8~!sN1S90!t5%90!vE0eQ8s!t5%uQ8xQ1nQ8}!v0,!t09Q8~!sI1S9!&Q%%91!t'3u!t'%w!#uU%8zQ8n!s|;{!sB&S9!$0K%92!v13we!$W/,!xN2g039>S93!#;7%U!#;7~!#;7Sc!#;7M!z]=!#;'&94!}k%3S9!&aJ%95!vI0!{a393Q94!}B-3S96!s_&6!wy0!s_:l!sZ%7!sZ&7!sZGm!sZ%8!sZ&8!to1!#8k+S99eQ99eg03:D!x'&TQ!%C~~!%C~ZRO1O1!x7NR!x7+R!x7+R!#7%-R!#@H,Q!#8\13kQ8p!s=6!x2%Q1}!sB6l!s=9m!sp%!#9C,2S9:eS9;Q9:Q6Tg03;NS9<!$f^%TQ94Q70g03<WS9=Q35g03=^S9>Q!%C3$2MO3S9?Q3KO4S9@O4S9AQ1OQ!sh3Q!sc$Q9>!%Ar&AO3S9B!s^&CO4S9D!xw$Q!%@Y/1OQ4!yb%!$KG$2M!$JO&9E!#3@%3Q!$Ny$9E!#t91!$K>7!&xd$9F!sm+GQ9Fp,1SfBp+01O!#Sz~!#Sz;!$J:J!$K/12MO2O3S9HQ4?Q!%5w+!#S:e7h!w:%f2!%_,$9!&^W$!#S7JZQ!vuAO4!%5]1!#36'1[Q5pQ94Q51O2S9J!%S_&!t\$Q9J!xo,O2eg03>eS9KQ94Q9?O2eQ35p-0g03?kS9L!z1'@O3g03@HS9M!zR-g03AMS9N!sL-S9OO4Q!sv&OO2!%SW,101eQ9AeQ6TQ!zg$!z3$!u%$3}!tn+!#3c+A!%ZE&!yW~!yW/]!#R7I>Q4?Q9H!yAo_!#89&I!y7L8B!y7%!#zw+!y<$K!}3~!}3=!#~',!}3O3A!$U<'!}0o8D!}0+!y[+!},Ki!vtG!&i4,!||-7O2S9P!#3X$!||+P!tQ,O2e!|#'B!|w+Q!|r,CO3Q!|m0Q!|h,CO3S9Q!|h,Q!|h6D!#CS&g03Aj!sn/3GQ6|!sq%O2S9RQ9@Q3GQ9RQ9CQ3HQ9R!$Ge%9SO4S9TeS9UQ9Tg03C4S9Vp,2fxQ1Fg03DAS9WQ4iQ3GQ35Q3K!s/34LQ3HQ35!#=g&S9XQ3GQ1?Q6}O1g03EMS9YQ57!#>M%!s>%Q9YQ5D!#>K%!s9%!t`'ZQ71Q8lQ9Sp+01VQ!#@Q~!#@QTT!#@QBS9[Q4a!#@R+T!#@R'T!#@R'T!#@R-!sx$O4S9\Q4cQ32!%c@%UQ34g03FSS9]Q5;Q38O1S9^Q3GQ6}Q4g!#@T$!s4,!$MO%!s9'6q!sB-m!sP0n!s40o!s40p!s40q!s4+5!s=-4h!s=,7!s=-j!s=,F!s=-l!sy/4!tY04!tY04!tY04!tY,6s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s|-y!t20z!s40{!s40|!s40}!s40~O!xr$!zu$3!s$aS9_Q3Hg03G]S9`O1Q3jQ5CO1S9!#ZN&!#ZW'!#ZF'!#Z5'!#Y|'!#Yk'!#YZ'!#YI'!#Y8'!#Y#'8jQ!#GR4!$ht$75!#Cq$b!#G_<!sB8l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=84h!s=9i!s=9j!s=9k!s=9!us94!us94!us94!us94!us94!us94!us:s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=%!#a@8!s$cS9!}A$9=Q9?!s/'BQ3HQ9=!#:n&dQ3H!#<|%9=O2O1S9e!sH'Q3GQ6|!s%'}!#f;$9fQ8_O2S9gQ6}O2S9hQ70Q!s4$!s/$fQ8_Q70!sV%!#P$$O4!%D5%D!uw%!sYB1Q1YO4!%Uv%7O4!t]$h!u#'iO9S9jQ6RQ4K!#h$$HdS9kQ42!%::$2S9l!s|$!s9+Q!sU$O4S9mO2Q2:Q9lg03InS9nQ1FQ!#?#$4LQ9XQ9Zg03K0Q32!#=}$g03L=Q1nQ9[O2Q9SO5S9oQ3!%;M%8Q9mO3dQ4Mg03L]S9pQ16!%jl$6f1O1Q!%-l%6f2O1f1f0!%k@+3M;S9qf3f2O2Q!s/$1!#O_$r!#DB$!sN%Q9q!&tc$!s/%0O2!sh&6f3O1!sA$!$Wz%S9sQ9r!sB&4O1!t$$!sB&g03Mef2!tO%f0n20!#C1&12!s-%0i2C2b!#T&$Ci2D2b!%TC$Di2E1n!s1$ES9tQ!uW49spB112C!s+$D!s+$ES9uf0Q1<Q33Q2PQ3!yj$vQ4KQ1nQ32!wI%!uR$!sK%!uT$Q1<Q9vO2O3dO4i2F1HpB212FS9wf4f3!u4&L!%|E-g03NIS9x!#\B%W!#\B~!#\BR9F!#\6MU!#Bb'U!#Bb'U!#Bb-U!#uX-9yg03OOS9zQ9jO1S9{!yn$1OQ!&{~&Q!&{y$3PTS9|g03Q]Q71g03RfO2S9}Q9{O2O2Q3KO3S9~!%6N%!%~H'Y!zH&:!#Kd-0!w6%SjS:1!#I@%VQ9yQ9jO4!&$m4W!#DS%V!&$m$:2!&$m,!%7[$!u;$ToS:3!u;%:4O2O1g03V2S:5Q9y!se$g03W:S:6!sJ&7O3!&%3%!#b8$!zV$1!&J81!x~+X!#bB~!#bB[V!#bBQV!y2+V!y2+V!y2/V!y2/:8Q!x}0!xL5Z!xL'9!xL2Q!xG+WQ:8!xG:X!xG&W!xG&:!xG4:8Q!x:%Q:5Q:8!sv&!x$9!&/J@Y!t:&!'-:$S:;!&/J-9!s@,!&/1OW!vL$!&/-=[!&/-;:<O!&N}-!z+2Z!z+~!z+]X!z+RX!z++X!z++X!z+/X!z+0=!z+C\!z+'>!z+<YQ:=!z+:Z!xp&Y!xp&?!z+5=!z+/=!sv&!z+3!wo0[!wo~!wo]Y!woRY!wo+Y!wo+Y!wo/Y!wo0@Q9{f1!wo52K!#?_$!wu&]!wu'A!wu<ZQ:@!wu:[!wu&Z!wu&B!wu+1!wu'@!wu/@!sv&!wu1!~sA]!t2&!'/p$S:C!~s4\!~sU!'1/$:D!~v?!'0D;S:E!~v0!z#+]!z#~!z#T:D!ysN[!ys+[!ys+[!ys/[!ys0FQ9{f3!ys86!ys-`!ys'G!ys<]!vY&^!}Z~!}Z]\!}ZR\!ve+\!ve+\!ve/\!ve0H!|e:^!{Y&]!{Y&I!{Y+4!|e'H!|e/H!sS%!|e3!wc57!wc-a!wc'J!wc<^!wc&_!wc~!wc]]!wcR]!wc+]!wc+]!wc/]!wc0K!wc:_!wc&^!wc&L!wc+5!wc'K!wc/!w3$^!wc1!#5H@a!t0&!'7,$S:M!#5H3`!#5HT_!#A=Bcf1O2S:N!#5H8O!#5H/!ym29!ym$:NO3S:P!yd<a!yd&b!yd~!yd]`!ydR`!yd+`!yd+`!yd/`!yd0Q!yd:b!xZ&a!xZ&R!xZ+8!yd'Q!yd/Q!sS%!yd1!w+/b!w+&c!w+~!w+]a!w+Ra!w++a!w++a!w+/a!w+0S!w+:c!w+&b!w+&T!w++9!w+'S!w+/S!sS%!w+-!}hAe!t-&!';>$S:U!}h4d!}hU!'<U$:V!}k?!';j;S:W!}h0!y6+d!y6&e!#@:~!#@:SV!y&Nc!y&+c!y&+c!y&/c!y&0X!y&:f!wz&e!wz&Y!wz+<!y&&!vG%f!|W~!|W]d!|WRd!vS+d!vS+d!vS/d!vS0Z!{t/Z!vE%!{t0!vl3g!vl&f!vl&[!vl+=!{A$8O1S:\!sH,O3S:]f0!z`$2!su&!s[3!wI+g!wI~!wI]e!wIRe!wI+e!wI+e!wI/e!wI0^Q9^!wI+!zH&3HQ9`O1O3S:_!wQ<h!wQ&g!wQ&`!vt+>Q!wI%!s@%!#3=&ef0O1Q:]Q9tQ!#fF'9Q:\!#f>&8!#f>29!#f>':\!#f>%!#f9$!#>Q&L!sM$8Q2Ng03X>S:a!s7%O2dO3S:bQ:\O3Q5MQ1=Q:\!sY$!u<3j!u<&i!u<&c!u<+@f0!s?,O3i2G1b!y^$GS:df1Q39f0O6!sx5i!sx&!'Ef$S:e!sx+?!#7K%!'F$&g03XaS:f!#8@=k!ss&j!ss&g!#8@3j!#8@Ti!#8@$hO2O1S:i!#8C:m!#8C<j!#8C&f@Q6T!|f'!vZ-!tk&i!tk-!'f\3@O4S:k!tz,2Kf@Q3>O2Q3?!%w6-!s>%BO2!uA6h!uA%l!#:[52KfB!#KN,l!uD9S:mO2S:nf0Q6TQ:kQ:mg03Y;!tz1!w/$f@Q3Jp+01df8Q4MO9g03ZMS:o!ts+!'h&$3=Q2NQ:a!s2%!zJ&pQ3EeS:qO2S:r!#3|/j!#;h~!#;hSl!#3pMh!#3p'h!#3p'h!#3p-h!#3p,g03ZkS:sQ9_Q:q!y_$1Q3?f<Q:qO1!~b$=Q3?O2O6!x/&:r!xw%!w#+A!w#'A!w#-A!w#&t!w#%uO2S:v!w#0k!w#~!w#Uh!w#Ni!w#+i!w#+i!w#/i!w#-Q!vz&u!vz&:if=Q:u!vz+:i!vz/vQ!~W$!&5R,fB!}3:B!}3;j!#OR+S:w!}33D!}3-n!}35S:xO2f1!}+$wQ:x!#OU$3Lf<f1g03\0f1Q3JQ3JQ4Mf0O5O2i2H2HrpB012H!s+$0O4O4i2I3A12pB212Ii2J3A10!s3$JO4S:y!sI%K3Hms!s<$K!#98$i2L4__rc!s4$L!st$Ki2M4Hinv!s4$!+Mt$2n211100001012!s/$0!#?3$Fi2N3Hf!t]%N!sSEO2H!'qj$O!sRC!#6W%!sL&0!sL-122000i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc!vE%Ui2V3Hs!v$%V!#KF5!&xQ09p!&x8-!&w$-ei2W2E!u;%Wf0O1Q3\Q4ZO1!&GI,!&pB%!&=P,!&=b'!&nl,3KQ5:Q!&nT/:z!$%Q'3S:{O3S:|O3S:}O3S:~Q!&Ya1:}Q!&Qv1:|Q!&QI1:{Q!&I4-!t/,!$y,3!%EM08GQ6;Q1nQ6<Q6?!}k$6@O2S;0!sP&;0Q!%E+6!&GXD!&X>96DO6!$JtB!&FmD!&Ea-!&X]R!&Ea0!&Wi&Q6HQ6IQ!&WoG=Q!&EB13\Q6K!&Vz4:zO4eQ!&D|-Q!&Dw9:~O3O4S;1eQ;1Q!&Dr$!&Db':zQ6QO3S;2!&D-5;2O4S;3eQ;3Q!&3>'78Q7\Q!%y0-!%oS7!%l#F7pQ7q!xg-!%i;E!xg95]O6S;4!w~+!%dRP!s+$!%U,5S;5!%U0;!&]4';6Q!%bqU;7Q!%b0E!%^c';5Q;7Q!%^,E!%]R@!%oD+!s/1!%P72oO2!}p,8F!}p+!}d/!w}-!%]XD!wa-!%Yh~;6Q!%Y7TQ!%XY<!%T,`!%SC/!w-8q!w-/!s:&pO2!w6DI!w6OM!w6ZA!s+$!%KJT!#5K'!%If`Q!%H~3!%/o3!%$3%Q!$|S%!$jH$9UQ9TQ!$V^+Q!$VY@3KQ!$VY0;8Q!$Uu3!$Su$!$SC5Q!$S>%:O1S;9Q9_!#Uf&Q9aQ9cQ9dQ!$Bg,9iO9S;:Q;2Q4KQ!$@o3!s@$O4S;;!$@o&Q!$@j1!tj%!$@J/;;!$@J$Q!$<Q<Q9xQ9yQ9zQ;!tv$<!$9a7Q9|Q9}Q;<O!$9M';=Q!$963Q!$910;:!#`W'!$8o7Q:3!tD&>!#Y0&!$8e%Q:6!s@&?!$8`I:8Q!u20;=Q!$5WB!tm/!$5=7!te,!$5=&!t]:!#Ct5!$4{0!$11$!#Ct&!$3n::=!u:5!$0eA!u:/!$0K7!u:-!$0K%!u:4!tL'@Q;<!$,Y,;=Q!$,<B!tL/!$+z7!tL-!$+z%!tL2!vX7C!vX4!$+`'!$'P4:FQ;<!$$j,;=Q!$$M?:H!u+0!#}A7!u+-!#}A%!u+3!t:,!#||>:K!t:0!#yp7!t:-!#yp%!t:0!v>7M!v>4!#yV'!#xF4;=Q!#x2?:Q!tr0!#t~7!tr-!#t~%!tr1!#t~0:S!sx0!#qr7!sx-!#qr%!sx-!uj7U!uj4!#qX'!#pH<:X!tX0!#mH4:Z!tX/!#jV%!tX0!s`%!#j<2:O1S;!{7$!#j<';A!#j<D:^Q;9!t=%!#g51!#fs/!t$%!#fs6;A!#fs/;Q;@!#fs&:!#fs2;!#fs';@!#fs=:!#[I&<!sj$dO3S;BQ;@!#fn';@Q!#e}$;!#e},!#ec0!#][$!wV+!#e^3!#eD0!sT$!#eD'!#d1F!#Zb$!sX+nf0Q!#W7$!uG$!#W0%!s+$!#W$%!s+$M!#UwGN!sLH!#Vkc!tl$!#@B$Q!s+$R!s+$S!s+$T!s+$U!s+$!#V8D!v+$!#V8:X2N!t`%Xf0O1n10212G12001021112P1112E!t8$G!s+$0i2Y4UIN!tj%Yi2Z4UPV!#[M$Zi2[4UHD!s4%[i2\4UST!#BR$\i2]4UST1!s4$]i2^3US!s3%^i2_3US!sN%_i2`3Hsw!s3$`i2a2Z!s?%ai2b2C!v7%!#YU$bi2c2_!#]%$ci2d2H!'hc$d!wC?!#\s$e3P2!%jC$ei2f3P2!&4A$f!s`+0!w}9i2g3P2!&4L$g!#\kDh3P2!w4%h!xY7!sS1i3P2!$YZ$i!sSEj3P2!s3%j!sSEk3P19!s3$k!sSEl3P18!s3$l!uWEm2P!uV%m!t#En2P!s~%n!sR=i2o3HL'!wm$oi2p5Vwr!'`#%pi2q3Vti!s3$qi2r6Vinlen!s6$ri2s3Va!sC%si2t3Vn!s3%ti2u3Vh!yf%ui2v3Vi!'_@$vi2w3V!#b}%wi2x3Vsl!s3$xi2y5Vlo!#`o%yi2z4V!#`T&zi2{7Vhshif!'aY${i2|6Vhmas!sU%|i2}3Vh!sq%}i2~3Vh!sa%~i306Vw!sP'30i313Vp!sP$31i324Vwsz!s4$2i333Vw!sA%3i343Vw!sk$34!$-%<fC!#7L&2!#7L,2O2dO3Q1=efB!~d$!~{/!'{W0AO1O1S;CQ1YO2Q:bQ1=eQ;BQ1=e!$}b0!sp&!#uT-!#hN'0Q:p!#iE60Q:t!#iE-;C!#sC+!#JX,!+Z$$:p!s/'tQ!+Y|$!#Jf%!#v'-fE!#v$:!#5:-354Lil!~Y$35i364Lai!s4%6i374Ln!s4&7i383L!wq%38i393L!w9&9i3:3LIN!s3$:i3;5Lstrm!s5$;i3<3LHD!s3$<i3=3LPV!s3$=i3>2LW!s2$>i3?2LS!s2$?i3@3Ls!{<$3@i3A2HLpB013Ai3B2HK!s2$Bi3C2HW!s2$Ci3D3HRI!s3$Di3E1s!s1$Ei3F1m!s1$Fi3G4reg!s?%Go").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_call : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (ds_strstart s) -> getr regs 9 = zw more -> 0 <= more <= 65536 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1c8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_read_buf) : word) m s6u_rom)
    /\ LREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw (W + (ds_strstart s + ds_lookahead s))
    /\ getr R 12 = zw more /\ getr R 1 = zw (addr! (AddrU.f_fill_window + 0x20c)) /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  ltac2:(KReplay.run1z (kr_t_FillWin6uB ()) [] "#,59p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng00S;S1Ag005OS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf2f1O;g006Zg0083S1C!sQ$O1g009NS1D!s5&f2O3g00:l!s6$f3O2g00<9S1E!t;-2dsf6O4g00b\S1F!u>$1O=S1Gf7g01P?S1HQ!vE$?\S1I!v3$!vX$JO1S1Kg01PbS1Lg03X>S1MQ15Q1KO2dO3S1NO2g01Q>S1Og00MJS1Pp,1p!v6%QO3Q!t>$Q1Gf8Q!t4$Q1IQ11!t/&RO1S1SQ1LQ!s}&S!s}&TO2Q1Og01;NS1Uf6O1O1!ss/9!ss1!x&$VO1S1W!ss-W!ss&X!ss$!sk$3g00@:S1Yg00@US1Zg00BUS1[f7O2Q1Zf7Q!uw&!s%>:!uT%\O1S1]!th$!s$$S1^O1S1_O1S1`O1S1aO2!wV$=Gg00>OS1b!t'41!t-71!s/11!za+cO1S1d!t@,!s<%eO1S1f!s<3g!t:71Q!sO5h!tc:1Q1e!sR1O1S1i!sT78!sJ1j!{UB3HFWO<Q1YQ1ZQ1j!sJ$O2S1kQ1Z!s3$g00A1S1l!t:'!uu&m!x]'!s%/!sB&n!tK'oO1O2S1!sw$q!wE$ANQ1bQ1gQ1hQ1iQ!tmR[p,1SO2S1rQ!yD$C3S1sp,1Sg00CPS1tO2Q1p!xX&DY!t9Zg00E`S1uQ1[g00F<S1v!|U&2S1w!tW$sQ!s:'g00GES1xQ1mQ!~w+O2S1y!tZ&S1z!t]$Gb!up`g00HjS1{!tX,|!tX'!s:&Q!tA+!t>$J1!t>cK9S1}!t>,~!t>'!s:&Q!uk&D!uk,20!tP/L@!tP`Q!#4l'2S21!tK'P!w=+NQS22!t>/OZ!uhcPbS23!sI$!tD%4Q1uQ1sQ!s;+g00QhS25Q1Ag00SYS26g00U3S27!u|'!s_$8!xk'29!ti$VL!y3,!vP,!s,$g00Wd!u/WS2:O4!u4'IQ1]O1S2;!zC02<!sC$!tH,IQ1_O1S2=O2S2>!ti$Xl!ti<Q!t023!sH/O2S2?!s@$!s8'Q1aO2S2@!s}$ZDS2A!t$C!w=&[[S2BQ!va-S2C!sk$]7S2D!tmI[g00^NS2E!sn1FO2Q1uQ2FQ1lQ!#4c%9O1S2GO2S2HO2S2I!t9$_kS2J!t~FsQ2CQ!s}$28!s_$aE!s\7fEfBO4Q1FQ1AQ1CfEO1!w`-3g00c6!s^8FfC!s^+!y~'dMS2KfFO1O2Q1y!sd$eh!sd8GfD!sd'g00g@fG!~v%3g00h`!sY8HfE!t?4j7S2LfH!t?%!u+0kP!sk8IfF!tF-ljfI!|:$nES2M!z>23O1O!#A_$nb!sr8JfG!vX,DfJ!z303g0109!s^8KfH!u?311PS2NfK!u?%!sk02i!sk8LfI!u?,14CfLO1Q2M!{K/!u:/15a!sm8MfJ!zY017<S2OfM!tW%uQ!s2%Q2G!#4i$18[!sm8NfK!sm1:3S2PfN!sm%ZQ!s2%Q1U!s9%!sq$<k!sq8OfL!}$,1>DS2QfOO1!sY$?!wO9PfM!{[+1UfPO1Q2QfP!zE'2g01A!wQ9QfN!u-1BPS2RfQ!uu+!s2$Q2H!u&&D0!sm8RfO!sm1EGS2SfR!sm+!s2$!sm,F!wS9SfP!sm1H8S2TfS!sm+!s2$!#3#,:!#54$UO2O2Q!#4t8fTfQ!vn'Q2BQ27fT!#8K$Q!#4`8fUfR!tT-Q2EQ27fU!#4T$V!tW&V!uB&Q!#498fVfS!wX+!tC%VO1O1!ss&V!tO'5!{i$6!s:-!v=$IW!s{8WfT!v=1JnQ27fW!ti%W!ti&WQ!v-%g01LK!sn8XfU!sn1MdS2XfX!zk+!s2$Q1mO2O2fTQ!#M,3[!se&!#Jv&\!#Jv,8O1S2YQ1LO3S2ZO2Q1Op,1S!#KO$!sZ7m!sR&[!sR$Q2M!t7$!#GW3cO1S2\O1S2!#J[%S2^O2S2_O1S2`!t';!sk%!vz$S2a!t8&b!t8%!#Eg$!t7-1!#I;,!s8+RO1S2!tK$dO1S2!#IS1S2fO2O1S2g!tP>1!tP+h!tP&i!tP&!wc'O1S2j!u:AJ!sL%k!sh&l!sh&I!#IE,2mO1S2n!tXA!sn&o!sn&p!w<&GO1S2q!tQA!v%$rO1S2s!sd&t!tT&!tG$u!sd=!v_%v!s\&w!u20!w,%9O1S2x!tj%yO1S2zO1S2{!sy>]O1S2|!sy&}!xA'!vr,g01RC!t,&!t$%O1S2~!wu$30!#Ru-!v@1!y{$31O1S32!t+%33!u#,!w0%34O3O2!s$1g01RaS35Q1=!s%$Yg01S;S36Q1bg01T?S37p,2fxf^!t>$;!{I42!#Ne3!#Ph-nO1S3!#Y1$39!zD1!s$,S3:!u&&;f]g01UAS3<O5Q!tI'0!tI71!s+32y!t&9=!t&&>f]Q3<O5!wd&!~}30O4S3?!x#00!w%'K!si&@O2Q1QO3S3A!sO9S!sO&BO2S3C!xK'!#O2%!#;/%\!#;/$\!#67$!#3i30!yD-!xC$D!sz&EO2S3FQ1Of[!s[?!#Gm$!sX$G!xp,!vR/!s//!s5'!wc?HO1S3IO3S3J!tC9W!t>&KO2S3L!tp-6Q15O1S3MQ1Fg01VMS3Ng01XSS3Of0g01Y[S3PQ3MQ3GQ!s/&B!s/'E!s/&!uP,dO1S3Q!t;$g01Z;S3RQ3MO1S3SO3!s$%S3T!{;$Z[S3UO3S3V!t~,2f1O2S3WQ1Gf`f1O2O3!#`V$i201rpB1120!|+1i211RpB0121O2f0!sq,^Q!#8t>_Q2[O2Q!#8/3_Q2bO2Q!#6u3_Q2iO2Q!#6K3_Q2lO2Q!#5s3_Q2pO2Q!#5P3_Q2tO2Q!#5&3_Q2wO2Q!#4G3_Q2}O2Q!#3^0_Q33O2Q!#336!sc0`!u[:`!u[:`!u[:`!u[:`!u[:`!u[:`!u[:`!u[7`!u[;Q!#5a,Q36Q1b!#44'bQ3;faQ!#4H13>!s:&!tE%!#3H$!~}/!~e;`!~e%`!~e7!~E%_!s;'!}-/!|n%!sA%3MQ!{F+!{=%d!{=/!{87!{37b!x8:c!x8:c!x8:c!x8:c!x8:c!x8:c!x8:c!x87c!x8<!sa/d!uA:d!uA:d!uA:d!uA:d!uA:d!uA:d!uA7d!uA9!zQ>fQ3;fe!zQ6e!zQXd!zQ%d!zQ=c!zQ=c!zQ:h!zQWf!wv:g!wv:g!wv:g!wv:g!wv:g!wv:g!wv7g!wv:!s_/h!u#:h!u#:h!u#:h!u#:h!u#:h!u#7h!u#7!yu>jQ3;fi!yu6i!yuXh!yu%h!yu=g!yu=g!yu:l!yuWj!w\:k!w\:k!w\:k!w\:k!w\:k!w\7k!w\8!s]/l!te:l!te:l!te:l!te:l!te7l!te5!yA>nQ3;fm!yA6m!yAXl!yA%l!yA=k!yA=k!yA:p!yAWn!wB:o!wB:o!wB:o!wB:o!wB7o!wB6!s[/p!tK:p!tK:p!tK:p!tK7p!tK3!xe>rQ3;fq!xe6q!xeXp!xe%p!xe=o!xe=o!xe:t!xeWr!w$:s!w$:s!w$:s!w$7s!w$4!sY/t!t1:t!t1:t!t17t!t11!x1>vQ3;fu!x16u!x1Xt!x1%t!x1=s!x1=s!x1:x!x1Wv!vf:w!vf:w!vf7w!vf2!sW/x!so:x!so7x!so/!wU>zQ3;fy!wU6y!wUXx!wU%x!wU=w!wU=w!wU:|!wUWz!vL:{!vL7{!vL0!sU/|!sU7|!sU,!vy>~Q3;f}!vy6}!vyX|!vy%|!vy={!vy={!vy9p+01A!v|W~!v56p+01@!v8,f|Q!$9TT!sj$f~O;!#aQ$[;S3X!$#4-!u#$!su%!sp'+01@O9!sV%\AS3Y!#_K&!t&-+01AO4!sJ%]MS3Z!s8$!#je+jO2S3[Q1!#C#%!sF&!#ip$t!s:0!w\-y!s?2{!s?;!$,8&20!s?2!$++%Q22!s?$g01^RS3\g01_Z!vR3dsO4S3]!vo&!uG$!xo%<g01`eS3^!wO$@!sG%f0O1g01a>S3_Q1?O1S3`O3O1S3aQ!sP++01Cf1O1Q!sB%!#]3&21x!xu$2!wY,A!z3&!s$0!{a=p+01DQ3;!t0$!{g5!s=,!{jRp+01B!{m$!s0&!{p:!u%'!{s9!sD,!{v8F!{vN!z[5C!z[4B!z[$Q!zV;D!#s,$!y&%DQ!zD4D!zD6D!zD;D!zD;D!zD;D!zD4Q3\Q!y~/D!y~'Q!yR2F!yR4!yM3D!yM7g03]<!vU3E!vU++01Dg01biS3bg01cDS3c!sTAO8!|J%dPS3dQ1b!sH'p!v},g01e\S3e!sD<ffS3f!sD<h0S3g!sD'!vO+!#4w%1SQ27!ud'6g01i<S3h!sr,2zp!sG-4!u}'f1O3O9g01jFS3i!t',!#vn$2^O2S3jg01kIS3kQ!s%7g01khS3l!#jT$mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3!|X,O5g03^G!vq3F!vq/EQ3bQ!w=5!sJ1!w=$Q!w8+F!s?,!{7%e!s?;f!s?;!w%'F!w%<EO1O6Q!v|+F!v|/E!v|02O3O9Q!vw+F!#zg62r!#n3+tO2S3uQ3o!#3c%E!vH%2H^S3vg02I?S3wg02JHS3x!s{&Gg02KOS3yp+01Hg02LTS3zQ1AQ3PQ!#95%!s0$Q2_!s/&!}n+!s5&{!s51}!s51P!s50!$<e'!sE'!$$D'!s6&D!s62U!up$!s6'!uL$!sq'Q!sA+RQ!#5c$!s$9g02M1S3{!s0$N9S3|Q2K!sb'2N!s0+L!s0+6!wU&F!vx$4g02O?S3}O4S3~O3S40g02PDS41g02QMS42Q!{E:!s%UsO1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KQ2^Q3sQ!uG+!s=%LO1S4MO1S4NO4S4OQ3PQ!y_$RVS4PQ3Ug03_US4Qg02jES4RQ4NQ!v3;!so%SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO2S4[Q!tB%\!tB%Q!t=&2S_S4]g03`GS4^g03aPS4_g02TQS4`Q1[O1Q4NO2S4aQ4_Q4[Q4`!#}l,4bO2O2S4cQ!sS&O4S4d!t1'1Q4KQ3tQ3o!v#-!ta$eO1S4fO1S4gO4S4h!tc/Q4QQ4RQ4gQ4[O2S4iQ4[O4S4j!sK1]Q4^Q!td&iQ!tW'k!tW/lQ3RQ3wO1O3S4mO3S4nO3S4oO3S4pO3S4qg02[\S4r!}z'Q3jQ!#5u,!s/+f1g02X^S4s!}n01AQ1F!s8/f0O3i231zpB0123Q1Lg020@S4t!~g$Rg020\S4uO1g021HS4vQ!s3'hS4wQ!#HN$S4xg022FS4y!}F$g0266S4zg023HS4{!s;'43S4|g024RS4}Q4}g0252S4~g026ZS50Q1Ag028OS5!ty%3O2S52g02^GS53Q52!}H$92S54O7g02:\Q!t'&Q4~O2S55g02;>f0f2g02<0S56Q3Ng02<JS57O2S58Q1F!s9&jf0f2O2Q57O3dg02=V!tB$[f1O3O4S59i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!vh$7S5:!w4+f0f0O3pB1!s>$;f0!#:m+1i287__arith!sm$8i29;liafast_de!t9%9g02>NS5<!x8-!$;#$xQ2Yg02^nS5=Q3s!#@@$S5>O2g02_NS5?!sY,5>Q1LQ!xH%!s%/3PQ4ug02c>S5@g02cjS5A!wQ%e]S5B!sJ$qO2Q!s<$Q!s7&pO2S5C!s:1oO2S5D!s:1nO2S5E!s:1kQ3lO1O2S5F!s9'lO2S5GO3S5H!#7d,fFS5IO2Q3R!z5$O3Q!z?,\gS5J!s{$!s+3g02]ES5K!y0$f5Q!zf%4O2S5LO4f5Q!sA&!s221!sp5!sD'f2!sk&5O2!sh5!sP0!s6'!sV%!{$$M!sW/!s$%Q!|8,2dS5N!{-,|Q!|%$Q4~Q4z!s=8!|6'`1S5O!tI$!|<$2]O2S5P!s4&3!v}$Q!vd$7hS5Rg030US5S!sb%7ES5TQ1AQ1mO2S5U!s\&1VO2S5VO3S5WO4Q54O7Q3_Q4}O1Q!tsVQ!t2&[O2S5XQ5RQ5Q!s}&S5Y!t$Bg025RS5Z!tDV!t9%!v4%cO2S5[!uC'!s^A[!s^$P!sS&!urE!tkYg029RS5\Q52!v'+]!s[B!xV%2Q5WO3Q5Rg02:9S5^!s<$UQ10Q1oO1O3S5_!sy+`!u6/!vd]!tr,a!sVB2Q5\Q!tb,;O3S5b!vj+O8!s$%Q55Q59!#6R$!#6F$!#6=$!#65$i2:4__x!#Q\$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=Q!#5&11ZQ1sf3!~S%c!$]t$f!{y$dO2!$FS$f5!#^k%!s3$!sO$eQ1Zf4!~C$2S5f!sD$uQ1[!}}%g!s|'!su&4O2O!$]H&Q1YQ5eQ1uf4!$H&%!#Pb'!s+5127!s+$:!s+$;!s+$<!s+$=f0!#F\%HO1!#G%%HO1Q2P!s:+!$H{+!#=Y&ffgfhf{O!vs%8!#9$$O3O6O8Q35Q4v!#Y9$5hQ5hQ!#VK%>Q5hO1S5ig02Y<S5j!#?7%H!#W`$g02`TS5kQ!#J<$IQ!#J7~!#J7WG!#J7-FQ!#J7-G!#J7DQ3{O3Q!#J,'G!#J,'G!#J,'G!#J,-G!#J,$Q3}O4S5lQ4KO2S5mQ2^O2O1Q3sO4g02Z=Q5hf0O2S5nO!#b8$Ag02Z_S5of0O1Q5kQ5lQ4NO2O3O2i2>2bs!z~$>O2eQ!#NX+Q3~Q4OO4eQ3vQ3wQ40Q4\Q4p!#=V23PQ4uQ5@!#<L0mO2S5pQ5HO3S5qQ!#</0S5r!#<2&Q!#<,9!#:i'3Q5MO4f3!#:[+S5sf2!#;y0!sA,t!#:s&!#6,p!#7:/S5u!sVBP!#8J+1!$oH%2S5v!#46'S5w!#5m'!#4~CR!#6x,vO3S5x!sn'!#4vA!#4n$!#4f$!wv,!#3t'2O2S5yQ1Z!$A]$O2S5zQ1Zf1Q1sf1!sE%{!#3J,!#381f0!~p/!#3+'!~p+hO4!~j/Q1ZQ5k!yk$NO2!s1'[O2S5|!z76\!z71dQ4oQ4sQ3NQ57Q3N!#_+&Ag03bYS5}Q3NQ1Af0!$G6+[n010!s#$20000S5~!sJ%g03c7S60!#dJ0!~-'O2S6!$_y,S62!sx<O2Q1[O3O1i2?1b!w,$?!tr&3U!tr/Q5}!sk+5~!s]+!sX%S63!|`&!|,&!|$,!{<%!#C+,b=!zzV!#A4$!uG,4Q53Q5X!yZ'6!yZ;!#Nc&!ut+O3g02ba!x~%f0!#JH&@7!#JH%!s7$@!ul81[!ul+eS65Q!wD8F!tn%6!t{/7g01nQS6!#MI%Q67Q3UO3!{$$!t&&61!zb'!s<06O2!sZ'2!sZ$!sJ%g03cTS69Q!t6/!wG%p-0Q!#5+;EQ5qO3S6:Q!#J&8Q!#4$Ew!#CQY5]g02aYS6;!sE7f5O6S6<!#BG,!x~@64Q5RQ!#3J,!#3LNi2A4__p!zy%A!vO05z!#@8+!x%$=f4!#@t%!xs'sf2f3O2S6>!#@$3!#?t6!~+$z!#3kAf{O6!#?Y/4O6!zA8!~Z$Q67!#3#<6?!zc,!z`$[!#S%+2S6@Q!zD,@Q57O3S6AQ1w!z:'wQ6A!yz+d4!se1!yx0!~G34x!#:SY5]Q!y&:3O6S6BO7S6C!z3,]!xYH!xE+!x<'0O!$SM$6DQ6=!wx4!wl&!wX+{O3!wV1S6E!wY2!wQ&@!wQ>FQ!wT-S6GeQ6Ge!sk-!#94$c!#9?+!#]V%2S6H!x/%!#9F1d!#9F0hQ4nQ!#]X-!#i-,F!#uu'FO1f0Q!#]U$!sB,1!#]V&!#Cp'!#YP$!#]R%Q4tQ5:Q5;!#Gm-O1!v3/Q5<!sv/!#Y<+Q5=Q3o!#Y7%6IO2Q5?!sP-6I!#4X5!#4[5C!#4d,!s/%pQ!#YD&oCS6!#WF%ol!sf$mO2S6KQ5FO3Q5G!#Er$S6LO3!#5A;!#C9A4!#C9$4!#C&,4!#W7/!uT$M!sG/!#XHA4Q5L!sx1S6N!sf1S6O!|TC!#R<FQQ52O3Q5RQ5S!s7$!#W<'JO2S6PO3S6!#V='6R!#7xCa!#8BZ!#E9HQ!#E%+6S!t9Z!#3I96O6S6T!#9CA!tT%TQ1AQ2=O2S6U!v:+VO7S6W!#UTB!#U#R0Q19O1O3!#U%Q!#:c-!s+$<!#:a51!#Ta+0O2Q5dO2S6X!#GT%1O2S6YQ5fQ1Yf7Q1Zf4!ui$!#S}1H!#S}[Af0Q2<!#SvA!#3W'!#Sw%v!#Sw:!#So-5iQ!#Sb2Q5mQ3t!#PF$oO4Q!#P:+Q!#P50g!#P5$!vL$!#P/6h!#6V0jQ4m!#P/3!#FV2!~9$6Mf1Q5MO4S6Z!}oa!#_O,!$sj&2S6!#_T'!#M~Hx!#M~+6[Q5x!yx,!#M{W5yQ1ZQ5{!#ZI$5{!y+0!#M_5Q!#@r=g!#M_5|!#;>&iO2!w\6j!w\1!#r1'!#MY7Q5}Q!#M3&!#Hh%!#Wj+6!vk$\!#Hb-]!#M$D!v,$!#L{,63Q!#Il'!#:m,6O2S6^!t&/_!#BC,_!#Ia4\!#Ia7^!#Ia+]!#Ia,Q69Q!t+/!#<&HDQ6:!#;A3S6`!z}8!s1%N!#WD-!#ju+!#8btY!{'BQQ5RQ!{`+!#gazQ5\Q!#Wr'Q6T!#K@Q!#Wr'!s/%vQ6[!#?X$a!#KY,!#7vn[f0O2S6b!#7N&Zf4f!$IQ'5gf6!#Km33Q1s!#eY&!#7t9!#7n@!#K}A!#7m,!#dd$8!#7k/!#L1A_!#G^=c!#L1-@Q!#HI36FQ!sJ-S6deQ6d!#H#4kO2Q!#Go9lO4eg02g2!#3c$O2O6!s$,g02gSS6e!sX/!$#f%OQ4qO3O4S6feQ6fg02h[Q3w!t,,HQ5lO3!sU'l!s/'!$$O'!$$}'!$%`'!$&t'O!$$A+!s$,S6gf0O4Q!t\+HQ5lQ6gO4S6heQ6hg02ijS6i!uq$!$Gd&JQ2ZO2S6j!$x89!sJ&[O2S6kQ2`O3S6l!sG6bO2S6mQ2gO3S6n!sG6iO2S6oQ2jO3S6p!sG6lO2S6qQ2nO3S6r!sG6pO2S6sQ2qO3S6t!sG6tO2S6uQ2uO3S6v!sG6wO2S6wQ2{O3S6x!sG6}O2S6yQ30O3S6z!sG533O2S6{Q34O3S6|!sG6@O2S6}!%%y$6~!sG6BO2S70Q1O!|6,O1O3S71!sS6KO2S72!$Do%G!sN%3Q4tO2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2fZQ6iQ6lQ7>fV!s1$nQ7=fR!s1$pQ7<fN!s1$rQ7;fJ!s1$tQ7:fF!s1$vQ79fB!s1$xQ78f>!s1$zQ77f:!s1$|Q76f9!s1$~Q75p+01!sU$71Q74p+01A!s4$3Q4tp+01@Q1L!#}3&!s$5!v-,!z\$Q!#p$'J!#p$~!#p$XH!#p$-GQ!#p$-H!#p$SH!#p$'H!#p$'H!#p$-H!#p$-7?Q4K!$KZ26k!vP&7?Q42Q4LO1S7@!sL4m!sL-RQ4KQ4`Q2fO1O2S7A!sT4o!sz1WO1S7B!sL4q!sL-`Q2mO1S7C!sL4s!sL1GO1S7D!sL4u!sL01!sr$E!sL4w!sr1zO1S7F!sL4y!ub07B!sR$~!ub%G!sT4{!sT-b!sD4}!v$1UO1S7H!sL3!~D%!sL&Z!sD42!sj1eO1S7I!sL&4tO2!s$;S7JeQ7Jeg02kNQ7?!{x&Pg02lWS7K!#X:$m7S7LO2S7Mg02n@S7NQ1AQ7LQ2YQ4KO4Q3PQ7MQ!s=+1mQ7@!s=52aQ7A!s=6hQ7B!s=6kQ7C!s=6oQ7D!s=6sQ7E!s=6vQ7F!s=6|Q7G!s=532Q4b!uE6KQ7H!s=6SQ4Z!s=6WQ7IO4Q3RQ7M!}]=O3S7OO3S7PeQ7PQ6i!x<$rQ1u!$I^1!s%~!s%O`O1!s$~1S7QO1S7RO2S7S!#E4$1!%Ms'_O2S7TQ1uQ2_Q!sJ%UO2S7V!sM0!#h>,7WQ1u!#7`+!sY%XO2S7Y!sY'|!sH${!sH0ZO2S7[!sH'~!sH$}!sH0\O2S7]!sH&21!sH$P!sH0^O2S7_!sH'4!u'$!#8T'!sI%`O2S7a!u21!%I['2S7b!s}$!$+U+!%G%$^!vE%cO2S7dO2S7e!sh1D!sh-f!sh$D!sh2_!sh%gO2S7hO2S7i!sh1Up+01I!sh%j!sh$!s8'Q!s[%kO2S7l!s[/!#97$2S7mQ1u!s3$!sQ&nO2S7o!t-0!#:`$!t-&p!v7$Q!t-1qO2S7r!#?y%sO2S7!s0$uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2!|Q$rQ7S!#mEyaQ6BO7S7}!#P#+a!#m&HS7~!#m,+6bf1O2S80Q6Y!#l~4S81f!#TN$s!~e8!%HN&2d!|O48!$4:&S83p,1Sp+01@!#mf0!v8y6B!#gCG2!#cq%82O!#gK&_!#eW+84!$'ZL\!sp&!|\$85!#dc&86!#qYQf!%nE%f0Q!v[+O2S87Q1uf!}c&88!#qk8r!w%:O4Q6iQ7VQ7|!s/$TQ7U!w=y!$$GFjO2!$=Y/!{%$!w/JX!$?L$n`!x+02^O2S89O3S8:!#`sN!#uo-ZQ1j!#uo&!~z'Mf1!t&&;!#`{5!w9$q!$hO$!$mQ$!{=~!{=K2!{&2!vvI8:Q5\Q!zt+!zqWf0!$?Z'uQ8;!zg$!vQ9k!vQ;!ze&YQ7{!s/$WQ7X!veb!#{s-a!uMP6D!#5b7!#{b1~!xc:!#]L+!#bl16!#b?$KQ5pO3Q5H!#bw48<!#w=2!#v1%!#vM06M!$;9-S8=!s5/!#c9E!}v\2;O2S8>!y~$V!}y+!#sx84O6S8?!#c=[6<Q!$JN/86!#a~OAi2B4__p!#oR$BS8@!w`0!~T%2;f1O2f!#as$f!%ip%f!&#`%f2O!$Gs-uf2!{>-S8A!#as9A!s+$BS8Bf0Q1wQ2>!$GG6yf~!$-h2!{]$[Q7zQ6iQ1|Q7Z!#q1+!{cU!x;AU!#7'0!|5MS8CQ!#e_%mf0O2!|62S8Df0!#FC'p,3PV2O2!|45Q8@Q!v?%|!v?2{!v?+}!v?8]Q7y!v?$~Q7\!ss'CQ!tF%}!tF+HD!tF8!xr0!|{5!}%02Q8=!$D~0!|fw!#je$6!$D{&Q!|@a!#A,H6Q!#@}3!|u\!|m%!|j6!#iL%!|o+!|?Cf0Q1~Q2@!#JD-!x>&fxf|!x{8_Q7xQ6iQ21Q7^!x{&7~Q!#F1+!#Lz+!#F6-3!&9z'S8E!~A&!sP+!$4a2!#Ey~!#EyLE!#Ey5!wz0!#E>[E!#5:+!#E1921!v;<!wN&aQ7w!wN$4Q7`!wN229!#P}+fz!#;yC!s%%!#wG3!}W9!$3_31Q6N!}^E!w@G!$`8$\O2S8F!$#u&dO2S8G!wN&!s9%7O2S8H!#6F3!#wGpRQ8G!#wG7!uVX!sw%F!u&a!#>297O6!{>J8HO3Q5\!#42=!#y,]!#4B5!#y6&6>!#I[$YQ5ef5O2Q5eQ1Yf8Q1uQ5c!#>+,4!#FD0!#y&O!#5$'24Q2IQ2FQ2CQ28!{o-ufvfwfzO:!|\6eQ7v!s/$bQ7d!#Ni~!#Ni9!#Cf%!#Na8!#GpQ!#BF'!#Mt&!#G~9!#>C-fy!#Md~!#MdP!$:`'!#Q\K!#Ue-cO2!#Ml`!$9I&uf1!st$!vZ9<!vZ=!yi&iQ7u!s/$fQ7h!yi~!yi;!$+[%!yin!#?E&!ynC!#?6,fx!#TT~!#TTQ!#X]$a!y7,!yvWg!se+S8I!#a1I8J!y|4!&V{$!y|&g!y|7S8Kf0Q2?!vk=!z#&lQ7t!s/$jQ7k!#L-+1AQ!$fcM2Q6MO4!$fT/!$f`9!#diZ!$GuH!wb6!zjJ!%&G$!#e5$YQ1Zf!zg$!ze9:!$di'K!$2}'KO1fk!zl>1!#V]06L!$N[G!v}&3!#VD+!$:H/!#Vc+s!$:aP!#FHI!#K<%!$MG'!#?aCY!#Lw\6V!#?6-I!#?4W!$951!#GW$!%0n$!$wX+3O2S8LQ1Yf5Q1Zf3!$Lg$8M!|^%3!#m^$8N!#?$K!#7w%!#nG$K!$Id/!y1,ifjfyO7!}66oQ7s!s/$mQ7n!#M$3!#|;$1aO2!s0$p+01B!y|7Q8JQ!~P$!#pa'J!sY=!tH&rQ4!~X%pQ7qfh!zm6!$B=8!$VX=!$TrD!$SyD!$RfD!$QL,!y?Z!$?T96XQ1YQ8L!y-$!$}1&Yf6Q!y4$!y&N!$Ox5K!$Ox'!y:1!yN+fifkfy!$?12!$3X=!#up-g0318S8O!$3X%K!$3X~!$3XXI!$3X-HQ!$3X-I!$3XSI!$3X'I!$3X'I!$3X-IO1!$3X+8PQ4JO2S8Q!#if%QQ7R!xK&!#yR+8OQ8PQ4LO2S8R!sO&R!sO>MO2S8S!sO&S!sO>SO2S8T!sO&T!sO>TO2S8U!sO&U!sO>UO2S8!&OI%8V!sO>VO2S8!&N/%8W!sO>WO2S8X!sO&X!#G-$!sO8XO2S8Y!sO&Y!#@_$!sO8YO2S8Z!sO&Z!sO>eO2S8[!sO&[!sO>fO2S8\!sO&\!sO'!$3a<S8]eQ8]eg032=Q8PQ3PQ7Kg033GS8^Q1AO2S8_Q7NQ!s4$Q4JQ7RO4S8`Q3PQ!s@0L!s@&a!s@4M!s@&b!s@4S!s@&c!s@4T!s@&d!s@4U!s@&e!s@4V!s@&f!s@4WQ7cO4S8g!s@4XQ7gO4S8h!s@4Y!s@&i!s@4e!s@&j!s@4f!s@&kQ3RQ8_O1S8l!}e;S8mO2S8neQ8nQ6i!~d$!x<'!}{+K!}{+K!}{+K!}{/K!#a#$oQ3lf0O6S8p!xk&!&S|$\O1S8qO!$OH$122S8!$H4$!t:O8o!%D7&!t0%s!t0&s!#H1%!t$'t!t$Xm!s{%u!s{&u!s{2v!s{Xn!s{%w!s{&wQ!uz1x!$-z$8yO2S8zO2!%%h$3fS8{!t',f0!$aI%2!tN/g035?S8|!sN1S8}!t9&}!t90eQ8reQ6iQ8tQ8z!t5%6RS8~!u0,!t5<7kS90!sN1S9!&^{%91!vE0eQ8t!t5%vQ8yQ1AQ8~!v0,!t09Q90!sI1S9!#ME$Q92!t'3v!t'%x!#Lf%8{Q8o!s|:8|!sB&S93!su&3!v13xe!#=H,!xN2g039>S94!#=;%M!#=;~!#=;XK!#=;-JQ!#=;-K!#=;S!{'=!#=/&95!~9%3S96!vo&6!vo0!|/394Q95!}h-3S97!s_&7!xG0!s_:m!sZ%8!sZ&8!sZGn!sZ%9!sZ&9!to1!#9u+S9:eQ9:eg03:D!xQ&L!xQ~!xQZJ!xQ/I!xQ0J!xQTJ!xQ+J!xQ+J!#7i-J!#Bf,Q!#9H13lQ8q!s=6!xL%Q1a!sB6m!s=9n!sp%!#:/,2S9;eQ9;Q6ig03;N!$\2%LQ95Q7Ng03<WS9<Q3Ng03=^Q!%bZ$!#sy$!&dj$S9=O3S9>Q3UO4S9?O4S9@!#MH%!#7T%jO!#Pb$!$;n$9=O2Q2UO!%+Zb!$=t,!#m,E!#ke+9!$oYP!#Lk&8!#PB%!$%~$2^O!$oP6Af0Q!$=i+B!#_|o!$<eK!#v_09=!#v_'b!unX7!x&%f1!x$,!un8!$<V+!#SM4!#32'1sQ5kQ95!%Hc$9!$:C$!y5'Q9A!t2,O2eg03>eS9BQ95Q9!$w;$Np-0g03?kQ!zS$Q9?O3g03@H!zv-g03AM!sF-S9CO4Q!sm&CO2!$gr,101eQ9@!#:&$g03Aj!{f/3PQ7K!so%O2S9DQ9?Q3RQ9DO1O3S9EO4S9FeQ9Fg03C4p,2fxQ1bg03DAS9GQ4>Q3P!%@t&!s/>RQ3N!#3P+S9!#O[$>Q7LO1g03EMS9IQ4N!#4>%!s>%Q9IQ4g!#46%!s9%!si%S9JQ7OQ8mQ9Ep+01NQ!#6R~!#6RQL!#6R-KQ!#6R-L!#6RDS9KQ3{!#6S+L!#6S'L!#6S'L!#6S-L!#6S'Q3:!&+R%MQ3<g03FSQ4`Q3=O1S9LQ3PQ7LQ42!#6O$!s4&`Q3H!s4+7@!sK-n!sK,2Q3o!s40p!s40q!s40r!s4,K!s~'I!s/'H!sA'i!sA34a!sj,48!sx/49!s40:!s40;!u3,A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!ss'b!s|-D!t20E!s40F!s40G!s40H!s40!#Wp%!zu$3!s$aS9MQ3Rg03G]S9!|3$kQ4f!t<%8_Q!#Q['!#QJ'!#Q9'!#Q$'!#Po'!#P^'!#PM'!#P<'!#P''!#Or'!#Oa'8kQ!#=H4!#;i$7Q!#;i$O!#=U<!sB8m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=843!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=%!#Wz<!s$cQ3PQ9<Q9>Q3RQ9<O1O3Q3R!#<x%9<!%72$!s@%Q3PQ7K!s%'L!#]A$9PQ8^O2S9QQ7LO2S9RQ7NQ!s4$!s/$PQ8^Q7N!sV%!&#&$O4!%8+$4g!ug%!sYD2^O4Q3sO4Q4NO4!t]$R!#4y%9S9SQ6gQ56!#_'$HdS9TQ4v!$}N$2S9U!sy$!s9+Q!sU$O4S9VO2Q1FQ9Ug03InQ1bQ!#?'$57Q9HQ9Jg03K0Q3:!#=v$g03L=Q1AQ9KO2Q9EO5Q!$~[&8Q9VO3dQ58g03L]S9WQ16f0O1Q16f1O!$yg'6f2O1f1f!&G@&Ag03M;S9Xf3f2O2Q!s/$1O2O3S9!#x+%!sN%Q9X!%^J$!s/%0O2!sh&6f3O1!sA$!%3b%S9ZQ9!t<'4O1!t$$!%Va+Mef2!tO%f0n20!#Bw&12!s-%0i2C2b!#Va$Ci2D2b!%60$Di2E1n!s1$ES9[Q!uW49ZpB112C!s+$D!s+$ES9\f0Q1;Q3;Q1OQ3:O1S9]Q56Q1AQ3:!wC%!uR$!sK%!uT$Q1;Q9]O2O3dO4i2F1HpB212Ff4f3!u1&L!&E3-g03NIS9^!#R6%O!#R6~!#R6XM!s6'!#Fe$!#Bb-!sA$!#R6OM!#Ba'M!#Ba'M!#Ba-M!#mv-9_g03OOQ9SO1S9`f!&Cd&MQ!%:4$!'%0$3PTg03Q]Q7Og03RfO2Q9`O2O!%]4$S9a!$vG%!&G+'Q!&G+4!wP%SjS9b!#IG%NQ9_Q9SO4!&Iu4O!#DI%N!&Iu2!$wN$!u+$To!u+&cO2O1g03V2S9dQ9_!s_$g03W:!sG&eO3!&JN%!#X=$!zd$1!&KI1!y7+P!y7~!y7ZN!y7/M!y70N!y7TN!y7+N!y7+N!y7/N!y70fQ!y,0!xZ5R!xZ8Q!xU+OQ9f!xU:P!xU&O!xU:fQ!xK%Q9dQ9f!ss&!x<9!&P]@Q!t7&P!&P]8P!&P]ZOO!#{L&OO!&P]>N!s>'!&P]7!sD%!&P]7Sf!&YUM!{-1R!{-~!{-ZP!{-/O!{-0P!{-TP!{-+P!{-+P!{-/P!{-0g!{-CT!{-BQQ9g!{-:R!yu&Q!{-:g!{-/g!ss&!{-3!x'0S!x'~!x'ZQ!x'/P!x'0Q!x'TQ!x'+Q!x'+Q!x'/Q!x'0hQ9`f1!x'51G!#AE$!x1&U!x1BRQ9h!x1:S!x1&R!x111!x1'h!x1/h!ss&!x11!#41@U!t/&T!#418T!#41ZS!#41'S!#41?R!#41?R!#41<W!#41M!z~+U!z~~!z~ZS!z~/R!z~0S!z~TS!z~+S!z~+S!z~/S!#mT-9`f3!z{86!z{-X!z{BU!vy&V!vy~!vyZT!vy/S!vy0T!vyTT!vy+T!vy+T!vy/T!~y0i!~/:V!|~&U!|~14!~/'i!~//i!sP%!~/3!ww57!ww-Y!wwBV!ww&W!ww~!wwZU!ww/T!ww0U!wwTU!ww+U!ww+U!ww/U!ww0j!ww:W!ww&V!ww15!ww'j!ww/j!sP%!ww0!#6~@Y!t,&X!#6~8X!#6~ZW!#6~'W!#6~?V!#6~?V!#6~<!%l-$9k!#7%I!zo29!#Uj$k!zf>Y!zf&Z!zf~!zfZX!zf/W!zf0X!zfTX!zf+X!zf+X!zf/X!zf0l!zf:Z!y_&Y!y_18!zf'l!zf/l!sP%!zf1!wC/Z!wC&[!wC~!wCZY!wC/X!wC0Y!wCTY!wC+Y!wC+Y!wC/Y!wC0m!wC:[!wC&Z!wC19!wC'm!wC/m!sP%!wC-!#3%@]!t'&\!#3%8\!#3%Z[!#3%'[!#3%?Z!#3%?Z!#3%<_!#C%N!z8'\!z8&]!z8~!z8Z[!z8/Z!z80[!z8T[!z8+[!z8+[!z8/[!#C1/!z58^!y0&]!y01<!z5&!vg%^!vg~!vgZ\!vg/[!vg0\!vgT\!vg+\!vg+\!vg/\!}y0n!}A/n!v\%!}A0!w'3_!w'&^!sH$S9o!w-+=Q1O!#~X%p!sH,O3S9qf0!$@<%!su%!s[3!wc+_!wc~!wcZ]!wc/\!wc0]!wcT]!wc+]!wc+]!wc/]!wc0rQ9L!wc+r!vr&RQ9!#\y%!wh:`!wh&_!{m1>Q!w]%!s=%!#46&ef0O1Q9qQ9[Q!#lV'>Q9p!#lN&=!#lN2>!#lN+p!#lN%!#lI$!#@]&H!sM$=Q!+FH%;!sj$dO3S9sQ9pO3Q4sQ1<Q9pQ1<!u45b!u4&!'cH$S9t!u7+@f0!s?,O!&:n$?f1Q3>f0O6!sp5a!sp&`!u~1?!#8w%!s=%O3g03Xa!#9f=c!sm&b!#9f8b!#9fZa!#9f'a!#9f?`!#9f?`!#9f<e!#9fHf@Q6i!}O'!w4-!uV&!'gp-!'tO3@O4S9u!te,1Gf@Q!'tA'!s>3BO2!v+<`!v++!'hL7!sg%EO!%qQ&_!sE7GO2Q3I!s>5K!s]2!vL/1GfB!#P<,!'h{?S9vO2f0Q6iQ9uQ9vg03Y;!v01!y$$f@Q3Tp+01[f8Q58O9g03ZMS9w!ta+1NQ3MeS9xO2S9y!#5Y/b!#5Y~!#5YX`!#5Y-_!#5Y/`!#5YS`!#5Y'`!#5Y'`!#5Y-`!#5Y,g03ZkS9zQ9MQ9x!y,%Q1Qf<Q9xO1Q56!vp$QO2O!&Ud$<Q9y!z9%!w3+AQ1T!w3%{O2S9|!w30c!w3~!w3Za!w3/`!w30a!w3Ta!w3+a!w3+a!w3/a!#B4/!w-%{!w-'O!&5d+a!}b&!}n+!tz'!sR%S9}f=Q9{!wZ+9}!wZ/|Q9}!wZ/B!'|/%3D!#8s&5Q3D!#8s%~!wt$:0O2S:1!wt0d!wt~!wtZb!wt/a!wt0b!wtTb!wt+b!wt+b!wt/b!wt5:0!wt+!wX&f>Q:0!|',O!wo,!wV':!sT-!w]/C!+'83!+\y&!&:@&dO3S:2!wg%3O2S:4!wg0e!wg~!wgZc!wg/b!wg0c!wgTc!wg+c!wg+c!wg/c!wg6!#s?$1Q3If?Q:3!w`+3I!wY/4!#:X$!wR+DQ1X!w-%5O2S:6!w-0f!w-~!w-Zd!w-/c!w-0d!w-Td!w-+d!w-+d!w-/d!w-65!{o0cO1f@Q:5!{o2c!{o16!s=-3Q!&6h,fE!#@U9E!&2o$:7!#@X;e!#@X'e!#5u$S:8O1O3S:9!sp3!#@^+d!sH%:!sH3!#@a&S:;!sA3K!sc3<!#@g2G!#@g,i!#@g4S:=O2S:>O2S:?O2S:@O2f4Q6iQ:9Q:@!#Hu%!#8T-e!#8T7!u]+AO1!sX$FQ1<!#|E$!v?8f!v?+f!#Cq+!#ID$g03d!%9}$!tG%OQ:AQ:8!#KR%1<!u5%Q1OO2!%7p/1!$Zv4!&Ns,!%>F@aQ53!&Cr+!&Mx+2!zY$!%2v%!%'DK!t_,1!&n\$sf0Q5{O2!%`U%s!$=M%!wR%!%&y1f0!vA&gO!&Bj3g!vD%!$Z|,8Q:7f3O6!wx$:Q:?f2!s1$;Q:>f1!s1$<Q:=!#h<$3Vf?f1g03\0f1Q3TQ3TQ58f0O5O2i2G2Hr!u6$G!s+$0!%'J+i2H2A!up%Hi2I2A!&a^$Ii2J3A1!%]f$Ji2K3A1!s@%Ki2L3A1!&q4$!$n#%i2M3Hms!s9$M!#P;$i2N4__rc!s4$N!tD$Mi2O4Hinv!s4$O!%:?$n211100001012!s/$0!#VJ$Fi2P3Hf!u,%P!sSEQ2H!+;=$Q!sRC!#M,%!sL&0!sL-122000i2R1e!u-$Ri2S4Hsok!s4$Si2T3Hfb!s3$Ti2U3Hv!s3%Ui2V5Hpin!uy%Vi2W4Hsc!vB%Wi2X3Hs!v$%X!#d&@I!#QB%H!#QB8H!#QBZG!y}+G!#QB?FO!#QB>FO!#QB;K!#d&Jei2Y4C18!v:%Yi2Z3C9!%_O$Zi2[2_H!sP$[i2\2H!'Gv$\!x??!z&%]3P2!'4r$]i2^3P2!'55$^!s`+0!yM;_3P2!#4K$_!yzE`3P2!u@%`!yU7!sS1a3P2!$G|$a!sSEb3P2!s3%b!sSEc3P19!s3$c!sSEd3P18!s3$d!uWEe2P!uV%e!t#Ef2P!s~%f!sR=i2g3HL'!wm$gi2h5Vwr!'Io%hi2i3Vti!s3$ii2j6Vinlen!s6$ji2k3Va!sC%ki2l3Vn!s3%li2m3Vhw!s3$mi2n3Vi!'Ij$ni2o3V!#44%oi2p3Vsl!s3$pi2q5Vlo!}~&qi2r4V!}c'ri2s7Vhshif!'##$si2t6Vhmas!sU%ti2u3Vh!sq%ui2v3Vh!sa%vi2w6Vw!sP+wi2x3Vp!sP%xi2y4Vwsz!s4$yi2z3Vw!sA%zi2{3Vw!sk%{!'sD=H!#_S&:!#_S,:O2dO3Q1<efG!#3,29s!s>-!#3--!#>r'0Q1N!#A-60Q!,$c%!#3G4f!&t>$!+k4$!#ZW50Q9~!sa$fE!sB6:2!#ZT60Q!,%,&E!#3[&!$Kq+Q3PQ3MQ:2!s/&!$%R$3MQ9~!s8'!#Pm$Q!#Pm,Q!v5%!+Mm+!$LF%!#4X-fJ!#4UM|4Lil!#3h$|i2}4Lai!s4%}i2~4Ln!s4&~i303L!y$%30i313L!xH%31i323LIN!s3$2i335Lstrm!s5$3i343LHD!s3$4i353LPV!s3$5i362LW!s2$6i372LS!s2$7i383Ls!|K$38i395HmorepB0139i3:2H!~q$3:i3;3H11!s3$;i3<3H1!}j$3<i3=2HL!s2$=i3>2HK!s2$>i3?2HW!s2$?i3@3HRI!s3$@i3A4!t3+Ai3B1s!s1$Bi3C1m!s1$Ci3D4reg!s?%Do").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition rb_layout : list (Z * nat) := [(8, 8%nat); (16, 8%nat); (24, 8%nat); (32, 8%nat); (40, 8%nat)].
Definition rb_vals (more : Z) : list Z := [ws; S + 5932; more; S; (addr! (AddrU.f_fill_window + 0x20c))].
Definition RBF (more : Z) (m : word -> option byte) : Prop := fields s6u_segs m (sp - 144) rb_layout (rb_vals more).
(* 1.4 UBSan: read_buf's 48-byte frame sits under fill_window's 96-byte one (1.3.1: under 80) *)

Lemma rb_layout_within : layout_within rb_layout 48 = true.
Proof using . vm_compute. reflexivity. Qed.

Lemma RBF_keep : forall more m m' G,
  RBF more m -> agree_out G m m' -> disj_franges G (sp - 144) 48 -> RBF more m'.
Proof using HFW.
  intros more m m' G HF Hag Hd. open_fw. unfold RBF in *.
  eapply (fields_agree_out s6u_segs G); [exact HF | exact rb_layout_within | exact Hag | exact Hd | lia | lia].
Qed.

(* [comment removed for export] *)
Definition RBREGS (regs : bvmap 5 word) (buf len : Z) : Prop :=
  getr regs 8 = zw strm /\ getr regs 2 = zw (sp - 144) /\ getr regs 19 = zw buf /\ getr regs 9 = zw len
  /\ getr regs 20 = zw 3 /\ getr regs 21 = zw 32 /\ getr regs 22 = zw 2 /\ getr regs 23 = zw 261
  /\ getr regs 24 = zw (ws + -262) /\ getr regs 25 = zw 1.

Lemma RBREGS_via : forall regs R buf len (l : list reg),
  RBREGS regs buf len -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [8; 2; 19; 9; 20; 21; 22; 23; 24; 25]%bv = true ->
  RBREGS R buf len.
Proof using .
  ltac2:(KReplay.run1z (kr_t_FillWin6uB ()) [] "#&HJp%1p%2p%3p%4p%5p%6p%7p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1!s/%:O2S1;Q1;g00S;S1<Q1<g021HQ16Q15O1S1=O1g03e1S1>f4f2f1O3g00@:S1?g00b\S1@Q1:g01O=S1Af5g01P?S1BQ!tg$?\S1CQ18O1g01PbS1DO3S1EO2g01Q>S1Fg00MJp,1p!t_%GO3Q1?Q!sz$Q1Af5Q!sp$Q1C!uB/HQ!sn%IO2Q!si$nEp,2sp!sM'!s%+1Q!un%J!ug%!s$$2O1S1K!t6>1Q!sV%!t3&L!t3$f3O1!sZ>J!sU+M!sU%2!sU@!tl%!x,$N!t9-O!sb$!tS'3!wl'P!t{A!sh/Q!sh,!xS$S1R!tUA1!tU&S!sk-T!sk&HO1S1U!tKA!s^/V!u50!t'%9O1S1W!wC'S1X!v4D2!us1Y!t/-Z!x^'C3g0083p,2ds!yq$R!uD+W!xU/[O3!u0<!t#/\!u0,!yy&]O3O2!s$1Q1=Q1@g01VMS1^g01XSS1_f0f3!{5$Z[S1`!t>/7f1O2Q1Af8f1O2O3pB1000i201rpB1120!sQ$^g03fIS1a!t,$=g03feS1bQ!t$$4O2O1pB0120g01Y[S1c!sM$EQ!s/&I!s/'L!s/'M!s/'O!s/'Q!s/'T!s/'V!s/'Z!s/'\g01Z;Q1=O1O3!s$5S1dO3g02<JS1eO3Q1>f7f6f5!uK'!s+%f0!us-Q1EO2Q!~/48Q!}l%K!s>5!|w&6!|H48Q!|d'5!sB7!|D$P!s>5!{r$R!s>5!{E$U!s>5!z}$X!s>5!z4$!y`08Q!yH%!y;8!sc-9!uc:9!uc+7!uG49!uc+6!sB7!uc89!uc:9!uc:9!uc:9!uc79!uc;!{v%Q1^!zj%7O2Q!{g1;!{g'<!{g/!{b/Q!{]'Q!{X'8!{X,Q1dO3Q!z-';f:f9!z-=;!w1:<!w1+:!vm4<!w1+9!sB7!w18<!w1:<!w1:<!w1:<!w17<!w1=!sa-=!uI+;!u,4=!uI+:!sB7!uI8=!uI:=!uI:=!uI:=!uI7=!uI9!yR2;O!yR3?!yR'@!yRM<!yR;?f>f=!yR=?!vo+=!vS4@!vo+!sB8!vo8@!vo:@!vo:@!vo:@!vo7@!vo;!s_-A!u'+>!u'4A!u':A!u':A!u':A!u':A!u'7A!u'7!xr2?O!xr3C!xr'D!xrM@!xr;CfBfA!xr=C!vQ+@!vQ4D!vQ:D!vQ:D!vQ:D!vQ:D!vQ7D!vQ9!s]-E!te:E!te:E!te:E!te:E!te7E!te5!x62CO!x63G!x6'H!x6MD!x6;GfFfE!x6=G!v3:H!v3:H!v3:H!v3:H!v37H!v37!s[-I!tK:I!tK:I!tK:I!tK7I!tK3!wV2G!wV4K!wV'L!wVMH!wV;KfJfI!wV=K!uq:L!uq:L!uq:L!uq7L!uq5!sY-M!t1:M!t1:M!t17M!t11!vz2K!vz4O!vz'P!vzML!vz;OfNfM!vz=O!uW:P!uW:P!uW7P!uW3!sW-Q!so:Q!so7Q!so/!vF2O!vF4S!vF'T!vFMP!vF;SfRfQ!vF=S!u=:T!u=7T!u=1!sU-U!sU7U!sU,!uj2S!uj4W!uj'X!ujMT!uj;WfVfU!uj=W!t{7X!t{<V!t{4Z!t{'[!t{MW!t{7g02>5S1f!s[%g03gCS1g!sZ%Q1E!s[%S1hQ!s;,I!s;%!s8-L!s84M!s84O!s84Q!s84T!s84V!s84Z!s84\!s8'e!#<y+!s$'S1iO2!w\&?!v7'h!s7&!s4%i!s4$O2S1jO2g03gaS1k!sC'!v$-X!v$%l!v$0!s;&m!v'0X!v'4!s83O!s84Q!s84T!s84V!s84Z!s84\!s8'!v'4S1nO2S1o!v-5l!s7$S1p!s7'o!s7&qO2f0O3i215lemma!yS$1g03hRS1r!vg$i!sI$2Q1jQ1fQ1q!s}-m!w,0n!w,+s!w,$i3S1tp-0!s%%i221B!z}$2Q1fg03inS1u!sB%!s7%jUS1vO4S1wQ1?g03k3S1x!sf+!sa%!{l%Q!s_'!s>%!s8$fQ!st-Q1fO4S1yO4S1z!st&bS1{!s_2!tZ%Q1wO4S1|g0292S1}g03lTS1~!sP7fg03mG!t3%O2S20Q1yQ1wQ!sT'!sK%Q2!s/%vQ1kO8O8S21O7S22!vH'!z/'Y!x7'3S23g03n4S24!v-+ng!s1+o]O3S25Q23O4!zw4I!sn%S26!zb0!s;&7!ze0Y!ze4!s83Q!s84T!s84V!s84Z!s84\!uT,!zc128O2S29!zc426!v$&:!s7'9!s7&;!z@$;!zZ%Q1r!z7$n!zU'?Q1pQ1sO!wg$2;!sw-7!z]/28!z]'2<O2Q!zX-!xw/Q1?Q!wn5Z!wn-=Q!wi'Q25Q2=O4!{w-!wW'!sW/>!ww4L!sF%S2?!wb0!s;&@!we0Z!we4!s83T!s84V!s84Z!s84\!tr,!wc0AO2S2B!wc&S2C!w$%2>!vu-?!sB&D!s7'B!s7&EO2S2F!v{<y!sj${Q2>!va1>O4Q2CQ2Ff0O;!xU/27Q28!xU,2!yC$2:Q2<O2!x]&E!tf-@!x]0A!x]+G!x]S[!x+-H!tz1H!x]8!sW/I!sF4L!sF0J!x}4M!sF%S2K!xh0!s;&L!xk0[!xk4!s83V!s84Z!s84\!t`,!xi-MO2S2N!xi+OO2S2P!wA&!uL$2J!w4-K!sM&Q!s7'N!s7&RO2S2SO2S2T!xyEI!v}1IO4Q2PQ2T!s^CJ!s^1JO4Q2OQ2S!yY%!y[0@Q2A!y[-=!{6,2DQ2G!ut%!so$R!uU-L!yc0M!yc+U!ycS\!xj-V!u+1V!yc8!sW/W!yc6!sF/X!sF4M!sF0Y!z'4O!sF%S2Z!yn0!s;&[!yq0\!yq4!s83Z!s84\!tN,!yo+\O2S2]!yo+^O2S2_O2S2`!wZ&!u]$!uC%2Y!wK-Z!sX&a!s7']!s7&bO2S2cO2S2dO2S2e!z#EW!wA1WO4Q2`Q2e!s^CX!s^1XO4Q2_Q2d!s^CY!s^1YO4Q2^Q2c!z_'!za0LQ2M!za-HQ!}%22QQ2U!vn'!sy$b!vD-[!zi0\!zi+f!ziS]!yP-g!u61g!zi8!sW/h!zi6!sF/i!zi6!sF/j!sF4O!sF0!#I#4Q!sF%S2!#I#-T!s;'!#I#-V!sp'!zw-!s83\!t<,!zu&nO2S2!#Gs&S2pO2S2qO2S2rO2S2s!ws&!un$!uT%!u:%2k!wb-!#HG%2t!s7'!#HG%2uO2S2vO2S2wO2S2xO2S2y!{,Eh!w]1hO4Q2sQ2y!s^Ci!s^1iO4Q2rQ2x!s^Cj!s^1jO4Q2qQ2w!s^Ck!s^1kO4Q2pQ2v!{e,!{g0[Q2\!{g-VQ!~t82aQ2f!#:P+!t'$u!w3-!#KU/2!#KU'2z!{oS^!z6-{!u@1{!{o8!sW/|!sF4L!sF0}!sF4M!sF0~!sF4O!sF/30!sF4Q!sF01!|74T!sF%S32!{z0!s;&3!{}0^!{}4^!{}-S34O2S35!{{'36O2S37O2S38O2S39O2S3:!x4&!v#$!ue%!uK%!u1%31!u7,3!sn';!s7'5!s7&<O2S3=O2S3>O2S3?O2S3@O2S3A!|3E|!wy1|O4Q3:Q3A!s^C}!s^1}O4Q39Q3@!s^C~!s^1~O4Q38Q3?!s^B30!s^030O4Q37Q3>!s^C1!s^11O4Q36Q3=!|k/!|m0mQ2!#ME,2gQ!#4g=2tQ2z!|s,!|u%3<!wz-3!|u/34!|u'3B!|uS_!zt-C!uJ1C!|u8!sW/D!sF4L!sF0E!sF4M!sF0F!sF4O!sF0G!sF4Q!sF0H!sF4T!sF0I!}=4V!sF%S3J!}$0!s;&!#Is-\!sp,2S3LO2S3M!}%+NO2S3OO2S3PO2S3QO2S3RO2S3S!xM%!v8%!uv%!u\%!uB%!u$%3!#Kf,3J!sy&T!s7'!#Ff$S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[!}9D3D!x=1DO4Q3SQ3[!s^CE!s^1EO4Q3RQ3Z!s^CF!s^1FO4Q3QQ3Y!s^CG!s^1GO4Q3PQ3X!s^C!#O}03HO4Q3OQ3W!s^C!#L^03IO4Q3NQ3V!}q1!}s/33Q34!}s-{Q!#6ZC3;Q3B!}y/!}{&U!xi-K!}{0L!}{+\!}{S`!{Z-]!uT1]!}{8!sW/^!sF4L!sF0_!sF4M!sF0`!sF4O!sF0a!sF4Q!sF0b!sF4T!sF0c!sF4V!sF0d!~C4Z!sF%S3e!~-0!s;&f!~1&g!~++hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3n!~1&!vF$!v+%!uj%!uP%!u6%!tt%3d!xL-e!t+&o!s7'g!s7&pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3w!~<E^!xV1^O4Q3nQ3!#DDB3_!s^1_O4Q3mQ3v!s^C`!s^1`O4Q3lQ3u!s^Ca!s^1aO4Q3kQ3t!s^Cb!s^1bO4Q3jQ3s!s^Cc!s^1cO4Q3iQ3r!s^Cd!s^1dO4Q3hQ3q!~t3!~v0KQ3L!~v,3C!s+$!#8JE3TQ3\!~|1!~~&p!yX-f!~~/1!yf'xO2S3y!#3%RaO2S3z!|C+!#Gx03!#Gx8a!|t-!#Gx6!sF/!#Gx6!sF/!#Gx6!sF-4!#Gx6!sF/1!sF4T!sF02!sF4V!sF03!sF4Z!sF0!#lA4\!sF%S45Q1e!#32&46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=!x|&!vQ$!v7%!uu%!u[%!uA%!u#%!te%4!wC-!t<%3Q!xU$4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4F!{DC!#H]03|O4Q4=Q4E!s^C!#H]03}O4Q4<Q4D!s^C!#H]03~O4Q4;Q4C!s^B4!#H]040O4Q4:Q4B!s^C!#H]041O4Q49Q4!#K5B42!s^12O4Q48Q4!#K5B43!s^13O4Q47Q4!#K5B44!s^14O4Q46Q4>!#3l4!#3n/!#:R$!#3n']!s+$!#:/K3oQ3y!#3t2!#3v%{!#3s&zQ1`O3S4GO2Q!#xA3i231A!s1$3Q1z!uC&1|Q1}Q21!#3q2bO2S4H!|h&!{='H!t,&If!~H5I!sY%J!}C+K!sI4Lfb!}c+!sC4M!sC?O!sC?Q!sC?T!sC?V!sC?Z!sC?\!sC/3x!w\3S4LO2S4MQ4M!yB1MO4O=!#~Z&40MS4NQ3zO1!y+'4GQ4F!xD%4K!w='J!w=&O!#8~J!x0$cO!$/0$S4P!tR1P!#8v7cO2S4Q!x++R!x+6!sI$S!sI+T!x26c!x2?!sC>Q!sC?T!sC?V!sC?Z!sC?\!sC/!x23S4UO2S4VO!#:2,4Q!vo&WQ!s?%{Q4RQ4Wf0Q4VQ4!#nS04VO4O6!~_+4NQ4J!xV-I!s+$OQ4L!}|'4!#PK&4S!t5&X!x^Pd!x^+!#jQ04Y!x^0!x[$!sR,Z!xV6dO2S4[!xV+\!xV6!sI$]!sI+!#KE4Ofd!x\?!sC>T!sC?V!sC?Z!sC?\!sC/!x\1S4_O2S4`O2S4a!wf&!v6-4[!vJ&bQ!sJ%cO!#IOB4Z!wI1ZO4Q4aQ4c!sC$\Q4bf0Q4`Q4!#H_04`!yJ%!yL0S!yL-P!s+$W!s+$XQ4!#o1%!yT$^!t|']!t|&d!yTPe!y$+e!ta1e!yT5!sR,f!sA1L!sA-g!yL6eO2S4h!yL+!#o04O!sI%j!sI+k!yR6e!yR?!sC>V!sC?Z!sC?\!sC/!yR/S4lO2S4mO2S4nO2S4o!wo&!v7$!uz/4h!v6&pQ!sU%qO2S4r!y`Ef!wU1fO4Q4oQ4!#LyB4!#s~04gO4Q4nQ4q!sC$iQ4pf0Q4mQ4m!sN1m!z@'!zB0]!zB-YQ!|-+4b!s+$dQ4_!v0'!zJ$!#si&4j!uk&s!zJPf!y[+t!tk1t!zJ5!sR,u!sA1L!sA-v!sA1M!sA-w!x[4OffO2S4x!zB+y!sI4Q!sI%!#NH'4{!sI4Tff!zH?!sC>Z!sC?\!sC/!zH,S4|O2S4}O2S4~O2S50O2S51!wx&!v8$!u{%!uf/4x!uz%52Q!s`$53O2S54O2S55!zVEu!wa1uO4Q51Q55!s^Cv!s^1vO4Q50Q54!s^Cw!s^1wO4Q4~Q53!sC$yQ52f0Q4}Q4!#L[04}!{6,!{80j!{8-eQ!}i24p!s+$sQ4l!~J,!{@$!#H8&4!#H8%56!{@Pg!z6'57!tu057!{@5!sR,8!sA1L!sA-9!sA1M!sA-:!sA1O!sA-!$=2,!{8+gO2S5<!{8'5=!sI4T!sI%>!sI+?!sI4Vfg!{>?!sC>\!sC/!{>'S5@O2S5AO2S5BO2S5CO2S5DO2S5E!x%%!v9%!u|%!ug%!uR/5<!uf&FQ!sk%GO2S5HO2S5IO2S5J!{LD58!wm18O4Q5EQ5J!s^C9!s^19O4Q5DQ5I!s^C:!s^1:O4Q5CQ5H!s^C;!s^1;O4Q5BQ5G!sC$=Q5Ff0Q5AQ5A!sN1A!|+/!|-0!#KZ-tQ!#3L75!wI%6Q4|!|4,!|6%5!wI+>!wI&K!|6Ph!zi+L!u#1L!|65!sR,M!sA1L!sA-N!sA1M!sA-O!sA1O!sA-P!sA1Q!sA-QQ!|-5hO2S5R!|-+S!sI4V!sI%T!sI+U!sI4Zfh!|4?h!|43S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\!|7&!v:$!u}%!uh%!uS%!u>/5R!uR&]Q!sv%^O2S5_O2S5`O2S5aO2S5b!|BE!#RQ05MO4Q5\Q5b!s^CN!s^1NO4Q5[Q5a!s^CO!s^1OO4Q5ZQ5`!s^C!#Ru05PO4Q5YQ5_!s^CQ!s^1QO4Q5XQ5^!sC$SQ5]f0Q5WQ5!$;005W!|z1!||/5>!||,57Q!#5/=5F!s+$KQ5@!}&/!}+&U!x8'T!x8&c!}+Pi!{D+!#jf05d!}+5!sR,e!sA1L!sA-!#J=1M!sA-g!sA1O!sA-h!sA1Q!sA-i!sA1T!sA-!$:U4VfiO2S5k!||+l!sI4Z!sI%m!sI+n!sI4\fi!}&1S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5v!x;&!v;$!u~%!ui%!uT%!u?%!u&/5k!u>&wQ!t%%!t8$yO2S5zO2S5{O2S5|O2S5}!}8E!#O%05eO4Q5vQ5}!s^C!#K205fO4Q5uQ5|!s^C!#K205gO4Q5tQ5{!s^C!$<305hO4Q5sQ5z!s^C!$<305iO4Q5rQ5!$<kB5!$<305jO4Q5qQ5x!sC$lQ5wf0Q5pQ5p!sN1p!}p3!}r0T!}r-L!s+$!#6j?5]!s+$cQ5V!}x1!}z&n!y#'m!y#&~!}zPj!{w'6!#kL060!}z5!sR,1!sA1L!sA-2!sA1M!sA-3!sA1O!sA-!t:2Q!sA-5!sA1T!sA-6!sA1V!sA-7Q!}r5jO2S68!}r'69!sI4\!sI%:!sI+;!}x%6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6!$Yg%!v9%!u|%!ug%!uR%!u=%!u$%!tk/68!u#&DQ!t4%EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6K!~'D6!#o|061O4Q6CQ6K!s^C!#o|062O4Q6BQ6!#F9B6!#o|063O4Q6AQ6!#F9B6!#o|064O4Q6@Q6!#F9B65!s^15O4Q6?Q6G!s^C6!s^16O4Q6>Q6!#vDB6!#N8067O4Q6=Q6E!sC$9Q6Df0Q6<Q6<!sN1<!~c5!~e0m!~e-dQ!#8JI5!#Go$~Q5o!~k3!~m%6!$Bn&6:!yn&L!~mPk!|O+!#Bt06M!~m5!sR,!#GT1L!sA-!#GT1M!sA-!#GT1O!sA-Q!sA1Q!sA-R!sA1T!sA-S!sA1V!sA-T!sA1Z!sA-!#Gz4\fkO2S6V!~e+W!~e&XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_!~e&!v1$!ut%!u_%!uJ%!u5%!tx%!tc%!tN/6V!tb&`!t?&aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6i!{'C!#GR06NO4Q6_Q6h!s^C!#GR06OO4Q6^Q6g!s^C!#GR06PO4Q6]Q6f!s^C!#GR06QO4Q6\Q6!$[4B6R!s^1RO4Q6[Q6!$[4B6S!s^1SO4Q6ZQ6c!s^CT!s^1TO4Q6YQ6!#KzB6U!s^1UO4Q6XQ6a!sC$WQ6`f0Q3xQ3x!sN03x!#3S6!#3U-6:!#3U+60Q!#:#O6D!s+$L!#z65!#3]$?Q6MQ6iQ1>fofnfmO3f0!#3</m!|[&Q!|s0Ifn!s>8L!s>:M!s>:O!s>:Q!s>:T!s>:V!s>:Z!s>:\!s>,!v87!uc3o!uc:!s>9M!s>:O!s>:Q!s>:T!s>:V!s>:Z!s>:\!s>,!uc5Q1>fsfrfq!xh2Ifq!uk:r!uk:!s>9O!s>:Q!s>:T!s>:V!s>:Z!s>:\!s>,!uk7!uI1s!uI:!s>9O!s>:Q!s>:T!s>:V!s>:Z!s>:\!s>,!uI3Q1>fwfvfu!x42Lfu!uQ:v!uQ:!s>9Q!s>:T!s>:V!s>:Z!s>:\!s>,!uQ5!u/1w!u/:!s>9Q!s>:T!s>:V!s>:Z!s>:\!s>,!u/1Q1>f{fzfy!wX2Mfy!u7:z!u7:!s>9T!s>:V!s>:Z!s>:\!s>,!u73!tm1{!tm:!s>9T!s>:V!s>:Z!s>:\!s>,!tm/Q1>p+01@f~f}!w#2Of}!tx:~!tx:!s>9V!s>:Z!s>:\!s>,!tx1!tS0!u+$!tV9!sA=V!sA=Z!sA=\!sA0!tb,!vZ&Dp+01Cp+01B!v`2!ts$B!ts=C!ts=C!ts=C!ts=C!ts7!tE4D!tE=D!tE=D!tE=D!tE3!v8&Hp+01Gp+01F!v82!tV$F!tV=G!tV=G!tV=G!tV5!t$4H!t$=H!t$=H!t$1!uV&Lp+01Kp+01J!uV2!t9$J!t9=K!t9=K!t93!sc4L!sc=L!sc/!tt&Pp+01Op+01N!tt2!st$N!st=O!st1!sF4P!sF,!t:&!xF$Sp+01R!t:2!sW$R!sW,g02X^S6j!%IG$p+01XQ1EO2S6k!s9$!t;%:f0!%q\3!sR&IO2S6lQ1KO3S6m!sG6LO2S6nQ1Fp+01W!%^v2!sK&MO2S6o!sK&V!sK:OO2S6pQ1PO3S6q!sG6QO2S6rQ1RO3S6s!sG6TO2S6tQ1UO3S6u!sG6VO2S6vQ1XO3S6w!sG6ZO2S6xQ1[O3S6y!sD3\O2S6zQ1]O3S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2O2i241bpB0124Q!wO%6l!wB/!t,&Y!%v'+S74!w`0KO3Q!sr%!sm1n!sm&!sU-!ss,!%op&S75!ss0!wn-7!#4k%!s|1o!s|0!sd-!t&,!%jH$!so+S76!t15!xT%71O!t38p!t36!sl-!t9,M!t9+!sw$S77!t90PO3Q70!t2'!t43r!t4<!sm-!t:,!%ak&S78!t30RO3Q6~!t3,!t53t!t5B!su-!t;,!%^P&S79!t;0UO3Q6}!t;/!t=3v!t=H!s}-!tC,!%[q&S7!~Z1XO3Q6!$%A/!tE5x!tEN7!{E7!%Yv&S7;!tK0[O3Q6{!tK3!tM3z!tMT!t5-!tS,!%X_0f0!%vg5!tJ,g02ijS7<!sk&6k!#5|'!#5a-!#5T'!z`&=!sA-!#5J&U!sA%>!{w$S7?O2S7@O2p+01PQ7<Q6mQ7@p+01LQ7<Q7=Q7?p+01H!s4$>Q71p+01D!sP$qQ70p+01@!s4$sQ6~f{!s1$uQ6}fw!s1$wQ6|fs!s1$yQ6{fofnO4!s$3!v3&WQ1\O2fmQ1\f1O2O6!s>,Z!s>%Zf5!s>1V!s>%Vf9!s>1T!s>%Tf=!s>1Q!s>%QfA!s>1O!s>%OfE!s>1M!s>%MfI!s>1L!s>%LfM!s>1I!s>%IfQ!s>1E!s>%EfU!s>%>!s>$p+0!#>x$UO3ei252_H!x]$5i263X25!s3$6f1f0O2n20010!s#$12!s/&i271!sX%7i283X24!s3$8!sX=!sS'93X23!s3$9!sS+1!sS;:3X2!zF%:!sSE;3X2!%_\$;!sSE<3X2!s3%<!sSE=2X9!s2$=!sRE>3X1!sS%>!sSE?2X!uU%?!sRE@2X8!s2$@!sR=i2A2HlpB212A!s+~!s+<012Ai2B3Hfr!s3$Bi2C3A!ye&Ci2D3A!y@&D!u;'1!y@%1!ug5E3A!y@&E!sS+1!sS;F3A!y@&F!v=2!sS6G3A!y@&G!sSEH3A!y@&H!sSEI2A!xk%I!sREJ3A!y@&J!sSEK2A!uU%K!sREL2A!y@%L!sREM1l!s1$Mi2N3len!s3$Ni2O3buf!s3$Oi2P1R!s1$Pi2Q4regs!s4$Qo").
Qed.

Local Ltac open_rbregs H :=
  let H' := fresh "HQ'" in pose proof H as H';
  destruct H' as (Q8 & Q2 & Q19 & Q9 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25).

(* [comment removed for export] *)
Lemma RI_below : forall m m' s,
  RI m s -> CSTL s -> agree_out [(sp - 272, 176)] m m' -> (forall x, m x <> None -> m' x <> None) -> RI m' s.
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m m' s HRI HK Hag Hgr. open_fw.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  pose proof HK as (_ & _ & _ & Kin & _). pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  eapply (RI_transport m m' s s [(sp - 272, 176)] HRI HK Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Local Ltac cell_tower :=
  first [ apply cell_write_same; lia
        | apply cell_write_other; [cell_tower | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia] ].
Local Ltac cell_tower_at :=
  match goal with
  | |- cell _ ?m ?a ?w ?v =>
      match m with context [wbytes _ (zw ?b) _] => replace a with b by lia end
  end; cell_tower.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition rb_clob1 : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition rb_clob2 : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

Lemma rb1 : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (W + (ds_strstart s + ds_lookahead s)) -> getr regs 12 = zw more ->
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0x20c)) -> getr regs 9 = zw more ->
  0 <= more <= 65536 -> cs_avail_in (ds_strm s) <> 0 ->
  let ai := cs_avail_in (ds_strm s) in
  let len := (if more <? ai then more else ai) in
  exists R m',
    (len = 0 /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
     /\ RI m' s /\ LREGS R /\ getr R 10 = zw 0 /\ getr R 9 = zw more
     /\ (forall r : reg, reg_in r rb_clob1 = false -> getr R r = getr regs r))
    \/ (0 < len /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) m' s6u_rom)
     /\ RI m' (set_strm s (cset_avail_in (ds_strm s) (ai - len))) /\ RBF more m'
     /\ RBREGS R (W + (ds_strstart s + ds_lookahead s)) len /\ getr R 18 = zw len
     /\ getr R 1 = zw (addr! (AddrU.f_read_buf + 0x60)) /\ getr R 10 = zw (W + (ds_strstart s + ds_lookahead s))
     /\ getr R 11 = zw (INP + cs_next_in (ds_strm s)) /\ getr R 12 = zw len
     /\ (forall r : reg, reg_in r rb_clob2 = false -> getr R r = getr regs r)).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s more HRI HW HK HL H10 H11 H12 H1 H9 Hmore Hai ai len. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellZ HRI zsl_avail_in Z8. cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.szwrap32_u64 (cs_avail_in (ds_strm s)) ltac:(lia)) as Hu.
  open_ub HUB.
  apart 0%nat 5%nat.
  subst ai len. trim.
  (* [comment removed for export] *)
  destruct (Z_lt_le_dec (cs_avail_in (ds_strm s)) more) as [Blt|Bge].
  2: { (* [comment removed for export] *)
    replace (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) with more
      by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    destruct (Z.eq_dec more 0) as [M0|M0].
    + run 40%nat [false; false; false; true] [RVal (EVar 41)]
        [(10, EVar 37); (11, EVar 43); (12, EVar 42); (9, EVar 42); (1, ELit (addr! (AddrU.f_fill_window + 0x20c)))]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; W + (ds_strstart s + ds_lookahead s); cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
      all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
      eexists R, _. left. split; [lia|]. split; [exact Hms|].
      split.
      { lazymatch type of Hms with msteps _ _ (mkst _ _ ?m1 _) =>
          assert (Hag : agree_out [(sp - 272, 176)] m m1)
            by (repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia
                                               | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
                apply agree_out_refl);
          apply (RI_below m m1 s HRI HK Hag); intros x Hx; repeat apply wbytes_grows; exact Hx end. }
      symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
      symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
      split.
      { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
        split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
        rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
        repeat split; assumption. }
      split; [rewrite A10; f_equal; lia|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
    + run 40%nat [false; false; false; false] [RVal (EVar 41); RVal (EAdd (EVar 38) (EVar 44))]
        [(10, EVar 37); (11, EVar 43); (12, EVar 42); (9, EVar 42); (1, ELit (addr! (AddrU.f_fill_window + 0x20c)))]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; W + (ds_strstart s + ds_lookahead s); cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
      all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
      lazymatch type of Hms with context [Z_to_le_bytes 4 ?e] =>
        rewrite (Z_to_le_bytes_eqm 4 e (cs_avail_in (ds_strm s) - more)) in Hms
          by (change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); rewrite ?szwrap_eqm by lia;
              rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]) end.
      eexists R, _. right. split; [lia|]. split; [exact Hms|].
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?m1 _ _) _) =>
        assert (Hag : agree_out [(sp - 272, 176)] m m1)
          by (repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia
                                             | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
              apply agree_out_refl);
        pose proof (RI_below m m1 s HRI HK Hag ltac:(intros x Hx; repeat apply wbytes_grows; exact Hx)) as HRI1
      end.
      split.
      { eapply RI_updZ; [exact HRI1 | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
        apply zsl_upd_avail_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
      split.
      { unfold RBF, rb_layout, rb_vals.
        eapply fields_write_other; [ | exact rb_layout_within | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                   | rewrite length_Z_to_le_bytes; lia ].
        cbn [fields]. repeat match goal with |- _ /\ _ => split end; try exact I; cell_tower_at. }
      symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (19%bv : reg) as A19.
      symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18. symex_reg HR (1%bv : reg) as A1.
      symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12.
      split.
      { unfold RBREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [exact A19|]. split; [exact A9|].
        rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
        repeat split; assumption. }
      split; [rewrite A18; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A1|]. split; [exact A10|].
      split; [exact A11|]. split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|]. fr_weak Hfr. }
  - (* [comment removed for export] *)
    replace (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) with (cs_avail_in (ds_strm s))
      by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    run 40%nat [false; false; true; false] [RVal (EVar 41); RVal (EAdd (EVar 38) (EVar 44))]
        [(10, EVar 37); (11, EVar 43); (12, EVar 42); (9, EVar 42); (1, ELit (addr! (AddrU.f_fill_window + 0x20c)))]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; W + (ds_strstart s + ds_lookahead s); cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
    all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
    lazymatch type of Hms with context [Z_to_le_bytes 4 ?e] =>
      rewrite (Z_to_le_bytes_eqm 4 e (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm s))) in Hms
        by (change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); rewrite ?szwrap_eqm by lia;
            rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]) end.
    eexists R, _. right. split; [lia|]. split; [exact Hms|].
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?m1 _ _) _) =>
      assert (Hag : agree_out [(sp - 272, 176)] m m1)
        by (repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia
                                           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
            apply agree_out_refl);
      pose proof (RI_below m m1 s HRI HK Hag ltac:(intros x Hx; repeat apply wbytes_grows; exact Hx)) as HRI1
    end.
    split.
    { eapply RI_updZ; [exact HRI1 | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
      apply zsl_upd_avail_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
    split.
    { unfold RBF, rb_layout, rb_vals.
      eapply fields_write_other; [ | exact rb_layout_within | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                 | rewrite length_Z_to_le_bytes; lia ].
      cbn [fields]. repeat match goal with |- _ /\ _ => split end; try exact I; cell_tower_at. }
    symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (19%bv : reg) as A19.
    symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18. symex_reg HR (1%bv : reg) as A1.
    symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12.
    rewrite ?szwrap32_small in A9 by lia.
    split.
    { unfold RBREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [exact A19|].
      split; [exact A9|].
      rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
      repeat split; assumption. }
    split; [rewrite A18; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A1|]. split; [exact A10|].
    split; [exact A11|]. split; [rewrite A12; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_copy : forall regs m s len more,
  RI m s -> fw_wf ws hs s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  getr regs 1 = zw (addr! (AddrU.f_read_buf + 0x60)) -> getr regs 10 = zw (W + (ds_strstart s + ds_lookahead s)) ->
  getr regs 11 = zw (INP + cs_next_in (ds_strm s)) -> getr regs 12 = zw len ->
  0 < len -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  len <= 2 * ws - ds_strstart s - ds_lookahead s ->
  let off := ds_strstart s + ds_lookahead s in
  let bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len in
  let bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len) in
  let w' := arr_upd (ds_window s) off bytes in
  exists R, msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
                             (mkst R ((waddr! (AddrU.f_read_buf + 0x60)) : word) (wbytes m (zw (W + off)) bs) s6u_rom)
    /\ RI (wbytes m (zw (W + off)) bs) (set_window s w') /\ CSTL (set_window s w')
    /\ RBREGS R (W + (ds_strstart s + ds_lookahead s)) len /\ RBF more (wbytes m (zw (W + off)) bs)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r)
    /\ rdn s6u_segs (wbytes m (zw (W + off)) bs) (zw (W + off)) (Z.to_nat len) = Some bs
    /\ bZ bs = bytes /\ length bs = Z.to_nat len.
Proof using HD2 HFW HINP HLFimg MEMCPY PV2 ROM_local.
  intros regs m s len more HRI HW HK HQ HBF H1 H10 H11 H12 Hlen0 Hlen1 Hlen2 off bytes bs w'. open_fw. open_wf HW. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _ & _ & _ & Hin).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold zsl_input in Hin.
  assert (Hrd : rdn s6u_segs m (zw (INP + cs_next_in (ds_strm s))) (Z.to_nat len) = Some bs).
  { subst bs. apply (cells_rdn s6u_segs m INP (arr_len (cs_input (ds_strm s)))); try lia. exact Hin. }
  assert (Hlen : length bs = Z.to_nat len) by (subst bs; apply fbytes_length).
  apart 2%nat 6%nat. apart 0%nat 2%nat.
  destruct (MEMCPY m regs (W + off) (INP + cs_next_in (ds_strm s)) (Z.to_nat len) bs (zw (addr! (AddrU.f_read_buf + 0x60))) Hrd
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
  assert (Hagc : agree_out [(W + off, off + len - off)] m (wbytes m (zw (W + off)) bs)).
  { replace (off + len - off) with (Z.of_nat (length bs)) by lia. apply memcpy_agree_out; lia. }
  split.
  { eapply (RI_updW m _ s w' off (off + len) HRI HK).
    - exact Hagc.
    - intros x Hx. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window s)) off bs Hwin
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w' bytes.
      rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Kwl, Hlen, arr_slice_length.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat len))), (Z.ltb_spec i (off + Z.max 0 len)),
        (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
      subst bs. rewrite fbytes_nth by (try lia; exact Hib).
      unfold arr_slice. rewrite arr_slice_nat_nth by lia. all: try (f_equal; lia). }
  split; [apply CSTL_set_window; [exact HK | exact Hl']|].
  split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split.
  { apply (RBF_keep more m _ _ HBF Hagc). apply disj_franges_cons; [lia | apply disj_franges_nil]. }
  split; [exact Hfr|].
  split.
  { rewrite <- Hlen. apply rdn_wbytes_hit. rewrite u_zw_small by lia. lia. }
  split; [|exact Hlen].
  subst bs bytes. unfold arr_slice. apply bZ_fbytes_slice. exact Hib.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_ck : forall regs m s len dst, ds_wrap ds = 1 ->
  RI m s -> CSTL s -> RBREGS regs dst len ->
  0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  0 <= len <= 65536 -> 0 <= dst < 2 ^ 63 + 2 ^ 17 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_adler32) : word) m s6u_rom)
    /\ RBREGS R dst len
    /\ getr R 1 = zw (addr! (AddrU.f_read_buf + 0x94)) /\ getr R 10 = zw (cs_adler (ds_strm s)) /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_FillWin6uB ()) [] "#+|Cp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng00S;S1BQ1Bg00b\S1C!s1$1MdS1Dp,2dsO1g00?\S1E!tS%3g005OS1Fp,3memp,1Sp,2spp,1pp,2zp!s\$p,2rap,5regs0p,3ROMf4f3O;g00:lS1G!sL$f4O2g03e1S1Hf7f3f4!t,$@:S1Ig00@US1Jg00BUS1Kg040nS1Lg00U3S1Mf6!uJ%NO2g00E`S1OQ1Ng00A1S1PQ1E!vU/Q!s6$;O1O2S1RO2O2Q1IQ1JQ1Kf6O2S1SQ1Jf6!s\'!s%>;!sw%TO1S1UO1!s$'S1VO1S1WO1S1XO1S1Y!t3+SQ1Of6g00C3S1ZQ1PQ!t]&1!s%1!ty&[O1S1\!s2%]!u#%^!s[1!xm$_O1O2O2S1`O2!ux$=Gg00>OS1a!u<41!u?71!s/1!tO,bO1S1c!s2%d!uX/eO1S1f!s8,!s<%g!t=71Q!sO5h!tf:1Q1e!sR1O1S1i!sT4_!sE/j!z<B3HFWO<!xS'j!sJ$O2S1kQ1J!s3$Q1^O2S1l!vZ$ANQ1aQ1gQ1hQ1iQ!t+RKp,1SO2S1m!s5$Zp,1Sg00CPS1nO2!t7$!t4$DY!t4\OQ1Kg00F<S1op,1p!y-%p!t>%Q!s:'g00GES1qQ1Qg0083S1r!}y&O2S1s!tZ&S1t!t]$Gb!uk`g00HjS1u!t],v!t]'!s:&Q!tA+!t>$J1!t>cK9S1w!t>,x!t>'!s:&Q!up'9NS1y!up-z!tU/L@!tUcMJS1{!tU,|!tU'{!wL+NQS1}!tC/OZ!tCcPbS1~!sI$!tD$20!y'$ZQ!s;+g00QhS21!#7q$SYS22Q1M!u|'1S23O2S24!td/VLQ!y8+Q!vP+!s,$g00Wd!u&WS25O4!u/'EQ1UO1S26Q!zH/27!sC$!tH,EQ1WO1S28O2S29!ti$Xl!ti<Q!t023!sH/O2S2:!s@$!s8'Q1YO2S2;!s}$ZD!s}C!w5&[[!v[1<!se$]7!tdIKg00^N!sh1=O2Q1OQ2=!#7s,:O1S2>O2S2?O2S2@!t3$_k!trFZQ2<Q!sz$24O2f?Q1HfGfCfDO3!tS$CQ1=g01O=S2AfHg01P?S2BQ15!tF$8O1S2Cg01PbS2DO3S2EO2g01Q>S2F!{/+O1S2G!sv-Q2AfHQ!sl&QQ!s_%HO2Q2Fg00nES2I!#6Y%!#8647O1S2J!#7h,2KO2S2LO1S2M!t2;EQ11Q!s\%S2N!t?&O!t?$fDO1!s]=2JO1S2P!sX&Q!sX%E!sX?!tx&4O1S2R!t?%S!se&T!se$!#<k&!#;k$2!{=$V!u/A!sn&W!sn&X!sn%2>O1S2Y!tYA1!tY&Z!si%[!si&\!tY&QO1S2]!tLAZO1S2^O1S2_!sd&`!u?0!t4%!z@$a!t4%bO1S2cO1S2d!vGD!sR$eO1S2fO1S2g!t1&h!t1&Z!{%,g01RCS2i!t@&!t;%O1S2jO2O1S2kO3!u:<eO1O1!t%&l!u4,!wJ&mO3O2!s$1g01RaS2nQ1>!s%$Ig01S;S2oQ1ag01T?S2pp,2fxfJ!t8$<!zj1!#A_11Q2b!t|'qO!#@/02r!tf&sfIg01UAS2tO5Q!t,'0!t,7!#A%-!s%+!s5+c!t01!t>3u!t>&vfIQ2tO5!wi&Hf0fFf!}]30!vf-3!va+w!va,2!tV3!uW5xO1S2yO3S2z!t&;2RO1S2{!t,&|O2S2}!t0$LQ1MfH!sr&!ti<!zb%~!se%30O2S31Q2FfF!s[@eO1S32!s[&3O2S34Q2FfG!s[%6Q15O1S35Q1Cg01VMS36g01XSS37f0g01Y[S38Q35Q2wQ!s/&|!s/&30!s/'3g01Z;S39Q3!st$:O3!s$%S3;!y|$Z[S3<O3S3=!ts,2f1O2S3>Q2AfLf1O2O3!#N%$i201rpB1120!zk/i211RpB0121O2f0!so,JQ2EO2Q!#6{3KQ!#6m$M!s>5!#5l%G!vX4KQ!#5V&H!sB7TO2Q!#4v3KQ!#4[$Y!s>5\O2Q!#4$3KQ!#3b$d!s>5!~o$!~A0KQ!~%%!}t6!sc0L!uc:L!uc+!uG5L!uc+I!sB7!uc8L!uc:L!uc:L!uc:L!uc7L!uc;Q!#4R,Q2oQ1a!#3A'NQ2sfMQ!#3U2v!s:&!tE&Hf0fJfK!s4%!}X0!}8-L!}85!|p%J!s;2!|P$K!s;$35Q!{;+!{2%P!{2/!{,5!{$7N!x':O!x'+K!wg4O!x'+L!sB7!x'8O!x':O!x':O!x':O!x'7O!x'<!sa/P!uI+!u,5P!uI+M!sB7!uI8P!uI:P!uI:P!uI:P!uI7P!uI9!zL>RQ2sfQ!zL6Q!zL3NfO!s4%!zL;P!zL;N!zL7O!zL:T!zLUR!wi+N!wM4S!wi+P!sB7!wi8S!wi:S!wi:S!wi:S!wi7S!wi:!s_/T!u'+Q!u'4T!u':T!u':T!u':T!u':T!u'7T!u'7!yl>VQ2sfU!yl6U!yl3RfSO!yl@T!yl;R!yl7S!yl:X!ylUV!wK+S!wK4W!wK:W!wK:W!wK:W!wK:W!wK7W!wK8!s]/X!te:X!te:X!te:X!te:X!te7X!te5!y0>ZQ2sfY!y06Y!y03VfW!y0AX!y0;V!y07W!y0:\!y0UZ!w,:[!w,:[!w,:[!w,:[!w,7[!w,6!s[/\!tK:\!tK:\!tK:\!tK7\!tK3!xP>^Q2sf]!xP6]!xP3Zf[!xPA\!xP;Z!xP7[!xP:`!xPU^!vk:_!vk:_!vk:_!vk7_!vk4!sY/`!t1:`!t1:`!t17`!t11!wt>bQ2sfa!wt6a!wt3^f_!wtA`!wt;^!wt7_!wt:d!wtUb!vQ:c!vQ:c!vQ7c!vQ2!sW/d!so:d!so7d!so/!w@>fQ2sfe!w@6e!w@3bfc!w@Ad!w@;b!w@7c!w@:h!w@Uf!v7:g!v77g!v70!sU/h!sU7h!sU,!vd>jQ2sfi!vd6i!vd3ffg!vdAh!vd;f!vd7g!vd:l!vdUj!uu7k!uu,feQ!#|?&j!vX,BQ!#l{&dMS3?fkO1O2Q1s!ty,!sH,j7S3@!sH'!#kq'!sO511PS3A!sO'y!sO2g042HS3BQ22Q1M!sL$1Q23!sn/1DfkO1Q!$#B'!sB0r!sB%!tN/!s?%y!s?%!t>,!vN,!xi>oQ2sfn!xi6n!xi3kfl!xiAm!xi;k!xi7l!xi:q!xiP!w;&Q3?!tM$!x%8Q3@fn!w|BQ3A!sJ'!ww3Q!wr+n!wr9n!wr>n!wr;n!wr<!u35o!u3Fo!u3Co!u39o!u3>o!u3;o!u39!y}>sQ2sfr!y}6r!y}3ofp!y}Aq!y};o!y}7p!y}:u!y}Y@!tM$!wSCr!wSCr!wS9r!wS>r!wS;r!wS:!te5s!teCs!te9s!te>s!te;s!te7!y8>wQ2sfv!y86v!y83sft!y8Au!y8;s!y87t!y8:y!y8YA!tM$!w,@v!w,9v!w,>v!w,;v!w,8!t?2w!t?9w!t?>w!t?;w!t?5!xD>{Q2sfz!xD6z!xD3wfx!xDAy!xD;w!xD7x!xD:}!xDO!v_+y!v_9z!v_>z!v_;z!v_6!s{/{!s{>{!s{;{!s{3!wZ=p+01@Q2sf~!w]6~!w]3{f|!w]A}!w];{!w]7|!w]9p+01B!|~R1Df}!vI>~!vI;~!vI4!s]-!v;$!s`:!sB+!~8-!w+@DQ2sp+01C!w/5!s=,!w2,!t-$p+01A!w8@!vJ$!w;:!tq&!w>4!s|%!wA<F!wASr!tS&!vF<C!vF1g043Wg0444Q!s]%!#6,%O1!|o%!vL$O1O1S3CQ23f9O6!su&!#6T%CO2Q24O3g02>n!$5t$!$5o'3HUBO4!sV%g02>NS3Dp,1SQ2CO2Q1K!s\$@<!s\:O!$?B'g02AJ!sL>!$1j+2g02B[!tU>Q3D!sT+!tU0Cl!s\C!$<V'Q!s\,E;!s\Cu!s\6F!uC:2!z$$HQ!$J|Tp+0!wr%LO;!$+f$[;S3E!$:a-p+01N!tF1+01MO9!sV%\AS3F!t;&!t,/+01NO4!sJ%]MS3G!s8$Q!$5C'jO2S3HQ1j!{A%!sF&!xT$1n!s:0!$C/'!#J%'!s?+u!s?;!w:+z!s?2!x1'1}!s?$g01^RS3Ig01_Z!vU3dsO4S3J!vr&!uG$!}=%=g01`eS3K!wv$A!sG%f0O1g01a>S3LQ1@O1S3MO3O1S3NQ!sP++01Pf1O1Q!sB%!$%_&21x!}[$2!w\,NO1!}h/!s$%!#4L@Q!#4L%P!#4L8P!#4L5M!uM-!#4L=O!#4L=M!#4L9N!#4L<S!#4LK!zI5P!zI4O!zI$Q!zD;Q!$?G$!xp%QQ!z24Q!z26Q!z2;Q!z2;Q!z2;Q!z24Q3IQ!yl/Q!yl'Q!y@2S!y@4!y;3Q!y;7g045D!vU3R!vU++01Qg01biS3Og01cDS3P!sTAO8!|8%dPS3QQ1a!sH'p!v},g01e\S3R!sD<ffS3S!sD<h0S3T!sD'!vO+!#4h%1S!zD&QO1O6g01i<S3U!sr,2zp!sG-4!u}'f1O3O9g01jFS3V!t',!~E$!$7t%2fO1S3WO1S3XO2S3Yg01kIS3ZQ!s%'g01khS3[!#:i$\O1S3]O1S3^Q1D!tA'5g046M!t0&S!u5<RO1Q3OQ!u_+!sP@O6S3_Q!u]+S!u]/RO1O4S3`g01nQS3aQ!vx+!wz+RO4S3b!z'$_Q3`O2S3cQ3aQ!wh+!sP1d!sP$bQ3cO2S3e!sP$Q!sP8f!sP$dQ3eO2S3g!sP$!yU4S!yU/R!yU$Q3fQ3gO2!ux$E!sW=!~3'R!~3AS!~3/S!~35S!~36S!~3;S!~3;S!~3;S!~3DS!~3;U!~3DS!~37p!#7N$!s$-7Q!{<+S!$SO-!$As0!zw$O1S3hO1S3iO2S3jQ!{F-Q3^O1S3kO1S3lO1S3mO1S3np,1S!{>$7W!t2&T!zl<S!{>2!sP@O6S3o!{>,T!{>/S!{>%pQ!{9/T!y^'SO4S3q!w1$oQ3pO2S3r!{90!sP1s!sP$qQ3rO2S3t!{90!sP1u!sP$sQ3tO2S3v!{99T!{9/S!{9&uQ3v!{9;T!{94S!{9AT!{9/T!{95T!{96T!{9;T!{9;T!{9;T!{9DT!{9;V!{9DT!{9;O!{9;T!{963W!{1%wO2S3xQ3n!#@/+S!{M$5g01lGS3y!#P\$!tH&Q1B!s~,VQ3YQ3^f0O5i231zpB0123f2!#Q++fEO6!sV,U!sV%!#QK,5Q!t-+!s8%!t-0W!t-,!t%&0!$Jm&p+01R!t&/!tZ&!$N['5g02H^S3zg02I?S3{g02JHS3|!t&'g02KOS3}p+01Xg02LTS3~!tM$8Q1B!y6$!s0$!#H4'!vI$40!s<&!yB+!s5&u!s51w!s51{!s51!$^o&!s6'!#P5&!s6'y!s62K!tc&!vb%!s1'T!sE'!x#'V!xA$41Q39Q1BO1!x~0!s$0g02M1S42!s0$N9S43Q3?!si&Q3A!s0+@!s0'!#Q>'!t2$O4g02O?S44O4S45O3S46g02PDS47g02QMS48!#5o0!s%nnO1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VQ3iQ3nQ48Q!sP%WO4S4XQ38Q!z:$RVS4YQ3<g02S_S4ZQ4Wg02TQS4[Q1KO1O4S4\!sT%Q!sO'UZS4]g02VLQ2UQ4WO2S4^Q!sW-_!sW'7Q4WQ3XQ3!sE%!$WG'4`O4S4a!s~/Q4ZQ4`!sM$!uC$bO4S4c!sH1]!sH$!sb$d!t1-VQ3w!uZ&!wa8!v$%eO1S4fO1S4g!tR%hO1S4iO1S4jO1S4kO4S4lQ39Q3{O1O3S4mO3S4nO3S4oO3S4pO3S4qO3S4rg02[\S4s!~o,jQ3!#X0&Sf3g02X^S4t!}h'1B!#UL$!sD$0O3!#3=$Q2Dg020@S4u!~?$9g020\S4vO1g021HS4wQ!s3'hS4xQ!#_T$S4yg022FS4z!|]$g0266S4{g023HS4|!s;'43S4}g024RS4~Q4~g0252S50g026ZS5!#{=$28OS52!to$3O2S53g02^GS54Q53!|]$92S55O7g02:\Q!t'&Q50O2S56g02;>f0f2g02<0S57Q36g02<JS58O2S59Q1C!s9&jf0f2O2Q58O3dg02=V!#3H$f1O3O4S5:i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!vh$7S5;!w&+f0!w$%1!s>$<f0p,1SO1i287__arith!sh$8i29;liafast_de!t4%9Q!#\s%!$hW%qQ2Cg02^nS5=!~@$O2O2S5>O2g02_NS5?!sT$5>Q2DQ!x4'!wz$Q!x&&Q4yQ!wn,2dS5@!vd+4}Q!w_$Q!wZ$5RS5A!sB7Q4{!s=8!x0'7ES5B!vl%O2S5Cg027hS5D!x0$Q55O7S5E!skC`1S5FQ1BQ53Q!st&!$`-:2Q2^!#V&%!s$-S5GO2O3Q5Dg02:9S5H!st$!sq%QO2S5IQ10Q1]!|j$5J!ti+KO7Q3LQ4~O1Q!uw:!u5BQ!zt$9RS5LQ!tE&IQ1<O3S5M!t5+NO7S5OO8Q56Q5:!y|%!yp%!yg%!y_%!t|$!%%5&!{K$P!$mk$f0Q5GO!$xu%5QO!%%\,1O2S5RQ1Of1Q!%%x$S5S!#AZ,7!zA%p+01MO2!z;%!z+%O3O6O8Q2nQ4w!#\=$5TQ5TQ!#Y_%?Q5TO1S5Ug02Y<S5!#?:&XQ2FQ1Zg02`TS5WQ!#>k$YQ!#>f8!#>Y~!#>YGVQ!#>d2!#>Y+!#Ct$5X!#>YDQ42O3Q!#>O'W!#>O'W!#>O'W!#>O-!t$$O4Q44O4S5YQ4VO2S5ZQ3iO2O1Q3nO4g02Z=Q5T!xW%[O!#j'%g02Z_S5\f0O1Q5WQ5Y!#;&$5]O3O2i2:2bs!yD$:O2eQ!#C@+Q45Q4XO4eQ3zQ3{Q46Q4\Q4q!~zGQ!~u9!{]BCQ5L!~D/^!|W'g02b=S5_!szV3Q54Q5C!sz&!z^$!|@EO!|=+`!#7'%1!#iF&baS5a!{t+!{z2fA!{w1!#K9&BQ5!vm%WO2!s1'!#?E%2S5bO3O1!w@4\!w@1_Q4pf@!st1^O2Q5bO3!sb4_!sb1aQ4oQ!#=t-!#I9-!s-'f0Q4tQ!#6#%!s>$!#9w%!sG,!#>#,Q4u!xm3g02]ES5c!wQ&!xw&!wdAB!t--O2S5d!wt$d!wt&!wp;!tf1!sf+3f0!#;Q&;7!#;Q%!s7$;Q3D!sT,!#;Q+Q5=Q3^!#;L&eO2Q5?!sN+5e!u]9Q!uX3!#;+U!{Q$D!u_-!sSAdQ!#8X/0Q1:O1O!|6'!vF?!#7z%!w%,!{B$!$s1&?O2O2!vS'!vH%!#7i+!#7a-5UQ!#7T2Q5]Q3X!#4&$^O4Q!#3v+Q!#3q0`O2O3!#j?%!#3h6a!zj1cQ4n!w?K!~nW!yx%I!~n+!yzKQO3Q!~W'!vQ1!~C4`O2S5f!s4'b!uv$!~>5c!un1dQ4mQ57!{v0!s}'fQ5f!~D6d!sh1!#Ib'!~I0xQ3nQ41Q41f2!~?&4!~:-5X!~545;Q5<f0!#:s+X!#:s$gO1!um-9Q3DQ41Q5>!|E%!s1$!#8i^5O!#Am+!#@fJ5PQ1Of0Q1RO2S5hO2Q!#@82Q5gp+01Q!#@7:!{LDZQ3w!#<P'!{L=k!{LBlO4eg02g2!wt%O2O6!s$/g02gSS5i!sZ/!#Ow%XQ4r!#Jr$jeQ5jg02h[Q3{!t/,XQ5YO3!sU'l!s/'!#P`'!#Q''!#QV'!#R-'!#Rh'X!#P6+!s$/S5kf0O4Q!tg+XQ5YQ5kO4S5leQ5lg02ijS5m!v2$=!#v%%ZQ2EO2S5n!$zv3!sD&HO2S5o!w$&40Q2iQ3WO1S5pO2S5qO1S5rO3S5s!sb6OO2S5t!#wV%V!#HK$u!sN6QO2S5v!sN&W!sN%w!sN6TO2S5xQ2VO3S5y!sG6XO2S5zQ2YO3S5{!sG6\O2S5|Q2]O3S5}!sG6!~n$~Q2dO3S60!sG6hO2S61Q2kO3S62Q4uO2S63O2S64O2S65O2S66O2S67O2S68O2S69O2f~Q5mQ5sQ69!~7$=Q2MQ1!#zW%f0Q5rO3i2<1b!zS$<g03dT!|F$=Q2F!s%$LQ5q!#3z&=!|F%Q2FO2!}}H!#N?An`S6:Q1!#N?,2K!#Mg$4Q!#NX$!sE2!|u$3S6;!s6&5p!|a$!#>H@!~l-!}K$2If0!t7$Q1Z!s3%3wO2!sr&!#C0+2sp!#4{0O8Q5ofzO6!vq$uQ68fv!s1$wQ67fr!s1$yQ66fn!s1${Q65fj!s1$}Q64ffQ5mQ60Q63fb!s1$2Q4uf^Q2DO4!s$3!xn,5nQ2FQ!#L_'Z!#L_~!#L_^WQ!#Lj2Q5g!#LPSX!#LP'X!#LP'X!#LP-X!#LP-6<Q4VO2!$'-0!#3:$5WQ6<g02jES6=Q48Q4QO1Q4[Q5!%Fo$6>!s^4t!s^+!sV$iO1S6?!sL4v!sL1hO1S6@!sL4x!sL-[Q2UO1S6A!sL4z!sL1>O1S6B!sL4|!sL-b!sD4~!sj1cO1S6C!sL361!sL,!v,&f!v,%2j!v,%D!sY&4u!#o64S6EeQ6Eeg02kNQ6<!zF&8g02lWS6F!~&%m7S6GO2S6Hg02n@S6IQ1BQ6GQ2CQ4VO4Q38Q6HQ!s=+1QQ6>!s=52NQ6?!s=6PQ6@!s=6SQ6A!s=6WQ6B!s=6[Q4b!s=6_Q6C!s=6gQ6DO4Q39Q6H!{&7S6JO3S6KeQ6KQ5m!w5$mQ1Op!$&f+!s%~!s%SX!#]U4!s$KS6LO!sMHMO1S6NO2S6O!#[s%!#Jz&40O2S6PQ1OQ40Q!sJ%QO2S6R!sM0!%W5,6SQ1O!#4}+!sY%TO2S6U!sY'v!sH$u!sH0VO2S6W!sH'x!sH$w!sH0XO2S6Y!sH'|!sH${!sH0ZO2S6[!sH&!%Ry%!#5q'!sI%\O2S6]!u21!$DO'2S6^!s[$!#6>'1!%GK$!#rs$6_O2S6`O2S6a!sh1y!sh-b!sh$y!sh2!#\&$6cO2S6dO2S6e!sh/!#5x$2S6fQ1O!s3$Q!sQ%gO2S6h!sQ3WO2S6i!sQ&W!zq[1Q!y5IO1S6jO2S6kO2S6l!up1!#Je&Y!sN%mO2S6nQ1OQ6m!tf&6M!sA%oO2S6pO2S6q!#A;%rO2S6sO2S6tO2S6!s:$vO2S6wO2S6xO2S6yO2S6zO2S6{O2!}b$mQ6O!#@Q$p-0Q!#KSX!#f7:g02aYS6|!sE7f3O6S6}O7S6~!#L:+E!#L:Bi2=4__p!#li$=S70!u+&1IQ5Pf1O2S71Q5R!#LF-!s+$=S72f0!#fM$!#k}$!#fO'73!#ex&PO3!#Ns/!v5x6}Q5KO7S74!um+!#_{CL!#Cm%!}&$75!#a&&7!#`/C!vE%!vB+f1Q5QO2S77!#i$$!sv%8!vL5f0Q1m!v5:O4Q5mQ6RQ6{!s/$PQ6Q!vIy!#^MFjO2Q!#oU-Q6}!#mj,!#\FE6;!#X,&!vjQ!yb$jf0O2f1O2!}v&2If1!$&s$79O2!vv9l!$2=$!$C_$!z-~!z-,!yvDDQ!#qJ'!v[K6;Q5LQ!zJ+!zGU1Jf0!%db%Q1OQ79!zL$!vQ9k!vQ;!zJ&UQ6z!s/$SQ6T!#4|y^!yp1!#4YD!yF35`!y?$!#4K6f0Q1t!#=z'p!$5N$!y18!su'BQ38Q4vg02c>S7:g02cjS7;!#EY$o!#o0%ol!sR$QO2g02e]S7<!s_$\O2S7=O3Q!sV$Q!s<&ZQ3[O1O2!s6'[O2O3S7>O3g02fFS7?O2!vm'O3S7@!#iA,\gS7A!sr$!s+-!#b`%f2Q!$$L$2O2O4f2!s>'O4S7Bf!#c/'O4!#3'|26O2S7!#gl$2!s7$eO2S7D!#39'!#:@84O6S7E!xb/!}/Q!s|95O6S7F!u,B!#||%g030US7G!s4$IQ7DO3O!}e<76O8!#<,D>4__x!#_a$>!z`%i2?4__p!s:%?S7H!y}0!#5?$26f1O2f!$i/$f!%jJ%f!%ry%!xH$2!~&,f2!~%-S7I!{V4>!{\%!s+$?S7!~g$pQ29!#DW-!{r-J!{w%6!~W6WQ6yQ5mQ1vQ6V!#vj|I!#9Y0!~bMS7K!vc$JQ1Qf0!~\4S7Lf0!#I0'p,3PV2!#uk1!uJ%7HQ!vE%v!vE2u!vE2N!vE8YQ6x!vE$xQ6X!sy'KQ!tL%w!tL+HD!tL8!x~0!~V,!~E21Q7B!}{zd!}p,1cO2S7!$'`&Q!}U^!}:KQ!}5,M!}5c!},/!|}%!|z6!#y8&!}#'!|OCf0Q1xQ2;!#M;-w!y,,Ip+01M!y,8[Q6w!y,$|Q6Z!y,'0Q!#GP+!$H/3hO1O1S7N!#Gb'!#PB+p+01L!#@_~!#@_K!$4907N!$3a%!w|/S7P!x#0!#@KT!$25$!v$+O2S7QQ!#Gq:|!vD?!wS&]Q6vQ5mQ20Q6\f=!}16!#>6,Q7:!#=T0^O2!s71]!s7,=Q7>!#bD%!#=[0!~$2!s+5!#=O$4O2f4!#=>+!#=Y-!s>0!~p34!s64!sv%3O2!#f\%!#7;_!xU%!~t%\O2S7R!s4'9O2S7S!xc&!s9%7O2S7T!#7g3!#4SmCQ5DQ7S!#?:A6O6!tNE!t7GR!uBa!tm:7O6!#5lJTO!#QO$!#5a;!#5eJi2@4__x!#|F$@i2A4__x4!s4$A!#6%<!s%%!}=$2f3!#NC&!$<E&4O2S7Uf5O2Q7UQ1If8!&1N$f3f4!#@9/4!#K<0!s+5!#6q0@!s+$A!#6}120Q2@Q2=Q2<Q24!#^b+p+01Fp+01Gp+01Hp+01KO:!~Z6aQ6u!s/$^Q6`!#SR~!#SR9!#GB%!#SJ8!#LXT!#D_$!#Rx&!#L_9!#@V-p+01J!#Rk~!#RkQ!#JT$8O2O!#RsP!#ZJ/_!se,!#R{X!tO$2!#ZH%_!#Rz927!ve@!yw&eQ6t!s/$bQ6d!#ZK~!#ZK:d!yws!#A\&!y|C!#AM,p+01I!y|~!y|X1Y!y|ac!y|RS7V!z#4!&M+&!z#$c!z#7S7Wf0Q2:!vk@!z&&hQ6s!s/$fQ6g!#E+3p+01Z!t@$!s0$p!$oq$!wZ5Q7VQ!tC$!#kl'Z!sY=!tH&lQ6r!s/$iQ6k!tH3Op+01YQ1`!sm%Yp+01R!x|~!x|PL!#<G&J!$?a0_!#vn%!y7^j!#45^Of0!vP$!y4+j!#`1:!wl'Y!v}=!wl&qQ4!#;3$nQ6p!wl4!#oi+!$|A$7XQ1RO2Q7Xp!$my$!ww~!ww,5N!w2Xo!w2^5h!w'+o!w'?Q7X!v,;O4!$/k7!$/q,!#AV%g0318S7Y!$/s%[!$/s~!$/s^XQ!$/~2Q6mQ!$/sRY!$/s'Y!$/s'Y!$/s-YO1!$/s+7ZQ4PO2S7[!#hg%[Q6NO!%HA&!#wO&7YQ7ZQ4QO2S7\!sO&\!sO>RO2S7]!sO&]!sO>SO2S7^!sO&^!sO>TO2S7_!sO&_!sO>UO2S7`!sO&`!sO>eO2S7a!sO&a!sO>fO2S7b!sO&b!#@x$!sO8gO2S7c!sO&c!#:K$!sO8hO2S7d!sO&d!sO>iO2S7e!sO&e!#54$!sO8jO2S7f!sO&f!}Q%2!$1M7!s$%S7geQ7geg032=Q7ZQ38Q6Fg033GS7hQ1BO2S7iQ6IQ!s4$Q4PQ6NO4S7jQ38Q!s@0Q!s@&k!s@4R!s@&l!s@4S!s@&m!s@4T!s@&n!s@4U!s@&o!s@4e!s@&p!s@4fQ6_O4S7q!s@4gQ6cO4S7r!s@4h!s@&s!s@4iQ6jO4S7t!s@4jQ6oO4S7uQ39Q7iO1S7v!}e;S7wO2S7xeQ7!#c+$!$du+!}{,[!}{+[!}{+[!}{/!#8}%yQ3[f0O6S7z!xk&zQ1EQ1TO1S7{O2O2pB1122S7|!t4$!t:O7y!#p5&!t0%}!t0&}!#Ax%!t$'~!t$X\!s{$80!s{%80!s{181!s{X]!s{%!#=W$Q82Q!uz08!$:G$S84O2S85O2Q1Bg033fS86!t',f0!$N&%2!tN/g035?S87!sN1S88!t9&8!t90eQ7|eQ5mQ7~Q85!t5%6RS89!u0,!t5<7kS8:!sN1S8;!t5&;!vE0eQ7~!t5$81Q84Q1BQ89!v0,!t09Q8:!sI1S8<!t'&<!t'281!t'%3!#m~%86Q7y!s|;7!sB&S8!&\R%8=!v1283e!#=G,!xN2g039>S8>!#=:%]!#=:~!#=:^Z!s1,Y!sE&7!$kYT!{&=!#=-&8?!~8%3S8@!vn&@!vn0!|-38>Q8?!}g-3S8A!s_&A!xF0!s_:\!sZ%B!sZ&B!sZG]!sZ%C!sZ&C!to1!#9t+S8DeQ8Deg03:D!xP&\!xP~!xP`Y!s1,!#Bo%!#Hs+ZO1O1!x\TZ!x\+Z!x\+Z!#7s-Z!#Bp,Q!#9R13[Q7{!s=6!xW%Q1Y!sB6\!s=9]!sp%!#:9,2S8EeQ8EQ5mg03;NS8F!$Z+%\Q8?Q6Ig03<WS8GQ36g03=^S8HQ!%/O$!$>5%dO1O1S8IO3S8JQ3<O4S8KO4S8LQ1IQ!su3Q!sp$Q8H!%-k%1E!sh$S8MO3S8N!sf&OO4S8P!yV$Q5!&t}$KQ3jO!$3=$!#q],8IO2!#MF$!#M0`!$<B,!#h[E!#q$13i!$VK,!#LwO7!#ph$K!$#C$!sn$!#Lx8!#s~1N!#O}o!#rz,!#soN8I!#so'M!usXQ!x<%f!x5-!#sUFN!#Ok3!#4D'1ZQ5WQ8?!$z_$8Q!vq&!yL&8Q!t7,O2eg03>eS8RQ8?Q8JO2eQ36p-0g03?kS8S!zh'KO3g03@HS8T!{1-g03AMS8U!sL-S8VO4Q!sv&VO2n010!s#$20101eQ8L!#<;$P!#Uf%!{<&Y!tn'p,1SQ8M!{7~!{7LX!{7jX!{7=!$Ds'!#]&p!$DTK!{22M!{2b7!{2,M!{2@m!un:!{,9WO2S8W!vg&!{,'W!t2,O2e!z0'N!{$+Q!z{,OO3Q!zv0Q!zq,OO3S8X!zq,X!zq6P!#C7&g03Aj!sn/38Q6F!sq%O2S8YQ8KQ38Q8YQ8OQ39Q8Y!#;f$S8ZO4S8[eQ8[g03C4p,2fxQ1ag03DAS8\Q4DQ38Q36Q3<!s/@9Q36!#<b+S8]Q38Q1?Q6GO1g03EMS8^Q4W!#=i%!s>%Q8^Q4`!s95k!#=[%!s9%!s|'S8_Q6JQ7wQ8Zp+01^Q!#@&~!#@&W[!s1,!#E_%!#@&+\!#@&HS8`Q42!#@'+\!#@''\!#@''\!#@'-\!#@''Q2r!%j1%]Q2tg03FSQ4[Q2uO1S8aQ38Q6GQ48!#@#$!s4&[Q2x!s4+6>!sK-]!sK,8Q3^!s40k!s40l!s40m!s4,V!s~'@!s8'k!s8'?!sA48Q4=!so/4>!s40?!s40@!s40A!s40B!uF,!t4+A!s/'B!sO'b!s8'C!s/'D!sj-I!sx0J!s40K!s40L!s40M!s40N!s40OO!xm$!{9$3!s$aS8bQ39g03G]S8cO1Q3ZQ4j!t<%7iQ!#[L'!#[;'!#[&'!#Zq'!#Z`'!#ZO'!#Z>'!#Z,'!#Yt'!#Yc'!#YR'7uQ!#G/46o!#G/<!sB8\!s=9]!s=9^!s=9k!s=9l!s=9m!s=9n!s=849!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=%!#a^<!s$cQ38Q8GQ8J!s/'NQ39Q8!~|&Q39!#=X%8G!%,Z$!sB%Q38Q6F!s%'G!#g0$8dQ7hO2S8eQ6GO2S8fQ6IQ!s4$!s/$dQ7hQ6I!sV%!%U{$O4!%-T$4k!ur%!sYBWQ3XO4!%7U$4`!sYHVQ3i!t4+WO4!u8$f!#5R'9S8gQ5kQ57!#iO$HdS8hQ4w!%,a$2S8!wS$!s9,Q!sU$O4S8jO2Q1CQ8ig03InQ1aQ!#@5$58Q8]Q8_g03K0Q2r!#>k$g03L=Q1BQ8`O2Q8ZO5Q!%-n&8Q8jO3dQ59g03L]S8kQ16f0O1Q16f1O!#ci$CQ16f2O1f1f0!%G=+3M;S8lf3f2O2Q!s/$1O2O3S8m!#E-$!%#z%8l!''v$!s/%0O2!sh&6f3O1!sA$!%~T%S8nQ8!%/q$6f4O1!t$$!sB&g03Mef2!tO%f0n20!#D6&12!s-%0i2B2b!#a,$Bi2C2b!$gx$Ci2D1n!s1$DS8oQ!uW48npB112B!s+$C!s+$DS8pf0Q1<Q2sQ2FQ2rO1S8!%+Z&2rO!%9Q&8l!sK%!uT$Q1<Q8qO2O3dO4i2E1HpB212Ef4f3!u1&L!&'T-g03NIS8r!#\[%_!#\[~!#\[^\Q!#Cb2!#CW+]!#\[W]O!#CV&!s0$@!s0'!#CV']!#xM-8sg03OOQ8gO1S8t!zA%IQ35Q1CQ36Q!'3u$3PTg03Q]Q6Jg03RfO2Q8tO2O2Q3<O3S8u!$~o%!&,h'a!&,h4!w[%SjS8v!#Jg%^Q8sQ8gO4!&0I4_!#E>%^!&0I3FQ5WQ!u+$To!u+&wO2O1g03V2S8xQ8!s_%g03W:!sG&yO3!&0z%!#bm$!zo$1!&1u1!yB+`!yB~!yB`]!yM4!yB,^!yBX^!yB+^!yB+^!yB/^!yB0zQ!y80!xe5b!xe8Q!x`+_Q8z!x`:`!x`&_!x`:zQ!xV%Q8xQ8z!ss&!xG9!&7<@a!t7&`!&7<8`!&7<5]!v%%!s:$!&7<=!'Zy&!%/h,!&7<']O!&7<8!&n3$!&7<7c!&DbL!{#1b!{#~!{#`_!s1,^!{#3`!{#X`!{#+`!{#+`!{#/`!{#0{!{#Cd!{#BaQ8{!{#:b!yn&a!{#:{!{#/{!ss&!{#3!x60c!x6~!x6``!xA4!x6,a!x6Xa!x6+a!x6+a!x6/a!x60|Q8tf1!x652A!#A_$!x<&e!x<BbQ8|!x<:c!x<&b!x<1!%:o&8|!x</|!ss&!x<1!#45@e!t/&d!#458d!#455!u&%!#45C!'ik$8}!#489a!#489b!#48<g!#48K!zz+e!zz~!zz`b!s1,a!sE&8}!znTc!zn+c!zn+c!zn/c!#wx-8tf3!zk86!zk-h!zkBe!vx&f!vx~!vx`c!w'4!zR,d!~tXd!w++d!w++d!w+/d!~t0~!~&:f!|y&!'$T14!~&'~!~&/~!sP%!~&3!x&57!x&-i!x&Bf!x&&g!x&~!x&`d!x54!x&,e!x&Xe!x&+e!x&+e!x&/e!x&/90!x&:g!x&&f!x&15!x&&90!x&-90!sP%!x&0!#7+@i!t,&h!#7+8h!#7+5e!t3$!#7+Cg!#D;=e!#7%9f!#7%<kf1O2S91!#7+G!zh29!zh$!sb3!z_0i!z_&j!z_~!z_`g!s1,f!z_3h!z_Xh!z_+h!z_+h!z_/h!z_02!z_:j!yX&!'1S18!z_'2!z_/2!sP%!z_1!wN/j!wN&k!wN~!wN`h!wY4!wN,i!wNXi!wN+i!wN+i!wN/i!wN03!wN:k!wN&j!wN19!wN'3!wN/3!sP%!wN-!#3,@m!t'&l!#3,8l!#3,5i!t1$!#3,CkO1O1S94!#309i!#309j!#30<o!#C3L!z4'l!z4&m!z4~!z4`j!s1,i!sE&94!z$Tk!z$+k!z$+k!z$/k!#C;/!y}8n!xx&m!xx1<!y}&!vf%n!vf~!vf`k!vq4!zH,l!}tXl!vr+l!vr+l!vr/l!}t05!}</5!vg%!}<0!w63o!w6&!';3$S96!w9+!%m@$uO1S97!sH,O3S98f0!{L$2!su&!s[3!wn+o!wn~!wn`l!wy4!wn,m!wnXm!wn+m!wn+m!wn/m!wn09Q8a!wn+9!v}%39Q8!'G{$!ws:20!ws&o!|'1>Q!wh%!s=%!#4I&ef0O1Q98Q8oQ!#m$'vQ97!#lx&u!#lx2v!#lx'97!#lx%!#ls$!#6Y&B!sM$uQ2Dg03X>S9:!s7%O2dO3S9;Q97O3!%t>%97!sY$!u932!u9%21!z-&<!u<+@f0!s?,O!%&]$<f1Q2vf0O6!sp51!sp&0!v'1?!#9&$!s=&O3g03Xa!#9q<23!sm&2!#9q7!s=&!#9q0o!t-$!#9qB21!#9q$=O1S9>!#9t7o!#9t820!#9t;25!#9tFf@Q5m!}S'!w$-!uJ&1!uJ1!zj$n!t^%3S9?!uG-Af@Q!'~N$y!tw/!s>%|O2!uf00!uf%!''D1!sR$30!sR$!t7$!sE73!sE+o!uq42AfB!#Oq+24!uw=S9AO2f0Q5mQ9?Q9Ag048a!x3$!uZ/Q3;p+01jf8Q59O8g03ZMS9B!uN,!+%I1Q9:!s7-!{Q&CQ35eS9DO2S9E!#5J-22!#5J~!#5J^o!s1,n!sE&9@!#5>R20!#5>&!s0%@!s0'!#5>&!xt%!#5>%g03ZkS9FQ8bQ9D!wk$1Q2yf<Q9DO1Q5!#3%$yO2!'/S%=Q9E!z%%!wV+A!wV&2{!wQ,2{!wL&G!wL%HO2S9I!wL03!wL~!wL_20!wW4Q9=!wLT1!wL+1!wL+1!wL/1!#BH-!wG&H!wG&9>f=Q9H!wG+9>!wG/IQ9>!wG/B!wG'~!wG-~!wG&J!wG%KO2S9L!wG04!wG~!wG`1!wR4!#4p+2!#>9V22!wS+2!wS+2!wS/2!wS6K!{t'!#8?&f>Q9K!{{,!#8V'!wa-L!#8m/!wh+C!wh&32!wh,32!wh&M!wh%NO2S9O!wh05!wh~!wh`2!ws4!wh,3!whX3!wh+3!wh+3!wh/3!wh6N!wh02O1f?Q9N!wh22!wh1O!s=-3Q!&:y,fD!#<69D!#<644O!#]p%S9P!sR2!#<6+!t1%S9Q!sH3!#<9'!uK$3S9R!#<<2F!#<<,8!#<<4S9SO2S9TO2S9UO2f!u>$9PQ9Uf2!s1$QQ9Tf1!s1$RQ9S!#^N$3=f>f1g03\0f1Q3;Q3;Q59f0O5O2i2F2HrpB012F!s+$0!$mz&i2G3A1!%ZB$Gi2H3A1!&6Y$Hi2I3A1!&GR$Ii2J2A!s?%J!s_'K3Hms!s9$K!#E{$i2L4__rc!s4$L!t6$Ki2M4Hinv!s4$Mf1f0O2n211100001012!s/$0!#L=$Ei2N3Hf!tw%N!sSEO2H!+<F$O!sRC!#Bt%!sL&0!sL-122000i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc!vN%Ui2V3Hs!v$%V!#Yp@Y!#Jq%X!#Yp8X!#F}5Up+01V!#F}:5XO!#Ya8U!#Fk8!&Bf$!#Ya8[!#YaHei2W3C4!$ZH$W!s+%i2X3Z9!%[l$Xi2Y3Z5!s3%Y!sF'Z2_H!sh$Zi2[2H!&{`$[!x9?!y|%\4UINP!s4$\i2]4UPV!{#%]i2^4UHD!s4%^i2_4UST!td%_i2`4UST!{'%`i2a3US!s3%ai2b3US!sN%bi2c3KIL!s3$ci2d3Kh!&_G$di2e3Kw!s3%e!yb+0!z\;f3Kw!{1%f!sSEg3Ki!$>e$g!sSEh3Khl!s3$h!sSEi3Kp!sS%i!sSEj3Kw!sS%j!|;7!sS'!wN%k3Q2!'#Z$ki2l3Q2!%Sj$l!x0+!t5<m3Q2!#Pn$m!~DEn3Q2!z$%n!tb?!sS%o3Q2!$BX$o!sSEp3Q2!s3%p!sSEq2Q9!s2$q!sREr3Q1!sS%r!sSEs2Q!uU%s!sREt2Q8!s2$t!sR=i2u3HQ'!wl$u!'^V=H!#VM&r!#@D&<Q2rO!'xR$=efG!#4?29;!s>-!#4@+fDfE!#<B10Q9C!#<Z60Q9G!#<Z,fFO!#sI3!sL%J!sL$!+[C50Q9M!sB%E!#4d&!$Be+Q38Q35Q9C!s/'G!s/'J!s/'MQ!+OJ+!$B{%!#5J-fJ!#5GKv4Lil!{r%vi2w4Lai!s4%wi2x4Ln!s4&xi2y3Lh!#8t$yi2z3Lw!s3%zi2{3LIN!s3${i2|5Lstrm!s5$|i2}3LHD!s3$}i2~3LPV!s3$~i302LWpB2130i312LS!s2$1i323Lsp!s3$2i334HdstpB0133i344Hlen!s4$4i353Had!s3$5i362HQ!s2$6i372HK!s2$7i383HRI!s3$8i396Hwra!&5<$39i3:3!t'':i3;3!t&';i3<1s!s1$<i3=1m!s1$=i3>4reg!s?%>o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_adler : forall regs m s P (d : list byte) adler len more,
  RI m s -> CSTL s -> RBREGS regs P len -> RBF more m ->
  rdn s6u_segs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) <= 65536 -> adler_canon adler ->
  getr regs 1 = zw (addr! (AddrU.f_read_buf + 0x94)) -> getr regs 10 = zw adler -> getr regs 11 = zw P ->
  getr regs 12 = zw (Z.of_nat (length d)) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_adler32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0x94)) : word) m' s6u_rom)
    /\ RI m' s /\ RBREGS R P len /\ RBF more m' /\ getr R 10 = zw (adler32_upd adler (bZ d))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s P d adler len more HRI HK HQ HBF Hrd HP HPl Hdl Hcan H1 H10 H11 H12. open_fw. open_rbregs HQ.
  pose proof Hcan as ((Ha0 & Ha1) & _ & _).
  pose proof HRI as (_ & _ & MF & _ & _ & _ & _ & _ & _ & _ & HROMm).
  apart 0%nat 2%nat.
  destruct (ADLER m regs adler P d (sp - 144) (zw (addr! (AddrU.f_read_buf + 0x94))) Hrd
              ltac:(lia) Hcan ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; eapply mapped_sub; [exact MF | lia | lia])
              ltac:(unfold ADLER_FR6U; lia)
              HROMm ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 Q2 H10 H11 H12)
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  unfold ADLER_FR6U in Hag. replace (sp - 144 - 128) with (sp - 272) in Hag by lia.
  split.
  { apply (RI_below m m' s HRI HK); [|exact Hgr].
    eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx |- *. lia. }
  split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split.
  { apply (RBF_keep more m m' _ HBF Hag). apply disj_franges_cons; [lia | apply disj_franges_nil]. }
  split.
  { change (reg_get R 10 = zw (adler32_upd adler (bZ d))). rewrite A10. unfold adler32_upd.
    rewrite (adler32_z_spec_canon adler P d Hcan) by lia. reflexivity. }
  exact Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_st : forall regs m s A len more,
  RI m s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  getr regs 10 = zw A -> getr regs 18 = zw len -> 0 <= A < 2 ^ 64 -> 0 < len <= 65536 -> 0 <= more <= 65536 ->
  let st1 := cset_adler (ds_strm s) A in
  let st2 := cset_next_in st1 (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x94)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw len /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s A len more HRI HK HQ HBF Hni Hnl Hti H10 H18 HA Hlen Hmore st1 st2 st3.
  open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  assert (UINP1 : 0 < INP) by (destruct HINP as [UI|UI]; [exact UI | lia]).
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  unfold RBF, rb_layout, rb_vals in HBF.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 0 8 8%nat _ HBF eq_refl eq_refl) as F8.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 1 16 8%nat _ HBF eq_refl eq_refl) as F16.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 2 24 8%nat _ HBF eq_refl eq_refl) as F24.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 3 32 8%nat _ HBF eq_refl eq_refl) as F32.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 4 40 8%nat _ HBF eq_refl eq_refl) as F40.
  clear HBF. cbn [nth rb_vals] in F8, F16, F24, F32, F40.
  replace (sp - 144 + 8) with (sp - 96 + -40) in F8 by lia.
  replace (sp - 144 + 16) with (sp - 96 + -32) in F16 by lia.
  replace (sp - 144 + 24) with (sp - 96 + -24) in F24 by lia.
  replace (sp - 144 + 32) with (sp - 96 + -16) in F32 by lia.
  replace (sp - 144 + 40) with (sp - 96 + -8) in F40 by lia.
  assert (HRI1 : RI (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm s st1)).
  { eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_adler; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK1 : CSTL (set_strm s st1)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  assert (HRI2 : RI (wbytes (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (zw strm)
                    (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    change (set_strm s st2) with (set_strm (set_strm s st1) st2).
    eapply RI_updZ; [exact HRI1 | exact HK1 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat. apart 0%nat 5%nat.
  runx 30%nat [false; false; false]
      [RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43); RVal (ELit (addr! (AddrU.f_fill_window + 0x20c))); RVal (EVar 32); RVal (EVar 45);
       RVal (EAdd (EVar 32) (ELit 5932)); RVal (EVar 39)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (18, EVar 41); (9, EVar 41); (10, EVar 44)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); A; more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  all: try solve [rewrite Q2; f_equal; lia].
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6uA.CSTL in *; dsred; exact HK|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
    rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
    repeat split; assumption. }
  split; [exact A10|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* E14: +0x60 with wrap 2: `beq wrap, 2` at +0x78 taken, +0x98: a0 := strm->adler, a1 := buf, a2 := len, jal crc32
   (ra := +0xa8) *)
Lemma rb_ck2 : forall regs m s len dst, ds_wrap ds = 2 ->
  RI m s -> CSTL s -> RBREGS regs dst len ->
  0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  0 <= len <= 65536 -> 0 <= dst < 2 ^ 63 + 2 ^ 17 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_crc32) : word) m s6u_rom)
    /\ RBREGS R dst len
    /\ getr R 1 = zw (addr! (AddrU.f_read_buf + 0xa8)) /\ getr R 10 = zw (cs_adler (ds_strm s)) /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_FillWin6uB ()) [] "#+wvp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng00S;S1BQ1Bg00b\S1C!s1$1MdS1Dp,2dsO1g00?\S1E!tV/FO3g005OS1Gp,3memp,1Sp,2spp,1pp,2zp!sd$p,2rap,5regs0p,3ROMf4f3O;g00:lS1H!sL$f4O2g03e1S1If7f3f4!t,$@:S1Jg00@US1Kg00BUS1Lg040nS1Mg00U3S1Nf6!t`%OO2g00E`S1PQ1Og00A1S1QQ1FQ1EQ1;O1O2S1RO2O2Q1JQ1KQ1Lf6O2S1SQ1Kf6Q!uV&!s%>;!t7%TO1S1UO1!s$'S1VO1S1WO1S1XO1S1Y!t3+SQ1Pf6g00C3S1ZQ!t],1!s%1!vs&[O1S1\!s2%]!u#%^!s[1!xh$_O1O2O2S1`O2!uk$=Gg00>OS1a!u<41!u?71!s/1!tO,bO1S1c!s2%d!uX/eO1S1f!s8,!s<%g!t=71Q!sO5h!tf:1Q1e!sR1O1S1i!sT4_!sE/j!z/B3HFWO<!xS'j!sJ$O2S1kQ1K!s3$Q1^O2S1l!vZ$ANQ1aQ1gQ1hQ1iQ!t+RLp,1SO2S1m!s5$Zp,1Sg00CPS1nO2!t7$!t4$DY!t4\PQ1Lg00F<S1op,1p!y-%p!t>%Q!s:'g00GES1qQ1Fg0083S1r!}t&O2S1s!tZ&S1t!t]$Gb!uk`g00HjS1u!t],v!t]'!s:&Q!tA+!t>$J1!t>cK9S1w!t>,x!t>'!s:&Q!up'9NS1y!up-z!tU/L@!tUcMJS1{!tU,|!tU'{!wL+NQS1}!tC/OZ!tCcPbS1~!sI$!tD$20!y'$ZQ!s;+g00QhS21!#7l$SYS22Q1N!u|'1S23O2S24!td/VLQ!y8+Q!vP+!s,$g00Wd!u&WS25O4!u/'EQ1UO1S26Q!zH/27!sC$!tH,EQ1WO1S28O2S29!ti$Xl!ti<Q!t023!sH/O2S2:!s@$!s8'Q1YO2S2;!s}$ZD!s}C!w5&[[!v[1<!se$]7!tdILg00^N!sh1=O2Q1PQ2=!#7s,:O1S2>O2S2?O2S2@!t3$_k!trFZQ2<Q!sz$24O2f?Q1IfGfCfDO3!tS$CQ1=g01O=S2AfHg01P?S2BQ15!tF$8O1S2Cg01PbS2DO3S2EO2g01Q>S2F!{/+O1S2G!sv-Q2AfHQ!sl&FQ!s_%HO2Q2Fg00nES2I!#6Y%!#8647O1S2J!#7h,2KO2S2LO1S2M!t2;EQ11Q!s\%S2N!t?&O!t?$fDO1!s]=2JO1S2P!sX&Q!sX%E!sX?!tx&4O1S2R!t?%S!se&T!se$!#<k&!#;k$2!{=$V!u/A!sn&W!sn&X!sn%2>O1S2Y!tYA1!tY&Z!si%[!si&\!tY&FO1S2]!tLAZO1S2^O1S2_!sd&`!u?0!t4%!z@$a!t4%bO1S2cO1S2d!vGD!sR$eO1S2fO1S2g!t1&h!t1&Z!{%,g01RCS2i!t@&!t;%O1S2jO2O1S2kO3!u:<eO1O1!t%&l!u4,!wJ&mO3O2!s$1g01RaS2nQ1>!s%$Jg01S;S2oQ1ag01T?S2pp,2fxfJ!t8$<!zj1!#A_11Q2b!t9%qO!#@/22r!tf&sfIg01UAS2tO5Q!t,'0!t,72!t941!tB1[!t''u!t>3!tF,v!tF&wfIQ2tO5!wq&If0fFf!}e30!vn-3!vi+x!vi,!ta7!ud7yO1S2zO3S2{!t/;2RO1S2|!t2&}O2S2~!t5$MQ1NfH!sr&!tn<!zo$30!se%31O2S3!}m$F!s[@eO1S33!s[&4O2S35Q2FfG!s[%6Q15O1S36Q1Cg01VMS37g01XSS38f0g01Y[S39Q36Q2xQ!s/&}!s/&31!s/'4g01Z;S3:Q36O1S3;O3!s$%S3<!z1$Z[S3=O3S3>!ts,2f!u9$?Q2AfLf1O2O3!#N1$i201rpB1120!zx/i211RpB0121O2f0!so,JQ2EO2Q!#703KQ!#6z$M!s>5!#5y%G!vX4KQ!#5c&H!sB7TO2Q!#5'3KQ!#4h$Y!s>5\O2Q!#453KQ!#3o$d!s>5!~|$!~N0KQ!~6%!~%6!sc0L!uc:L!uc+!uG5L!uc+I!sB7!uc8L!uc:L!uc:L!uc:L!uc7L!uc;Q!#4_,Q2oQ1a!#3N'NQ2sfMQ!#3b2w!s:&!tE&If0fJfK!s4%!}X0!}8-L!}85!|p%J!s;2!|P$K!s;$36Q!{;+!{2%P!{2/!{,5!{$7N!x':O!x'+K!wg4O!x'+L!sB7!x'8O!x':O!x':O!x':O!x'7O!x'<!sa/P!uI+!u,5P!uI+M!sB7!uI8P!uI:P!uI:P!uI:P!uI7P!uI9!zL>RQ2sfQ!zL6Q!zL3NfO!s4%!zL;P!zL;N!zL7O!zL:T!zLUR!wi+N!wM4S!wi+P!sB7!wi8S!wi:S!wi:S!wi:S!wi7S!wi:!s_/T!u'+Q!u'4T!u':T!u':T!u':T!u':T!u'7T!u'7!yl>VQ2sfU!yl6U!yl3RfSO!yl@T!yl;R!yl7S!yl:X!ylUV!wK+S!wK4W!wK:W!wK:W!wK:W!wK:W!wK7W!wK8!s]/X!te:X!te:X!te:X!te:X!te7X!te5!y0>ZQ2sfY!y06Y!y03VfW!y0AX!y0;V!y07W!y0:\!y0UZ!w,:[!w,:[!w,:[!w,:[!w,7[!w,6!s[/\!tK:\!tK:\!tK:\!tK7\!tK3!xP>^Q2sf]!xP6]!xP3Zf[!xPA\!xP;Z!xP7[!xP:`!xPU^!vk:_!vk:_!vk:_!vk7_!vk4!sY/`!t1:`!t1:`!t17`!t11!wt>bQ2sfa!wt6a!wt3^f_!wtA`!wt;^!wt7_!wt:d!wtUb!vQ:c!vQ:c!vQ7c!vQ2!sW/d!so:d!so7d!so/!w@>fQ2sfe!w@6e!w@3bfc!w@Ad!w@;b!w@7c!w@:h!w@Uf!v7:g!v77g!v70!sU/h!sU7h!sU,!vd>jQ2sfi!vd6i!vd3ffg!vdAh!vd;f!vd7g!vd:l!vdUj!uu7k!uu,feQ!#|?&j!vX,BQ!#m0&dMS3@fkO1O2Q1s!ty,!sH,j7S3A!sH'!#k~'!sO511PS3B!sO'y!sO2g042HS3CQ22Q1N!sL$1Q23!sn/1DfkO1Q!$#J'!sB0r!sB%!tN/!s?%y!s?%!t>,!vN,!xi>oQ2sfn!xi6n!xi3kfl!xiAm!xi;k!xi7l!xi:q!xiP!w;&Q3@!tM$!x%8Q3Afn!w|BQ3B!sJ'!ww3Q!wr+n!wr9n!wr>n!wr;n!wr<!u35o!u3Fo!u3Co!u39o!u3>o!u3;o!u39!y}>sQ2sfr!y}6r!y}3ofp!y}Aq!y};o!y}7p!y}:u!y}YA!tM$!wSCr!wSCr!wS9r!wS>r!wS;r!wS:!te5s!teCs!te9s!te>s!te;s!te7!y8>wQ2sfv!y86v!y83sft!y8Au!y8;s!y87t!y8:y!y8YB!tM$!w,@v!w,9v!w,>v!w,;v!w,8!t?2w!t?9w!t?>w!t?;w!t?5!xD>{Q2sfz!xD6z!xD3wfx!xDAy!xD;w!xD7x!xD:}!xDO!v_+y!v_9z!v_>z!v_;z!v_6!s{/{!s{>{!s{;{!s{3!wZ=p+01@Q2sf~!w]6~!w]3{f|!w]A}!w];{!w]7|!w]9p+01B!|~R1Df}!vI>~!vI;~!vI4!s]-!v;$!s`:!sB+!~8-!w+@DQ2sp+01C!w/5!s=,!w2,!t-$p+01A!w8@!vJ$!w;:!tq&!w>4!s|%!wA<F!wASr!tS&!vF<C!vF1g043Wg0444Q!s]%!#6,%O1!|o%!vL$O1O1S3DQ23f9O6!su&!#6T%DO2Q24O3g02>n!$6%$!$5|'3HUBO4!sV%g02>NS3Ep,1SQ2CO2Q1L!s\$@<!s\:P!$?O'g02AJ!sL>!$1w+2g02B[!tU>Q3E!sT+!tU0Cl!s\C!$<c'F!s\,E;!s\Cu!s\6F!uC:2!z$$HQ!$J|Tp+01!s'$LO;!$+s$[;S3F!$:n-p+01N!tF1+01MO9!sV%\AS3G!t;&!t,/+01NO4!sJ%]MS3H!s8$Q!$5P'jO2S3IQ1j!{A%!sF&!xT$1n!s:0!$C<'!#J%'!s?+u!s?;!w:+z!s?2!x1'1}!s?$g01^RS3Jg01_Z!vU3dsO4S3K!vr&!uG$!}=%=g01`eS3L!wv$A!sG%f0O1g01a>S3MQ1@O1S3NO3O1S3OQ!sP++01Pf1O1Q!sB%!$%_&21x!}[$2!w\,NO1!}h/!s$%!#4L@Q!#4L%P!#4L8P!#4L5M!uM-!#4L=O!#4L=M!#4L9N!#4L<S!#4LK!zI5P!zI4O!zI$Q!zD;Q!$?T$!xp%QQ!z24Q!z26Q!z2;Q!z2;Q!z2;Q!z24Q3JQ!yl/Q!yl'Q!y@2S!y@4!y;3Q!y;7g045D!vU3R!vU++01Qg01biS3Pg01cDS3Q!sTAO8!|8%dPS3RQ1a!sH'p!v},g01e\S3S!sD<ffS3T!sD<h0S3U!sD'!vO+!#4h%1S!zD&QO1O6g01i<S3V!sr,2zp!sG-4!u}'f1O3O9g01jFS3W!t',!~E$!$7y%2fO1S3XO1S3YO2S3Zg01kIS3[Q!s%'g01khS3!$Ve$3]O1S3^O1S3_Q1D!tA'5g046M!t0&S!u5<RO1Q3PQ!u_+!sP@O6S3`Q!u]+S!u]/RO1O4S3ag01nQS3bQ!vx+!wz+RO4S3c!z'$`Q3aO2S3dQ3bQ!wh+!sP1e!sP$cQ3dO2S3f!sP$R!sP8g!sP$eQ3fO2S3h!sP$!yU4S!yU/R!yU$Q3gQ3hO2!ux$F!sW=!~3'R!~3AS!~3/S!~35S!~36S!~3;S!~3;S!~3;S!~3DS!~3;U!~3DS!~37p!#7N$!s$-7Q!{<+S!$S\-Q1EQ2uO1S3iO2S3jQ!{4-Q3_O1S3kO1S3lO1S3mO1S3np,1S!{+$7!sx'T!zZ<S!{+2!sP@O6S3o!{+,T!{+/S!{+%pQ!{#/T!yL'SO4S3q!vw$oQ3pO2S3r!{#0!sP1s!sP$qQ3rO2S3t!{#0!sP1u!sP$sQ3tO2S3v!{#9T!{#/S!{#&uQ3v!{#;T!{#4S!{#AT!{#/T!{#5T!{#6T!{#;T!{#;T!{#;T!{#DT!{#;V!{#DT!{#;O!{#;T!{#312Q3X!#6r$wO2S3xQ3n!#?u+SO1!#6u$1lGS3y!#PJ$!tH&Q1B!s~,VQ3ZQ3_f0O5i231zpB0123f2!#Pr+fEO6!sV,U!sV%!#Q9,5Q!t-+!s8%!t-0W!t-,!t%&0Q1Fp+01R!s}/!tU&Q1FO5g02H^S3zg02I?S3{g02JHS3|!sx'g02KOS3}p+01Xg02LTS3~!tC$9Q1B!y+$!s0$!#Gp'!v?$40!s<&!y8+!s5&u!s51w!s51{!s51!$^`&!s6'!#Oq&!s6'y!s62L!tc&!vX%!s1'T!sE'!wu'V!x7$41Q3:Q1BO1!xt0!s$0g02M1S42!s0$N9S43Q3@!si&Q3B!s0+A!s0'!#Pz'!t2$O4g02O?S44O4S45O3S46g02PDS47g02QMS48!#5e0!s%nnO1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VQ3iQ3nQ48Q!sP%WO4S4XQ39Q!z:$RVS4YQ3=g02S_S4ZQ4Wg02TQS4[Q1LO1O4S4\!sT%Q!sO'UZg02VLQ2UQ4WO2S4]Q!sT-^!sT'7Q4WQ3YQ3_!sE$!uP$_O4S4`!sv+g02<JS4aQ4ZQ4_Q!sE%b!sg-VQ3w!u5&!w<8!u[%cO1S4dO1S4e!z%%fO1S4gO1S4hO1S4iO4S4jQ3:Q3{O1O3S4kO3S4lO3S4mO3S4nO3S4og02[\S4p!~;,jQ3!#WB&Sf3g02X^S4q!}>'1B!#T^$!sD$0O3!~a%Q2Dg020@S4r!}m$:g020\S4sO1g021HS4tQ!s3'hS4uQ!#^f$S4vg022FS4w!|3$g0266S4xg023HS4y!s;'43S4zg024RS4{Q4{g0252S4|g026ZS4}!#Y%$8OS4~!to$3O2S50g02^GS51Q50!|3$92S52O7g02:\Q!t'&Q4|O2S53g02;>f0f2g02<0S54Q37Q4aO2S55Q1CQ37g02<jf0f2O2Q4aO3dg02=V!~q%f1O3O4S56i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!vc$7S57!v}+f0!v{%1!s>$8f0p,1SO1i287__arith!sh$8i29;liafast_de!t4%9Q!#\$%!$gq%qQ2Cg02^nS59!}i$O2O2S5:O2g02_NS5;!sT$5:Q2DQ!x/'!wu$Q!w}&Q4vQ!wi,2dS5<!v_,zQ!wZ$Q!wU$5RS5=!sB7Q4x!s=9!x'&7ES5>!vl%O2S5?g027hS5@!x'$Q52O7S5A!skC`1S5BQ1BQ50Q!st&!$yK:2Q2^!#U7%!s$-S5CO2O3Q5@g02:9S5D!st$!sq%FO2S5EQ10Q1]!|`$5F!ti+GO7Q3MQ4{O1Q!uw:!u5BQ!zo$9RS5HQ!tE&EQ1<O3S5I!t5+JO7S5KO8Q53Q56!y|%!yp%!yg%!y_%!t|$!%$O&0O2S5L!$m,$f0Q5CO!$x7%5MO!%$v,1O2S5NQ1Pf1Q!%%:$S5O!#@y,7!zA%p+01MO2!z;%!z+%O3O6O8Q2nQ4t!#[J$5PQ5PQ!#Xl%?Q5PO1S5Qg02Y<S5!#Ex&XQ2FQ1Zg02`TS5SQ!#><$YQ!#>78!#>&~!#>&GVQ!#>52!#>&+W!yQ%T!#>&DQ42O3Q!#=x'W!#=x'W!#=x'W!#=x-!t$$O4Q44O4S5UQ4VO2S5VQ3iO2O1Q3nO4g02Z=Q5P!xW%WO!#i8%g02Z_S5Xf0O1Q5SQ5!#:V%5YO3O2i2:2bs!yD$:O2eQ!#Bi+Q45Q4XO4eQ3zQ3{Q46Q4\Q4n!~zGQ!~u9!{]B?Q5H!~D/Z!|W'g02b!#3RT!~Z$1Q5?!sw&!z[$!|=EP!|:+[!#7$%1!#hP&ba!{n+!{t2fA!{q1!#JR&BQ5S!vg$WO2!s1'!#>k%2S5\O3O1!w:4\!w:1^Q4mf@!st1]O2Q5\O3!sb4^!sb1`Q4lQ!#=i-!#HW%Q1Ff0Q4q!ug$FQ!#9b&!s=$!#=`,Q4r!xS3g02]ES5]!w:&!x]&!wMAE!wM$E!wM&!wI;!tQ+Q1FO3f0!#:u&;7!#:u%!s7$;Q3E!sJ$!#:p+Q59Q3!%4V&5^O2Q5;Q1FQ5^!u99Q!u43!#:FU!zk$@!uK-!uxD!#7r-0Q1:!~{$!zW&!v2>!#7<%!#oo%PQ1FQ2?O2O2!v?'!v4%!#6y+!#6q-5QQ!#6d2Q5YQ3Y!#3:$_O4Q!#3-+Q!#3%0_O2O3!#h\%!~x7`!z$1bQ4kQ54!x0%O2!zm1_O2S5_Q5_!zp6b!sn1!#E~'!zu0xQ3nQ41Q41f2!zu&41!zu,5T!zu457Q58f0!#7A+!#SV$5`O1!}^1EQ41Q5:!yL%!s1$!#57^5K!#>;+!#=4J5LQ1Pf0Q1RO2S5aO2Q!#<^2Q5`p+01Q!#<]:!xbDVQ3w!#8v'!xb=i!xbBjO4eg02g2!wt%O2O6!s$,g02gSS5b!sX/!#L9%XQ4o!#G>$ceQ5cg02h[Q3{!t,,XQ5UO3!sU'j!s/'!#Lz'!#MJ'!#Mu'!#NT'X!#LG+!s$,S5df0O4Q!t\+XQ5UQ5dO4S5eeQ5eg02ijS5f!u}$=!#qO%ZQ2EO2S5g!$vD3!sD&HO2S5h!vs&40Q2iQ3XO1S5iO2S5jO1S5kO3S5l!sb6OO2S5m!#r|%V!#Dd$n!sN6QO2S5o!sN&W!sN%p!sN6TO2S5qQ2VO3S5r!sG6XO2S5sQ2YO3S5t!sG6\O2S5uQ2]O3S5v!sG6`O2S5wQ2dO3S5x!sG6hO2S5yQ2!uk$zQ4rO2S5{O2S5|O2S5}O2S5~O2S60O2S61O2S62O2f~Q5fQ5lQ6!~&%=Q2MQ1=!t'%f0Q5kO3i2<1b!zF$<g03dT!|9$=Q2F!s%$LQ5j!#3s&=!|9%Q2FO2!}pH!#JXAn`S63Q!#JX-2K!#J$$1Q!#Jq$!sE2!|h$3S64!s6&5!|T%!#;3@!~_-!}>$2If0!t7$Q1Z!s3%3wO2!sr&!#?O+2sp!#4n0O8Q5hfzO6!vq$nQ61fv!s1$pQ60fr!s1$rQ5~fn!s1$tQ5}fj!s1$vQ5|ff!s1$xQ5{fb!s1$zQ4rf^Q2DO4!s$3!xn,5gQ2FQ!#Hx'Z!#Hx~!#Hx^WQ!#I'2Q5`!#HiSX!#Hi'X!#Hi'X!#Hi-X!#Hi-65Q4VO2!#~T0!#3:$5SQ65g02jES66Q48Q4QO1Q4[Q5iO!|&$7!s^4m!s^+!sV$gO1S68!sL4o!sL1fO1S69!sL4q!sL-[Q2UO1S6:!sL4s!sL1>O1S6;!sL4u!sL-_!sD4w!sj1cO1S6<!sL4y!sL,!v,&d!v,%2j!v,%=!sY&4r!#jn4S6>eQ6>eg02kNQ65!zF&9g02lWS6?!~&%m7S6@O2S6Ag02n@S6!}v%@Q2CQ4VO4Q39Q6AQ!s=+1FQ67!s=52NQ68!s=6PQ69!s=6SQ6:!s=6WQ6;!s=6[Q4_!s=6_Q6<!s=6gQ6=O4Q3:Q6A!{&7S6CO3S6DeQ6DQ5f!w5$mQ!$+e$!%8s<!s%~!s%@X!#Yn4!s$KS6EO!sMHFO1S6GO2S6H!#X4%!#Gy&40O2S6IQ1PQ40Q!sJ%JO2S6K!sM0!%Rh,6LQ1P!#4}+!sY%MO2S6N!sY'v!sH$u!sH0OO2S6P!sH'x!sH$w!sH0QO2S6R!sH'|!sH${!sH0SO2S6T!sH&!%NT%!#5q'!sI%UO2S6V!u21!$?u'2S6W!s[$!#6>'!%B~%!#n]$6XO2S6YO2S6Z!sh1y!sh-[!sh$y!sh2!#XC$6\O2S6]O2S6^!sh/!#5x$2S6_Q1P!s3$Q!sQ%`O2S6a!sQ3WO2S6b!sQ&W!zq[1Q!y5IO1S6cO2S6dO2S6e!up1!#JX&Y!sN%fO2S6gQ1PQ6f!tf&6F!sA%hO2S6iO2S6j!#A;$6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6!sN$sO2S6tO2!}b$mQ6H!#@Q$p-0Q!#KFX!#bP:g02aYS6u!sE7f3O6S6vO7S6w!#L,+A!#L,Bi2=4__p!#i&$=S6x!u+&1JQ5!#a}$6yQ5N!#L9-!s+$=S6zf0!#bf$!#h>$!#bh'6{!#b9&PO3!#Nf/!v5x6vQ5GO7S6|!um+!#\?CH!#Cm%!}&%}!#]C&6~!vMC!vE%!vB+f1Q5MO2S70!#eA$!sv$71!vL5f0Q1m!v5:O4Q5fQ6KQ6t!s/$IQ6J!vIy!v6A!#j5$jO2Q!#kn-Q6v!#j',!#YEE64!#X`&!vjQ!yb$jf0O2f1O2!}v&2If1!#~]$72O2!vv9l!$,u$!$?,$!z-~!z-,!yvD@Q!#mc'!v[K64Q5HQ!zJ+!zGU1Kf0!%`=%Q1PQ72!zL$!vQ9k!vQ;!zJ&NQ6s!s/$LQ6M!#4|yZ!yp1!#4YD!yF35[!y?$!#4K6f0Q1t!#=z'p!$1-$!y18!su'BQ39Q4sg02c>S73g02cjS74!#EY$o!#kI%ol!sR$FO2g02e]S75!s_$]O2S76O3Q!sV$Q!s<&[Q3\O1O2!s6'\O2O3S77O3g02fFS78O2!vm'O3S79!#et,\gS7:!sr$!s+-!#cx%f2Q!#|`$2O2O4f2!s>'O4S7;f!#dG'O4!#3'|26O2S7<Q5@Q!#}9$2eO2S7=!#39'!#:@84O6S7>!xb/!}/Q!s|95O6S7?!u,B!#y=%g030US7@!s4$EQ7=O3O3!}e;6~O8!#<,D>4__x!#_T$>!z`%i2?4__p!s:%?S7A!y}0!#5?$26f1O2f!$dU$f!%e}%f!%nT%!xH$2!~&,f!~%/S7B!{V4>!{\%!s+$?S7Cf0Q1pQ29!#DW-!{r-J!{w%6!~W6PQ6rQ5fQ1vQ6O!#s'|E!#9Y0!~bMS7D!vc$K!#oL$!~\3S7Ef0!#I0'p,3PV2!#r21!uJ%7AQ!vE%v!vE2u!vE2N!vE8RQ6q!vE$xQ6Q!sy'DQ!tL%w!tL+HD!tL8!x~0!~V,!~E21Q7;!}{~!%`u&O2S7F!~$,1cO2S7G!w`'!}e^!}JKQ!}E,G!}Ec!}=/!}5%!}26!uo&!}7+!|_Cf0Q1xQ2;!#MK-w!y=,Ip+01M!y=8TQ6p!y=$|Q6S!y=&6xQ!#G`+!$Cw2!%fJ$S7H!#Gr&7I!$Jz++01L!#@o~!#@oK!x#'!y^%7H!$02%!w|/S7J!x#0!#@[T!$-^$!v$+O2S7KQ!#H%:|!vD?!wS&VQ6oQ5fQ20Q6Uf=!}A6!#>F,Q7!#=d1_O2!s71^!s7,6Q77!#bT%!#=k0!~82!s+5!#=_$4O2f4!#=N+!#=i-!s>0!#3$24!s64!sv%3O2!#fl%!#7K_!v+$!~t&\O2S7L!s4'9O2S7M!xc%!s9&7O2S7N!#7w3!#4cm?Q5@Q7M!#?JA6O6!tNE!t7GL!uBa!tm:7O6!#5lJNO3Q5H!#5a=!#5eJi2@4__x!#|I$@i2A4__x4!s4$A!#6%<!s%%!}=$2f3!#NS&!$8n&4O2S7Of5O2Q7OQ1Jf8!&,9$f3f4!#@I/4!#KL0!s+5!#6q0@!s+$A!#6}120Q2@Q2=Q2<Q24!#^r+p+0!$Py$Gp+01Hp+01KO:!~Z6ZQ6n!s/$WQ6Y!#Sb~!#Sb9!#GR$!#SZ9!#LhT!#Do$!#S0&!#Lo9!#@f-p+01J!#R{~!#R{Q!#Jd$8O2O!#S'P!#ZZ/X!se,!#S3X!tO$2!#ZX%X!#S2927!ve@!yw&^Q6m!s/$[Q6]!yw~!yw<F!yws!#A\&!y|C!#AM,p+01I!y|~!y|X1Y!y|a\!y|RS7P!z#4!&Ho&!z#$\!z#7S7Qf0Q2:!vk@!z&&aQ6l!s/$_Q6`!#E+3p+01Z!t@$!s0$p!$kO$!wZ5Q7PQ!tC$!#k|'Z!sY=!tH&eQ6k!s/$bQ6d!tH3Pp+01YQ1`!sm%Yp+01R!x|~!x|PH!#<G&F!$<p0_!#v~%!y7^c!#45^Pf0!vP$!y4+c!#`A:!wl'Y!v}=!wl&jQ4r!s/$gQ6i!wl4!#oy+[!#K2$RQ1RO2Q7Rp!$ii$!ww~!ww,5J!w2Xh!w2^5a!w'+h!w'?Q7!v,<O4!$/{7!$0%,!#AV%g0318S7!$0'&[!$0'~!$0'^XQ!$062Q6fQ!$0'RY!$0''Y!$0''Y!$0'-YO1!$0'+7TQ4PO2S7U!#hw%UQ6GO!%Cw&!#w_&7SQ7TQ4QO2S7V!sO&V!sO>RO2S7W!sO&W!sO>SO2S7X!sO&X!sO>TO2S7Y!sO&Y!sO>UO2S7Z!sO&Z!sO>cO2S7[!sO&[!sO>dO2S7\!sO&\!#@x$!sO8eO2S7]!sO&]!#:K$!sO8fO2S7^!sO&^!sO>gO2S7_!sO&_!#54$!sO8hO2S7`!sO&`!}Q%2!$1]7!s$%S7aeQ7aeg032=Q7TQ39Q6?g033GS7bQ1BO2S7cQ6BQ!s4$Q4PQ6GO4S7dQ39Q!s@0Q!s@&e!s@4R!s@&f!s@4S!s@&g!s@4T!s@&h!s@4U!s@&i!s@4c!s@&j!s@4dQ6XO4S7k!s@4eQ6\O4S7l!s@4f!s@&m!s@4gQ6cO4S7n!s@4hQ6hO4S7oQ3:Q7cO1S7p!}e;S7qO2S7reQ7!#f[$!$aF+!}{,[!}{+[!}{+[!}{/!#8}%sQ3\f0O6S7t!xk&tQ1EQ1TO1S7uO!#wL$122S7!$D|$!t:O7s!#pE&!t0%w!t0&w!#Ax%!t$'x!t$X]!s{%y!s{&y!s{2z!s{X^!s{%{!s{&{Q!uz1|!$+y$7}O2S7~O2Q1Bg033fS80!t',f0!$N,%2!tN/g035?S81!sN1S8!#>j$Q82!t90eQ7veQ5fQ7xQ7~!t5%6RS83!u0,!t5<7kS84!sN1S85!t5&5!vE0eQ7x!t5%zQ7}Q1BQ83!v0,!t09Q84!sI1S86!t'&6!t'3z!t'%|!#n6%80Q7s!s|;1!sB&S87!su&7!v13|e!#=G,!xN2g039>S88!#=:%]!#=:~!#=:^Z!s1,Y!sE&7R!#=:S!{&=!#=-&89!~8%3S8:!vn&:!vn0!|-388Q89!}g-3S8;!s_&;!xF0!s_:]!sZ%<!sZ&<!sZG^!sZ%!&]v%8=!to1!#9t+S8>eQ8>eg03:D!xP&\!xP~!xP`Y!s1,!#Bo%!#Hs+ZO1O1!x\TZ!x\+Z!x\+Z!#7s-Z!#Bp,Q!#9R13\Q7u!s=6!xW%Q1Y!sB6]!s=9^!sp%!#:9,2S8?eQ8?Q5fg03;NS8@!$Z<%\Q89Q6Bg03<WS8AQ37g03=^S8BQ!%'I$!$>E%dO1O1S8CO3S8DQ3=O4S8EO4S8FQ1JQ!su3Q!sp$Q8B!%&h%1E!sh$S8GO3S8H!sf&IO4S8J!yV$Q5f!z1&3jO!$3M$!#q],8CO2!#MF$!#M0`!$<R,!#h[E!#q$13!$V[-!#LwO6y!uR&1Zf1!sn%!#Lx8!#s~1N!#O}o!#rz,!#soN8!$|{&Q!${I'!usP7K!x<%f!x5-!#sUFN!#Ok3!#4D'1ZQ5SQ89!$w0$8K!vq&!yL&8K!t7,O2eg03>eS8LQ89Q8DO2eQ37p-0g03?kS8M!zh'EO3g03@HS8N!{1-g03AMS8O!sL-S8PO4Q!sv&PO2n010!s#$20101eQ8FeQ5fQ!{>$!{<-Z!tn'p,1SQ8G!{7~!{7LY!{7jY!{7<!$E'+!#]&p!$DdK!{22G!{2b0!{2,G!{2@m!un:!{,9WO2S8Q!vg&!{,'Q!t2,O2e!z0'H!{$+Q!z{,IO3Q!zv0Q!zq,IO3S8R!zq,R!zq6J!#C7&g03Aj!sn/39Q6?!sq%O2S8SQ8EQ39Q8SQ8IQ3:Q8S!#;f$S8TO4S8UeQ8Ug03C4p,2fxQ1ag03DAS8VQ4DQ39Q37Q3=!s/34aQ3:Q37!#<Y&S8!#Xe$?Q6@O1g03EMS8XQ4W!#=^%!s>%Q8XQ4_!s95i!#=P%!s9%!sz,YQ6CQ7qQ8Tp+01^Q!#?w~!#?wW[!s1,!#ET%!#?w+\!#?wHS8ZQ42!#?x+\!#?x'\!#?x'\!#?x-\!#?x'Q2r!%e\%]Q2tg03FSQ4[Q2vO1S8!ti$6@Q48!#?t$!s4&[Q2y!s4+67!sK-^!sK,8Q3_!s40k!s40l!s40m!s4,V!s~'9!s8'i!s8'8!sA48Q4=!so/4>!s40?!s40@!s40A!s40B!uF,!t4+:!s/';!sO'_!s8'<!s/'=!sj-I!sx0J!s40K!s40L!s40M!s40N!s40OO!xm$!{9$3!s$aS8\Q3:g03G]S8]O1Q3[Q4h!t<%7cQ!#[A'!#[0'!#Zw'!#Zf'!#ZU'!#ZD'!#Z3'!#Yz'!#Yi'!#YX'!#YG'7oQ!#F|46h!#F|<!sB8]!s=9^!s=9_!s=9k!s=9l!s=9m!s=9n!s=849!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=%!#aS<!s$cQ39Q8AQ8D!s/'HQ3:Q8!$nW%Q3:!#=M%8A!%,R$!sB%Q39Q6?!s%'@!#f}$8^Q7bO2S8_Q6@O2S8`Q6BQ!s4$!s/$^Q7bQ6!$q[$!#O{$wO4!%-L$4i!ur%!sYBWQ3YO4!%4c$!$q$&!t4Ei!t4+WO4!u8$`!#5R'9S8aQ5dQ54!#iD$HdS8bQ4t!%,d$2S8!wS$!s9,Q!sU$O4S8dO2Q1CQ8cg03InQ1aQ!#@&$4aQ8WQ8Yg03K0Q2r!#>k$g03L=Q1BQ8ZO2Q8TO5Q!%-q&8Q8dO3dQ55g03L]S8eQ16f0O1Q16f1O1Q1!$vm$6f2O1f1f0!%C[+3M;S8ff3f2O2Q!s/$1O2O3S8g!#D{$!%$#%8f!'#I$!s/%0O2!sh&6f3O1!sA$!%z#%S8hQ8g!sB&4O1!t$$!sB&g03Mef2!tO%f0n20!#D'&12!s-%0i2B2b!#`z$Bi2C2b!$g}$Ci2D1n!s1$DS8iQ!uW48hpB112B!s+$C!s+$DS8jf0Q1<Q2sQ2FQ2rO1S8!%9T&2rO!%9T&8f!sK%!uT$Q1<Q8kO2O3dO4i2E1HpB212Ef4f3!u1&L!&##-g03NIS8l!#\P%_!#\P~!#\P^\Q!#Cb2!#CW+]!#\PW]O!#CV&!s0$A!s0'!#CV']!#xB-8mg03OOQ8aO1S8n!zA%JQ36Q1CQ37Q!'/H$3PTg03Q]Q6Cg03RfO2Q8nO2O2Q3=O3S8o!$~t%!&%;'a!&%;4!w[%SjS8!%>8&^Q8mQ8aO4!&'t4_!#E>%^!&'t3FQ5SQ!u+$To!u+&qO2O1g03V2S8rQ8m!s_$g03W:!sG&sO3!&+M%!#bb$!zo$1!&,H1!yB+`!yB~!yB`]!yM4!yB,^!yBX^!yB+^!yB+^!yB/^!yB0tQ!y80!xe5b!xe8Q!x`+_Q8t!x`:`!x`&_!x`:tQ!xV%Q8rQ8t!ss&!xG9!&2g@a!t7&`!&2g8`!&2g5]!v%%!s:$!&2g=!'VY&!%/m,!&2g']O!&2g8!&i^$!&2g7c!&@5L!{#1b!{#~!{#`_!s1,^!{#3`!{#X`!{#+`!{#+`!{#/`!{#0u!{#Cd!{#BaQ8u!{#:b!yn&a!{#:u!{#/u!ss&!{#3!x60c!x6~!x6``!xA4!x6,a!x6Xa!x6+a!x6+a!x6/a!x60vQ8nf1!x652A!#A_$!x<&e!x<BbQ8v!x<:c!x<&b!x<11!x<'v!x</v!ss&!x<1!#45@e!t/&d!#458d!#455!u&%!#45C!'eK$8w!#489a!#489b!#48<g!#48K!zz+e!zz~!zz`b!s1,a!sE&8w!znTc!zn+c!zn+c!zn/c!#wm-8nf3!zk86!zk-h!zkBe!vx&f!vx~!vx`c!w'4!zR,d!~tXd!w++d!w++d!w+/d!~t0x!~&:f!|y&!&|#14!~&'x!~&/!}S&!~&3!x&57!x&-i!x&Bf!x&&g!x&~!x&`d!x54!x&,e!x&Xe!x&+e!x&+e!x&/e!x&0y!x&:g!x&&f!x&15!x&'y!x&/y!sP%!x&0!#7+@i!t,&h!#7+8h!#7+5e!t3$!#7+Cg!#D;=e!#7%9f!#7%<kf1O2S8z!#7+G!zh29!#Ux$z!z_>i!z_&j!z_~!z_`g!s1,f!z_3h!z_Xh!z_+h!z_+h!z_/h!z_0{!z_:j!yX&!'+~18!z_'{!z_/{!sP%!z_1!wN/j!wN&k!wN~!wN`h!wY4!wN,i!wNXi!wN+i!wN+i!wN/i!wN0|!wN:k!wN&j!wN19!wN'|!wN/|!sP%!wN-!#3,@m!t'&l!#3,8l!#3,5i!t1$!#3,Ck!#C3$}!#309i!#309j!#30<o!#C3L!z4'!#C;&m!z4~!z4`j!s1,i!sE&8}!z$Tk!z$+k!z$+k!z$/k!#C;/!y}8n!xx&m!xx1<!y}&!vf%n!vf~!vf`k!vq4!zH,l!}tXl!vr+l!vr+l!vr/l!}t0~!}</~!vg%!}<0!w63o!w6&!'6^$S90!w9+!%mE$vO1S91!sH,O3S92f0!{L$2!su&!s[3!wn+o!wn~!wn`l!wy4!wn,m!wnXm!wn+m!wn+m!wn/m!wn/93Q8[!wn'93!v}%3:Q8!#]]$!ws:20!ws&o!|'1>Q!wh%!s=%!#4I&ef0O1Q92Q8iQ!#m$'wQ91!#lx&v!#lx2w!#lx'91!#lx%!#ls$!#6Y&B!sM$vQ2Dg03X>S94!s7%O2dO3S95Q91O3!%tC%91!sY$!u932!u9%21!z-&6!u<+@f0!s?,O!%&R$<f1Q2wf0O6!sp51!sp&0!v'1?!#9&$!s=&O3g03Xa!#9q<23!sm&2!#9q7!s=&!#9q0o!t-$!#9qB21O1O1S97O1S98!#9t7o!#9t820!#9t;25!#9tFf@Q5f!}S'!w$-!uJ&1!uJ1!z~$n!t^%3S99!uG-Af@Q!'y~$z!tw/!s>%}O2!uf00!uf%:!uK1!sR$31O!uj'n!sE74O!v11!uq/2AfB!#Oq+24!uw=S9;O2f0Q5fQ99Q9;g048a!x3$!uZ/Q3<p+01jf8Q55O8g03ZMS9<!uN,!'|y1Q94!s7-!{Q&=Q36eS9>O2S9?!#5J-22!#5J~!#5J^o!s1,n!sE&9:!#5>R20!#5>&!s0%A!s0'!#5>&!xt%!#5>%g03ZkS9@Q8\Q9>!wk$1Q2zf<Q9>O!#46$=Q2zO2!'&~%=Q9?!z%%!wV+A!wV&2|!wQ,2|!wL&A!wL%BO2S9C!wL03!wL~!wL_20!wW4Q97!wLT1!wL+1!wL+1!wL/1!#BH-!wG&B!wG&98f=Q9B!wG+98!wG/CQ98!wG/B!wG&30!wG,30!wG&D!wG%EO2S9F!wG04!wG~!wG`1!wR4!#4p+2!#>9V22!wS+2!wS+2!wS/2!wS6E!{t'!#8?&f>Q9E!{{,!#8V'!wa-F!#8m/!wh+C!wh'3!wh-3!wh&G!wh%HO2S9I!wh05!wh~!wh`2!ws4!wh,3!whX3!wh+3!wh+3!wh/3!wh6H!wh02O1f?Q9H!wh22!wh1I!s=-3Q!&:~,fD!#<69D!#<644O!#]p%S9J!sR2!#<6+!t1%S9K!sH3!#<9'!uK$3S9L!#<<2F!#<<,8!#<<4S9MO2S9NO2S9OO2f!u>$9JQ9Of2!s1$KQ9Nf1!s1$LQ9M!#^N$3>f>f1g03\0f1Q3<Q3<Q55f0O5O2i2F2HrpB012F!s+$0!$mo&i2G3A1!%ZG$Gi2H3A1!&6^$Hi2I3A1!&H3$Ii2J2A!s?%J!s_'K3Hms!s9$K!#E{$i2L4__rc!s4$L!t6$Ki2M4Hinv!s4$Mf1f0O2n211100001012!s/$0!#L=$Ei2N3Hf!tw%N!sSEO2H!+7q$O!sRC!#Bt%!sL&0!sL-122000i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc!vN%Ui2V3Hs!v$%V!#Yp@Y!#Jq%X!#Yp8X!#F}5Up+01V!#F}:5TO!#Ya8U!#Fk8!&Bk$!#Ya8[!#YaHei2W3C4!$Z=$W!s+%i2X3Z9!$[Y$Xi2Y3Z!$[f%Y!sF'Z2_H!sh$Zi2[2H!&wE$[!x9?!y|%\4UINP!s4$\i2]4UPV!{#%]i2^4UHD!s4%^i2_4UST!td%_i2`4UST!{'%`i2a3US!s3%ai2b3US!sN%bi2c3KIL!s3$ci2d3Kh!&[e$di2e3Kw!s3%e!yb+0!z\;f3Kw!{1%f!sSEg3Ki!$>e$g!sSEh3Khl!s3$h!sSEi3Kp!sS%i!sSEj3Kw!sS%j!|;7!sS'!wN%k3Q2!&{?$ki2l3Q2!%S_$l!x0+!t5<m3Q2!#Pn$m!~DEn3Q2!z$%n!tb?!sS%o3Q2!$BX$o!sSEp3Q2!s3%p!sSEq2Q9!s2$q!sREr3Q1!sS%r!sSEs2Q!uU%s!sREt2Q8!s2$t!sR=i2u3HQ'!wl$u!'Z%=H!#VM&r!#@D&<Q2rO!'s}$=efG!#4?295!s>-!#4@+fDfE!#<B10Q9=!#<Z60Q9A!#<Z,fFO!#sI3!sL%D!sL$!+V{50Q9G!sB%E!#4d&!$Be+Q!+Jg$9=!s/'A!s/'D!s/'GQ!+Ju+!$B{%!#5J-fJ!#5GKv4Lil!{r%vi2w4Lai!s4%wi2x4Ln!s4&xi2y3Lh!#8t$yi2z3Lw!s3%zi2{3LIN!s3${i2|5Lstrm!s5$|i2}3LHD!s3$}i2~3LPV!s3$~i302LWpB2130i312LS!s2$1i323Lsp!s3$2i334HdstpB0133i344Hlen!s4$4i353Had!s3$5i362HQ!s2$6i372HK!s2$7i383HRI!s3$8i396Hwra!%w~$39i3:3!t'':i3;3!t&';i3<1s!s1$<i3=1m!s1$=i3>4reg!s?%>o").
Qed.

(* E14: the crc32 call (Crc6u.crc32_run6u from rom_local6u's DU/Ck-window conjunct); frame 112 below read_buf's *)
Lemma rb_crc : forall regs m s P (d : list byte) crc len more,
  RI m s -> CSTL s -> RBREGS regs P len -> RBF more m ->
  rdn s6u_segs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) <= 65536 -> 0 <= crc < 2 ^ 64 ->
  getr regs 1 = zw (addr! (AddrU.f_read_buf + 0xa8)) -> getr regs 10 = zw crc -> getr regs 11 = zw P ->
  getr regs 12 = zw (Z.of_nat (length d)) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_crc32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m' s6u_rom)
    /\ RI m' s /\ RBREGS R P len /\ RBF more m' /\ getr R 10 = zw (crc32_upd crc (bZ d))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s P d crc len more HRI HK HQ HBF Hrd HP HPl Hdl Hc H1 H10 H11 H12. open_fw. open_rbregs HQ.
  pose proof HRI as (_ & _ & MF & _ & _ & _ & _ & _ & _ & _ & HROMm).
  apart 0%nat 2%nat.
  destruct (Crc6u.crc32_run6u_rl ROM ROM_local m regs crc P d (sp - 144) (zw (addr! (AddrU.f_read_buf + 0xa8))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; eapply mapped_sub; [exact MF | lia | lia])
              ltac:(unfold Crc6u.CRC_FR6U; lia)
              HROMm ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 Q2 H10 H11 H12)
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  unfold Crc6u.CRC_FR6U in Hag. replace (sp - 144 - 112) with (sp - 256) in Hag by lia.
  split.
  { apply (RI_below m m' s HRI HK); [|exact Hgr].
    eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx |- *. lia. }
  split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split.
  { apply (RBF_keep more m m' _ HBF Hag). apply disj_franges_cons; [lia | apply disj_franges_nil]. }
  split.
  { change (reg_get R 10 = zw (crc32_upd crc (bZ d))). rewrite A10. reflexivity. }
  exact Hfr.
Qed.

Lemma rb_st2 : forall regs m s A len more,
  RI m s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  getr regs 10 = zw A -> getr regs 18 = zw len -> 0 <= A < 2 ^ 64 -> 0 < len <= 65536 -> 0 <= more <= 65536 ->
  let st1 := cset_adler (ds_strm s) A in
  let st2 := cset_next_in st1 (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw len /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s A len more HRI HK HQ HBF Hni Hnl Hti H10 H18 HA Hlen Hmore st1 st2 st3.
  open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  assert (UINP1 : 0 < INP) by (destruct HINP as [UI|UI]; [exact UI | lia]).
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  unfold RBF, rb_layout, rb_vals in HBF.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 0 8 8%nat _ HBF eq_refl eq_refl) as F8.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 1 16 8%nat _ HBF eq_refl eq_refl) as F16.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 2 24 8%nat _ HBF eq_refl eq_refl) as F24.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 3 32 8%nat _ HBF eq_refl eq_refl) as F32.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 4 40 8%nat _ HBF eq_refl eq_refl) as F40.
  clear HBF. cbn [nth rb_vals] in F8, F16, F24, F32, F40.
  replace (sp - 144 + 8) with (sp - 96 +-40) in F8 by lia.
  replace (sp - 144 + 16) with (sp - 96 +-32) in F16 by lia.
  replace (sp - 144 + 24) with (sp - 96 +-24) in F24 by lia.
  replace (sp - 144 + 32) with (sp - 96 +-16) in F32 by lia.
  replace (sp - 144 + 40) with (sp - 96 +-8) in F40 by lia.
  assert (HRI1 : RI (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm s st1)).
  { eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_adler; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK1 : CSTL (set_strm s st1)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  assert (HRI2 : RI (wbytes (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (zw strm)
                    (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    change (set_strm s st2) with (set_strm (set_strm s st1) st2).
    eapply RI_updZ; [exact HRI1 | exact HK1 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat. apart 0%nat 5%nat.
  runx 30%nat [false; false; false]
      [RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43); RVal (ELit (addr! (AddrU.f_fill_window + 0x20c))); RVal (EVar 32); RVal (EVar 45);
       RVal (EAdd (EVar 32) (ELit 5932)); RVal (EVar 39)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (18, EVar 41); (9, EVar 41); (10, EVar 44)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); A; more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  all: try solve [rewrite Q2; f_equal; lia].
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6uA.CSTL in *; dsred; exact HK|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
    rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
    repeat split; assumption. }
  split; [exact A10|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* E16: the raw path from memcpy's return. +0x60: the state pointer and wrap = 0, so neither checksum call (`beq wrap, 2`
   at +0x78 not taken, `bne wrap, 1` at +0x80 taken) and on to +0xac: next_in += len, total_in += len (UBSan's pointer
   checks), the epilogue, back to fill_window + 0x200. strm->adler is not written. *)
Lemma rb_tail0 : forall regs m s len more,
  ds_wrap ds = 0 ->
  RI m s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  getr regs 18 = zw len -> 0 < len <= 65536 -> 0 <= more <= 65536 ->
  let st2 := cset_next_in (ds_strm s) (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw len /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s len more Hw0 HRI HK HQ HBF Hni Hnl Hti H18 Hlen Hmore st2 st3.
  open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  assert (UINP1 : 0 < INP) by (destruct HINP as [UI|UI]; [exact UI | lia]).
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellS Hz dsl_wrap C48. rewrite Kwr, Hw0 in C48. cellZ HRI zsl_state Z56.
  cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  unfold RBF, rb_layout, rb_vals in HBF.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 0 8 8%nat _ HBF eq_refl eq_refl) as F8.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 1 16 8%nat _ HBF eq_refl eq_refl) as F16.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 2 24 8%nat _ HBF eq_refl eq_refl) as F24.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 3 32 8%nat _ HBF eq_refl eq_refl) as F32.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 4 40 8%nat _ HBF eq_refl eq_refl) as F40.
  clear HBF. cbn [nth rb_vals] in F8, F16, F24, F32, F40.
  replace (sp - 144 + 8) with (sp - 96 +-40) in F8 by lia.
  replace (sp - 144 + 16) with (sp - 96 +-32) in F16 by lia.
  replace (sp - 144 + 24) with (sp - 96 +-24) in F24 by lia.
  replace (sp - 144 + 32) with (sp - 96 +-16) in F32 by lia.
  replace (sp - 144 + 40) with (sp - 96 +-8) in F40 by lia.
  assert (HRI2 : RI (wbytes m (zw strm) (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat. apart 0%nat 5%nat.
  runx 40%nat [false; false; false; true; false; false; false]
      [RVal (EVar 32); RVal (ELit 0); RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43);
       RVal (ELit (addr! (AddrU.f_fill_window + 0x20c))); RVal (EVar 32); RVal (EVar 45);
       RVal (EAdd (EVar 32) (ELit 5932)); RVal (EVar 39)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (18, EVar 41); (9, EVar 41)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); 0; more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  all: try solve [rewrite Q2; f_equal; lia].
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6uA.CSTL in *; dsred; exact HK|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
    rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
    repeat split; assumption. }
  split; [exact A10|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Definition rb_clob : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

Lemma rb_run : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (ds_strstart s) -> getr regs 9 = zw more ->
  0 <= more <= 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1c8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (fst r) /\ CSTL (fst r) /\ LREGS R
    /\ getr R 10 = zw (snd r) /\ getr R 9 = zw more
    /\ (forall x : reg, reg_in x rb_clob = false -> getr R x = getr regs x).
Proof using ADLER HD2 HFW HINP HLFimg HUB Hwrap MEMCPY PV2 ROM_local.
  intros regs m s more HRI HW HK HL H10 H11 H9 Hmore Hai r. open_fw. open_wf HW. open_cstl HK.
  destruct (rb_call regs m s more HRI HW HK HL H10 H11 H9 ltac:(lia)) as (R0 & Hms0 & HL0 & Z10 & Z11 & Z12 & Z1 & Z9 & Hfr0).
  destruct (rb1 R0 m s more HRI HW HK HL0 Z10 Z11 Z12 Z1 Z9 ltac:(lia) Hai) as (R1 & m1 & Hrb1).
  subst r. unfold read_buf. cbv beta iota zeta.
  set (ai := cs_avail_in (ds_strm s)) in *. set (len := if more <? ai then more else ai) in *.
  assert (Hlen : 0 <= len <= ai /\ len <= more) by (subst len; destruct (Z.ltb_spec more ai); lia).
  assert (Elen : len = (if more <? ai then more else ai)) by reflexivity.
  assert (Eai : ai = cs_avail_in (ds_strm s)) by reflexivity.
  clearbody len ai.
  destruct Hrb1 as [(L0 & Hms1 & HRI1 & HL1 & A10 & A9 & Hfr1)
                   | (Lp & Hms1 & HRI1 & HBF1 & HQ1 & A18 & A1 & A10 & A11 & A12 & Hfr1)].
  - (* [comment removed for export] *)
    rewrite L0. cbn [Z.eqb fst snd].
    exists R1, m1. split; [eapply msteps_trans; [exact Hms0 | exact Hms1]|]. split; [exact HRI1|]. split; [exact HK|]. split; [exact HL1|].
    split; [exact A10|]. split; [exact A9|].
    intros x Hx. rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    set (sa := set_strm s (cset_avail_in (ds_strm s) (ai - len))) in *.
    assert (HKa : CSTL sa) by (subst sa; unfold FillWin6uA.CSTL in *; dsred; exact HK).
    assert (HWa : fw_wf ws hs sa).
    { subst sa. destruct HW; constructor; dsred; try assumption; subst ai; lia. }
    (* [comment removed for export] *)
    destruct (rb_copy R1 m1 sa len more HRI1 HWa HKa ltac:(subst sa; dsred; exact HQ1) HBF1 A1
                ltac:(subst sa; dsred; exact A10) ltac:(subst sa; dsred; exact A11) A12 ltac:(lia)
                ltac:(subst sa ai; dsred; lia) ltac:(subst sa ai; dsred; lia))
      as (R2 & Hms2 & HRI2 & HK2 & HQ2 & HBF2 & Hfr2 & Hrd2 & HbZ & Hlen2).
    revert Hms2 HRI2 HK2 HQ2 HBF2 Hrd2 HbZ Hlen2. subst sa. dsred. intros Hms2 HRI2 HK2 HQ2 HBF2 Hrd2 HbZ Hlen2.
    set (bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len)) in *.
    set (bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) in *.
    set (w' := arr_upd (ds_window s) (ds_strstart s + ds_lookahead s) bytes) in *.
    set (m2 := wbytes m1 (zw (W + (ds_strstart s + ds_lookahead s))) bs) in *.
    set (s2 := set_window (set_strm s (cset_avail_in (ds_strm s) (ai - len))) w') in *.
    (* [comment removed for export] *)
    destruct (rb_wrap_cases _ Hwrap) as [W0|[W1|W2]].
    { (* E16: a raw stream, no checksum *)
      destruct (rb_tail0 R2 m2 s2 len more W0 HRI2 HK2 HQ2 HBF2
                  ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia)
                  ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) ltac:(lia) ltac:(lia))
        as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & E9 & Hfr5).
      exists R5, m5.
      split.
      { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms5]. }
      cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W0. cbn [Z.eqb Pos.eqb].
      dsred. intros HRI5 HK5.
      split; [exact HRI5|]. split; [exact HK5|].
      split; [exact HL5|].
      split; [exact E10|]. split; [exact E9|].
      intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity. }
    { pose proof (wf_ad1 _ _ _ HW ltac:(lia)) as Hcan. pose proof Hcan as ((Hc0 & Hc1) & _ & _).
    destruct (rb_ck R2 m2 s2 len (W + (ds_strstart s + ds_lookahead s)) W1 HRI2 HK2 HQ2
                ltac:(subst s2; dsred; lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HQ3 & C1 & C10 & C11 & C12 & Hfr3).
    replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
    destruct (rb_adler R3 m2 s2 (W + (ds_strstart s + ds_lookahead s)) bs (cs_adler (ds_strm s)) len more HRI2 HK2 HQ3 HBF2
                ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                Hcan C1 C10 C11 ltac:(rewrite Hlen2, Z2Nat.id by lia; exact C12))
      as (R4 & m4 & Hms4 & HRI4 & HQ4 & HBF4 & D10 & Hfr4).
    rewrite HbZ in D10.
    pose proof (adler32_model_canon (cs_adler (ds_strm s)) bytes) as ((Hn0 & Hn1) & _ & _).
    (* [comment removed for export] *)
    destruct (rb_st R4 m4 s2 (adler32_upd (cs_adler (ds_strm s)) bytes) len more HRI4 HK2
                ltac:(subst s2; dsred; exact HQ4) HBF4
                ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia)
                D10 ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
                ltac:(unfold adler32_upd; lia) ltac:(lia) ltac:(lia))
      as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & E9 & Hfr5).
    exists R5, m5.
    split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
      eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
    cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W1. cbn [Z.eqb Pos.eqb].
    dsred. intros HRI5 HK5.
    split; [exact HRI5|]. split; [exact HK5|].
    split; [exact HL5|].
    split; [exact E10|]. split; [exact E9|].
    intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr4 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity. }
    (* E14: gzip, strm->adler := crc32(adler, buf, len) *)
    pose proof (wf_ad2 _ _ _ HW ltac:(lia)) as Hc2.
    destruct (rb_ck2 R2 m2 s2 len (W + (ds_strstart s + ds_lookahead s)) W2 HRI2 HK2 HQ2
                ltac:(subst s2; dsred; lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HQ3 & C1 & C10 & C11 & C12 & Hfr3).
    replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
    destruct (rb_crc R3 m2 s2 (W + (ds_strstart s + ds_lookahead s)) bs (cs_adler (ds_strm s)) len more HRI2 HK2 HQ3 HBF2
                ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                Hc2 C1 C10 C11 ltac:(rewrite Hlen2, Z2Nat.id by lia; exact C12))
      as (R4 & m4 & Hms4 & HRI4 & HQ4 & HBF4 & D10 & Hfr4).
    rewrite HbZ in D10.
    assert (Hcr : 0 <= crc32_upd (cs_adler (ds_strm s)) bytes < 2 ^ 32).
    { apply crc32_upd_range. intros b Hb. rewrite <- HbZ in Hb. try unfold bZ in Hb.
      apply in_map_iff in Hb as (x & <- & _). pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx.
      cbn in Rx. lia. }
    destruct (rb_st2 R4 m4 s2 (crc32_upd (cs_adler (ds_strm s)) bytes) len more HRI4 HK2
                ltac:(subst s2; dsred; exact HQ4) HBF4
                ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia)
                D10 ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
                ltac:(lia) ltac:(lia) ltac:(lia))
      as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & E9 & Hfr5).
    exists R5, m5.
    split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
      eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
    cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W2. cbn [Z.eqb Pos.eqb].
    dsred. intros HRI5 HK5.
    split; [exact HRI5|]. split; [exact HK5|].
    split; [exact HL5|].
    split; [exact E10|]. split; [exact E9|].
    intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr4 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

End Walk.
End FXG.
