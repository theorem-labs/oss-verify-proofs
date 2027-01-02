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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap FillWin6Bp FillWin6Cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6Dp () := KReplay.lz_vm "#%iCI47Corelib4Init5Logic2eq00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!uHD1!t]G!sK>1Z!uH/!vp-4True01C!tP@4BvWfC9!ubZ2E1:SymEx2Expr2zw!sp`FillWinMem5fp_spC:!ssZ4D17b2DP5DPImg5psegs!z383and00C56Stdlib6ZArith6BinInt1Z2le!sB<3po!udk4fp_S!xO@1!tU=add!tU_8DSLayout8dsl_SIZE!uKnW!vx>t!u+ip_window!v?=mul!y_\8ZlibSpec6zmodel<DeflateState9ds_w_size!{\nPV!v6h6p_prev!tgnHD!tgkhead!wXy<ds_hash!w[o7fp_strm!utk!srdZ!{a'z!}gq5fp_IN!tih5zp_in!xRl6ZIface7arr_lenI!#6$>0!ypy8cs_input!t,y7ds!y/%!t+l!xF'!v^$wf_wsr!y>nwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{]o!u34a!u3z;cs_avail!u4|8wf_inlenI!v;yfw_wf!~Zo!wA3ws!t&~!#@-~!#AS$!#3]}z!u3y>!u3+!#=c$!wD|pl!#7y|prev!|_}wmask!yQ~_!t-$!#G~;sub!w\}h!|~~h!x`~!#FZp!x`3h!x`}!#Ga'!t1q!u8/9!xF$hif!#A{y=!#It'!t2q!#5J2ins!}+}inser!v?z;!#E<$star!v=z7wf_loo!zb~looka!|t}5wf_sl!t&}m!yQz>ds_match_!xL~5wf_ih!u7y8!{b%_h!#8F}w!#3~}igh_wate!#L&}t!#Iu}tota!#Iu|7wf_wrap!u6y7ds!t+%!#R>h6fp_zst!stj3!sqm6fp_m!u]a6MemRel6mappe!#g^h:dsl!#d5&!#k%65proj1!t9h;dsl_scalars!swm!#K+$A!swh9dsl_prev!sunheadA!#_}g;z!v^j!sw'9zsl!#^U%!zSe4cell!#tw19Datatypes3nat!#u>3!sE2!y|i=dsl!#?M,!}ri9apart_ge!~kk:fw_regions!v3<4prod!v4a!t@-8fp_!u<$I!#yc<0C4!#P=%9micromega;ZifyClasses;rew_iff_rev!#342Peano2lt!siB5mkrelI!xw@!#wx<6of_nat!sF34Znat5Nat2Z6inj_lt!#|@72eq!#|x-!w53list01I!u65:ZM!uA,!t?$!wM$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!xH7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!$-^-!sF81!t@A=!t@0C!y7<4findC!t9;6lengthI!#3_@0!#3_i5apart!t[,5Lists7ListDef3nth!$0Zd9u64_range!$/5@;bv_unsignedK!t`:6Forall02I!#;;^!$/]$8sidecon!vlb!st+c_deno!#9[_9!sr%Tac3mkE!y:<3app!#5aA2!tUi6NoVals!z+j3fam!v=jF0'K!xqo3!stf6!#>S$01!sr_!$7:,4expr!$;9>1Z!u-h!u|,5!#Je78eq_ind_r!$>;8or!#;sA3!sD@2!#;sE8!sJF6!#::D3!sIE4!sIE2!#;$H3!}X<6option02!#Aa;7add_0_!#~u`!$=s,!#P~`!#JC%<cell_read_at!uzI!$;B<6modulo!sF<9mod_small!xiF5!w{E7!$F79x!#D7=!wn'0!#;Jd3rdn!x~D1C4ELinuxProcessSemantics?!s<26BvBase=bytes_le_to_ZK!#@'?!#Fz/!{$E5Psatz!|b8!sO8!sxL5!sOK7!uFN!#EmE5!y]F3!#?\B1!#>fe9scs!#>gn=!tj%_of_rev!#MQ73an!#QAb!#:3,zw_u!u1i7pins_okI!#;un0!#62jvv!u\i8vb_goal!#n<l;Lmatch!#z9%b!#H&%!t+xp!t+'!vsi3vf1!vtjf!vt'!zIirg!su$I!#D4l!#P\B2!#3Se7flat_ok!#JH<snd!t6f6sok!t5@fst!#:[J>Riscv!sE+8store_o!$-l<6to_na!#6,i>symex_!tC'!#>T2!#^G%e!#]]4!#]=3e!#^kA7!#_V%!sMB9and_morph!#HJ8!#`@$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#a>Dapp!ww<>pow_pos_nonneg!sN<:pow!sJ'!~si!}|&!~sj;!yB&oun!$%%\4D17b3D6P!#Rf&6Ap3fwC!tqi6NoDir!ufj4RVal!u_e6Segs6p7s6p_rom!#QWe9sym_state!#Sbq!stq3!#94fsentry00K!srm1I!wIp!#^lf3run!}[j!uZ$!ti%!$V\=N00!#b\@5bv_eq!#:c:5Riscv7Prelude5bv!#~Kb!#=V%regs_ok!#=9g_reg!~hj6reg_i!whj7chang!#W%`!st-sr_pins!vQf5sr_i!#AUginv_okI!#U}Z6CatSim6msteps!#Vnf4mk!$-z`!uP&4s_pc!snf9mem!#RTd!w~+_log!#=$o2RI!svp4CSTL!sxp5LREGSC<!sylDp3FXG4Walk8pro_clob!z7\7CatExec6wbytes!#]_RZ_to_le_!sc$!#~=9x!#Yua!#cK$@!s7$_out_!ty&!sze>!sz,refl!vcdD!#xQ$_!v40!urgsub_franges_here!szf9!ur+!#L,73not!v-]StoreOk<!wp%_grows!t587f_equa!$Isl!$nu%4parr!s{s3!sz_!#Jm7FRM!#5dpLF!y1_!$75'A!$>3,!sE%!z0fAdisj!{,+con!|%h!s{0nil!szf5cel!#a+m!$vH-ge!|}96!#wP$!u3f?!u3$_!~<,!x~_!$?Z&Az!x~3!$4s';setoid_ring<Ring_polynom!#l-%!$4r+!sP/:!#VP$Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL4!sPL3!sPL6C!sPD>mk_monpol_list!$g&<o!#Z`=3eqb!#z;<quotrem!x&E3Mon00!sNFPol!xP:!sN2eq!sLE:norm!xK%!{ok_write_sam!#4pf@!sy-other!szf6field!$0wj7!$Qe$S!suqW!suqP!suqH!suqZ!y?g!#6}'_weaken!szf:in!#;-&!#{YE2!$%m75False!$}J]!#?['8Callee6p8IMG6P_LO!szuHI!szocrc_ro6p!$5@;tra!#WDg6sr!$Q&b!#Y++:!#Zo$_sub!{Mn!$mE|=MIN_LOOKAHEAD!#RTx7pro_run!y4n6c!#SM$!v2k9!v2&Lz;fil!$^-&!#U[yloop!v-`!u4=@!u4-_loop!u9y9body!wH%!vAyexit!vA~!vA+high!u9y6x!v>~7epi!v=$!wDyrestoredC!#e>a<!#e>$!#7P%!tzx>!#6n%true_In!#F3'!$8f$4List2In!#O&;sym!tfy@!tf&app_false!t5yC!{33_wf!#K3<ltbI!#9<xd!s3%!#tg'!t4x>set!$y;w!t3/:set!%=hr!#VP%8arr_fil!#^|s6wrap32!v/y8WIN_INIT!#aG8and_ind!uIs<!%Q>%!vN$".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
(*         (E16 raw deflate,           ): fill_window_correct at wrap 0 or 1 ([rb_wrap], FillWin6Bp.rb_run's split). *)
Import ListNotations.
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
Local Abbreviation RI_updPV := (FillWin6Ap.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (FillWin6Ap.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation CSTL_lookahead := (FillWin6Ap.CSTL_lookahead ds).
Local Abbreviation CSTL_ins_h := (FillWin6Ap.CSTL_ins_h ds).
Local Abbreviation CSTL_insert := (FillWin6Ap.CSTL_insert ds).
Local Abbreviation CSTL_set_head := (FillWin6Ap.CSTL_set_head ds).
Local Abbreviation CSTL_set_prev := (FillWin6Ap.CSTL_set_prev ds).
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

Local Abbreviation il_exit := (FillWin6Cp.il_exit mem S sp p zp ds ra regs0 ROM HFW HD2 PV2).
Local Abbreviation ILREGS := (FillWin6Cp.ILREGS p).
Local Abbreviation ILINV := (FillWin6Cp.ILINV ds).
Local Abbreviation il_step := (FillWin6Cp.il_step mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation il_loop := (FillWin6Cp.il_loop mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation lc_small := (FillWin6Cp.lc_small mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation lc_big := (FillWin6Cp.lc_big mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation cond_run := (FillWin6Cp.cond_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2).
Local Abbreviation h_noslide := (FillWin6Ap.h_noslide mem S sp p zp ds ra regs0 ROM HFW HD2 PV2).
Local Abbreviation slide_run := (FillWin6Ap.slide_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local MEMCPY HLFimg).
Local Abbreviation ns_run := (FillWin6Bp.ns_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2).
Local Abbreviation rb_run := (FillWin6Bp.rb_run mem S sp p zp ds ra regs0 ROM HFW Hwrap HD2 PV2 ROM_local MEMCPY ADLER HLFimg).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition body_clob : list reg := [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 27; 28; 29; 30; 31]%bv.

Lemma tail_run : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 12 = zw (szwrap 32 (cs_avail_in (ds_strm s))) -> getr regs 18 = zw more ->
  getr regs 27 = zw strm -> getr regs 11 = zw (ds_strstart s) ->
  0 <= more -> more = 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  let s' := fw_insert (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x17c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x2e4)) : word) m' s6p_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s')
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof using ADLER HD2 HFW HLFimg Hwrap MEMCPY PV2 ROM_local.
  intros regs m s more HRI HW HK HL H12 H18 H27 H11 Hm0 Hmore Hai r s'. open_fw. open_wf HW.
  destruct (rb_run regs m s more HRI HW HK HL H12 H18 H27 H11 ltac:(lia) Hai)
    as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A9 & A10 & A27 & Hfr1).
  destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) more HW eq_refl Hm0 ltac:(lia))
    as (HW2 & HC2 & EL2 & ES2 & EI2 & ESH2 & EHM2 & EWM2 & EIH2 & Hn & Hpos & EA2).
  subst r. set (r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) in *.
  destruct r as [s2 n]. cbn [fst snd] in *.
  subst s'. unfold fw_insert, MIN_MATCH. dsred. rewrite EL2, ES2, EI2 in *.
  destruct (Z.leb_spec 3 (ds_lookahead s + n + ds_insert s)) as [Big|Small].
  - destruct (lc_big R1 m1 s2 n HRI1 HW2 HK1 HL1 A9 ltac:(rewrite EL2; exact A10) ltac:(lia)
                ltac:(rewrite ES2, EL2; lia) ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & HIL2 & Hfr2).
    rewrite EL2, ES2, EI2 in *.
    cbv zeta.
    set (str := ds_strstart s - ds_insert s) in *.
    set (s3 := set_ins_h (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
           (update_hash (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
              (arr_get (ds_window s2) str)
              (arr_get (ds_window s2) (str + 1)))) in *.
    assert (HIV : ILINV s3 str).
    { unfold FillWin6Cp.ILINV. subst s3. dsred. rewrite ?ES2, ?EI2, ?ESH2, ?EHM2, ?EWM2.
      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                    (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh.
      revert Hh. dsred. intros Hh.
      repeat match goal with |- _ /\ _ => split end; try lia.
      - intros i Hi. apply (wf_wb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_pb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_hb _ _ _ HW2). exact Hi. }
    destruct (il_loop (Z.to_nat (ds_insert s)) R2 m2 s3 str ltac:(subst s3; dsred; lia) HRI2 HK2 HL2 HIL2 HIV
                ltac:(subst s3; dsred; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B10 & Hfr3).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in * by (subst s3; dsred; rewrite EI2; reflexivity).
    destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s3 str ltac:(subst s3; dsred; lia)
                ltac:(subst s3; destruct HW2; constructor; dsred; try assumption; try lia;
                      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                        (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh;
                      revert Hh; dsred; intros Hh; lia)
                ltac:(lia) ltac:(subst s3; dsred; lia) ltac:(subst s3; dsred; lia))
      as (_ & _ & EL3 & _ & _).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in EL3 by (subst s3; dsred; rewrite EI2; reflexivity).
    exists R3, m3.
    split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|].
    split; [rewrite B10, EL3; subst s3; dsred; reflexivity|].
    intros x Hx.
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - destruct (lc_small R1 m1 s2 n HRI1 HW2 HK1 HL1 A9 ltac:(rewrite EL2; exact A10) ltac:(lia) ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & B10 & Hfr2).
    rewrite EL2 in *.
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact HL2|].
    split; [rewrite B10; dsred; reflexivity|].
    intros x Hx.
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma body_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x64)) : word) m s6p_rom)
                 (mkst R (if brk then ((waddr! (AddrP.f_fill_window + 0x2f4)) : word) else ((waddr! (AddrP.f_fill_window + 0x2e4)) : word)) m' s6p_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ (brk = false -> getr R 10 = zw (ds_lookahead s'))
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof using ADLER HD2 HFW HLFimg Hwrap MEMCPY PV2 ROM_local.
  intros regs m s HRI HW HK HL H10 Hlook. open_fw. open_wf HW. open_cstl HK.
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWin6Ap.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - (* [comment removed for export] *)
    destruct (slide_run regs m s HRI HW HK HL H10 ltac:(lia)) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A18 & A11 & Hfr1).
    cbv zeta in HRI1, HK1, A11.
    set (s7 := slide_hash (FillWin6Ap.slide_fields ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreof s) HW ltac:(lia) ltac:(unfold FillWin6Ap.moreof; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreof s) = s7).
    { subst s7. unfold fw_slide, FillWin6Ap.slide_fields. cbv zeta.
      replace (wrap32 (ws - moreof s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWin6Ap.moreof; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreof s + ws)) with (ws + moreof s) by (unfold FillWin6Ap.moreof; rewrite wrap32_id by lia; lia).
    destruct HC7 as (KI7 & KW7 & _).
    destruct (ns_run R1 m1 s7 HRI1 HW7 HK1 HL1) as (R2 & Hms2 & HL2 & B27 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    + destruct (tail_run R2 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL2 B12
                  ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) B27 ltac:(rewrite (Hfr2 11%bv eq_refl); exact A11)
                  ltac:(unfold FillWin6Ap.moreof; lia) ltac:(rewrite HS7, HL7; unfold FillWin6Ap.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C10 & Hfr3).
      destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (ws + moreof s)) as [s2 n].
      exists R3, m3. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [intros _; exact C10|].
      intros x Hx. rewrite (Hfr3 x Hx).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - (* [comment removed for export] *)
    destruct (h_noslide regs m s HRI HW HK HL H10 ltac:(lia)) as (R1 & Hms1 & HL1 & A18 & A11 & Hfr1).
    destruct (ns_run R1 m s HRI HW HK HL1) as (R2 & Hms2 & HL2 & B27 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + exists R2, m. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI|]. split; [exact HK|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    + destruct (tail_run R2 m s (moreof s) HRI HW HK HL2 B12
                  ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) B27 ltac:(rewrite (Hfr2 11%bv eq_refl); exact A11)
                  ltac:(unfold FillWin6Ap.moreof; lia) ltac:(unfold FillWin6Ap.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C10 & Hfr3).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (moreof s)) as [s2 n].
      exists R3, m3. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [intros _; exact C10|].
      intros x Hx. rewrite (Hfr3 x Hx).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma loop_run : forall f regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x64)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x2f4)) : word) m' s6p_rom)
    /\ RI m' s' /\ CSTL s' /\ fw_wf ws hs s' /\ LREGS R
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof using ADLER HD2 HFW HLFimg Hwrap MEMCPY PV2 ROM_local.
  induction f as [|f IH]; intros regs m s HRI HW HK HL H10 Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_run regs m s HRI HW HK HL H10 Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & Hlk & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HL1 | exact Hfr1].
  - pose proof (Hlk eq_refl) as A10. specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws. pose proof (wf_look _ _ _ HW) as Vlook.
    destruct (cond_run R1 m1 s1 HRI1 HK1 HL1 Vai1 ltac:(lia) A10) as (R2 & Hms2 & HL2 & B10 & Hfr2).
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 HL2 B10 El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HL3|].
      intros x Hx. rewrite (Hfr3 x Hx). rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      exact (Hfr1 x Hx).
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HL2|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity). exact (Hfr1 x Hx).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma wfill_run : forall regs m s off n (raw : Z),
  RI m s -> CSTL s -> (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256) ->
  getr regs 1 = zw raw -> getr regs 10 = zw (W + off) -> getr regs 11 = zw 0 -> getr regs 12 = zw n ->
  0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := arr_fill (ds_window s) off n 0 in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memset) : word) m s6p_rom) (mkst R (zw raw) m' s6p_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w')
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMSET PV2 ROM_local.
  intros regs m s off n raw HRI HK Hwb H1 H10 H11 H12 Hraw Hraw2 Hoff Hn Hon w'. open_fw. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  destruct (MEMSET m regs (W + off) 0 n (zw raw) ltac:(lia) Hn ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia]) ltac:(apply ret_ok_zw; [lia | exact Hraw2])
              H1 H10 H11 H12)
    as (R & m' & Hms & A10 & Hfr & Hfill & Hsame & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_fill; exact Kwl).
  split.
  { eapply (RI_updW m m' s w' off (off + n) HRI HK).
    - apply (same_outside_agree_out m m' (W + off) (W + off + n)); [exact Hsame|]. intros x Hx. cbn. lia.
    - exact Hgr.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_filled0 DPImg.psegs m m' W (2 * ws) (arr_get (ds_window s)) off n Hwin Hfill Hsame
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_fill. unfold arr_inb. rewrite Kwl.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + n)), (Z.ltb_spec i (off + Z.max 0 n)), (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws));
        cbn [andb]; try reflexivity; lia. }
  split; [apply CSTL_set_window; [exact HK | exact Hl']|]. exact Hfr.
Qed.

Definition x_clob : list reg := [1; 5; 6; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
Lemma xfin1 : forall regs m s init curr,
  RI m s -> CSTL s -> LREGS regs -> getr regs 9 = zw init -> getr regs 18 = zw curr ->
  0 <= init <= 258 -> 0 <= curr <= 65536 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x334)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_fill_window + 0x378)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) s6p_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) (set_high_water s (curr + init))
    /\ LREGS R
    /\ (forall r : reg, reg_in r [9]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s init curr HRI HK HL H9 H18 Hinit Hcurr. open_fw. open_lregs HL.
  pose proof HRI as (Hz & _ & _ & MS & _). trim.
  run 10%nat NoDirs NoReads [(9, EVar 41); (18, EVar 42)] [(41%nat, 259); (42%nat, 65537)]
      [init; curr] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. replace (curr + init) with (init + curr) by lia.
  split; [exact Hms|]. split; [apply RI_high_water; [exact HRI | exact HK]|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma xfin2 : forall regs m s init,
  RI m s -> CSTL s -> LREGS regs -> 0 <= ds_high_water s < 2 ^ 63 ->
  getr regs 9 = zw init -> 0 <= init <= 258 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x36c)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_fill_window + 0x378)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) s6p_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) (set_high_water s (ds_high_water s + init))
    /\ LREGS R
    /\ (forall r : reg, reg_in r [9; 10]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s init HRI HK HL Hhw H9 Hinit. open_fw. open_lregs HL.
  pose proof HRI as (Hz & _ & _ & MS & _). cellS Hz dsl_high_water C5952. trim.
  run 10%nat NoDirs [RVal (EVar 42)] [(9, EVar 41)] [(41%nat, 259); (42%nat, 2 ^ 63)]
      [init; ds_high_water s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|]. split; [apply RI_high_water; [exact HRI | exact HK]|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma xmem1 : forall regs m s init,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  let curr := ds_strstart s + ds_lookahead s in
  getr regs 9 = zw init -> getr regs 18 = zw curr ->
  getr regs 1 = zw (addr! (AddrP.f_fill_window + 0x334)) -> getr regs 10 = zw (W + curr) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> curr + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) curr init 0)) (curr + init) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memset) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x378)) : word) m' s6p_rom)
    /\ RI m' s' /\ LREGS R
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMSET PV2 ROM_local.
  intros regs m s init HRI HW HK HL curr H9 H18 H1 H10 H11 H12 Hinit Hci s'. open_fw. open_wf HW.
  destruct (wfill_run regs m s curr init (addr! (AddrP.f_fill_window + 0x334)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(subst curr; lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin1 R1 m1 _ init curr HRI1 HK1 ltac:(eapply LREGS_via; [exact HL | exact Hfr1 | reflexivity])
              ltac:(rewrite (Hfr1 9%bv eq_refl); exact H9) ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18)
              Hinit ltac:(subst curr; lia))
    as (R2 & Hms2 & HRI2 & HL2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact HL2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Lemma xmem2 : forall regs m s init,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 9 = zw init ->
  getr regs 1 = zw (addr! (AddrP.f_fill_window + 0x36c)) -> getr regs 10 = zw (W + ds_high_water s) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> ds_high_water s + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) (ds_high_water s) init 0)) (ds_high_water s + init) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memset) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x378)) : word) m' s6p_rom)
    /\ RI m' s' /\ LREGS R
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMSET PV2 ROM_local.
  intros regs m s init HRI HW HK HL H9 H1 H10 H11 H12 Hinit Hhi s'. open_fw. open_wf HW.
  destruct (wfill_run regs m s (ds_high_water s) init (addr! (AddrP.f_fill_window + 0x36c)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin2 R1 m1 _ init HRI1 HK1 ltac:(eapply LREGS_via; [exact HL | exact Hfr1 | reflexivity]) ltac:(dsred; lia)
              ltac:(rewrite (Hfr1 9%bv eq_refl); exact H9) Hinit)
    as (R2 & Hms2 & HRI2 & HL2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact HL2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Local Ltac xrun dirs s :=
  run 40%nat dirs [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 42); RVal (EVar 43); RVal (EVar 34)]
      NoPins [(41%nat, 2 ^ 64); (42%nat, 65537); (43%nat, 65537)]
      [ds_high_water s; ds_strstart s; ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).

Lemma exit_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x2f4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x378)) : word) m' s6p_rom)
    /\ RI m' (fill_window_high s) /\ LREGS R
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMSET PV2 ROM_local.
  intros regs m s HRI HW HK HL. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & MS & _).
  cellS Hz dsl_high_water C5952. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_strstart C172. cellS Hz dsl_lookahead C180. cellS Hz dsl_window C96.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)) as [Hlt|Hge].
  2: { (* [comment removed for export] *)
    trim.
    run 10%nat [true] [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39))] NoPins [(41%nat, 2 ^ 64)]
        [ds_high_water s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
    exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|]. fr_weak Hfr. }
  cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C1|C1].
  - (* [comment removed for export] *)
    destruct (Z.ltb_spec (2 * ws - (ds_strstart s + ds_lookahead s)) 258) as [I1|I1].
    + replace (if 258 <? 2 * ws - (ds_strstart s + ds_lookahead s) then 258 else 2 * ws - (ds_strstart s + ds_lookahead s))
        with (2 * ws - (ds_strstart s + ds_lookahead s))
        by (destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia).
      rewrite (wrap32_id (2 * ws - (ds_strstart s + ds_lookahead s))) by lia.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; false; true] s end.
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18.
      destruct (xmem1 R m s (2 * ws - (ds_strstart s + ds_lookahead s)) HRI HW HK
                  ltac:(eapply LREGS_via; [exact HL | exact Hfr | reflexivity])
                  ltac:(rewrite A9; f_equal; lia) ltac:(rewrite A18; f_equal; lia) A1
                  ltac:(rewrite A10; f_equal; lia) A11 ltac:(rewrite A12; f_equal; lia) ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HL2 & Hfr2).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
      split; [exact HRI2|]. split; [exact HL2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + replace (if 258 <? 2 * ws - (ds_strstart s + ds_lookahead s) then 258 else 2 * ws - (ds_strstart s + ds_lookahead s))
        with 258 by (destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia).
      rewrite (wrap32_id 258) by lia.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; false; false] s end.
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18.
      destruct (xmem1 R m s 258 HRI HW HK
                  ltac:(eapply LREGS_via; [exact HL | exact Hfr | reflexivity])
                  A9 ltac:(rewrite A18; f_equal; lia) A1
                  ltac:(rewrite A10; f_equal; lia) A11 A12 ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HL2 & Hfr2).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
      split; [exact HRI2|]. split; [exact HL2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C2|C2].
    + (* [comment removed for export] *)
      destruct (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (2 * ws - ds_high_water s)) as [I1|I1].
      * replace (if 2 * ws - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                 then 2 * ws - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          with (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          by (destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
        rewrite (wrap32_id (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)) by lia.
        lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; true; false; true] s end.
        symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
        symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9.
        destruct (xmem2 R m s (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) HRI HW HK
                    ltac:(eapply LREGS_via; [exact HL | exact Hfr | reflexivity])
                    ltac:(rewrite A9; f_equal; lia) A1 ltac:(rewrite A10; f_equal; lia) A11
                    ltac:(rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia) ltac:(lia) ltac:(lia))
          as (R2 & m2 & Hms2 & HRI2 & HL2 & Hfr2).
        exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        split; [exact HRI2|]. split; [exact HL2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
      * replace (if 2 * ws - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                 then 2 * ws - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          with (2 * ws - ds_high_water s)
          by (destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
        rewrite (wrap32_id (2 * ws - ds_high_water s)) by lia.
        lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; true; false; false] s end.
        symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
        symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9.
        destruct (xmem2 R m s (2 * ws - ds_high_water s) HRI HW HK
                    ltac:(eapply LREGS_via; [exact HL | exact Hfr | reflexivity])
                    ltac:(rewrite A9; f_equal; lia) A1 ltac:(rewrite A10; f_equal; lia) A11
                    ltac:(rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia) ltac:(lia) ltac:(lia))
          as (R2 & m2 & Hms2 & HRI2 & HL2 & Hfr2).
        exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        split; [exact HRI2|]. split; [exact HL2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + (* [comment removed for export] *)
      trim.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; true; true] s end.
      exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fwCE : cfg :=
  CFG [] [] [EVar 33%nat] [(addr! (AddrP.f_fill_window + 0x64))] [].

Definition restored : list reg := [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Lemma epi_run : forall regs m s,
  RI m s -> getr regs 2 = zw (sp - 112) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x378)) : word) m s6p_rom) (mkst R ra m s6p_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ (forall r : reg, reg_in r restored = false -> getr R r = getr regs r).
Proof using HFW Hret.
  intros regs m s HRI H2. open_fw.
  pose proof HRI as (_ & HF & MF & _). unfold FillWin6Ap.FRM in HF. unfold mapped in MF. trim.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 0 8 8%nat _ HF eq_refl eq_refl) as C8.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 1 16 8%nat _ HF eq_refl eq_refl) as C16.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 2 24 8%nat _ HF eq_refl eq_refl) as C24.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 3 32 8%nat _ HF eq_refl eq_refl) as C32.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 4 40 8%nat _ HF eq_refl eq_refl) as C40.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 5 48 8%nat _ HF eq_refl eq_refl) as C48.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 6 56 8%nat _ HF eq_refl eq_refl) as C56.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 7 64 8%nat _ HF eq_refl eq_refl) as C64.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 8 72 8%nat _ HF eq_refl eq_refl) as C72.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 9 80 8%nat _ HF eq_refl eq_refl) as C80.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 10 88 8%nat _ HF eq_refl eq_refl) as C88.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 11 96 8%nat _ HF eq_refl eq_refl) as C96.
  pose proof (fields_nth DPImg.psegs m (sp - 112) _ _ 12 104 8%nat _ HF eq_refl eq_refl) as C104.
  cbn [nth FillWin6Ap.fr_vals] in C8, C16, C24, C32, C40, C48, C56, C64, C72, C80, C88, C96, C104.
  clear HF HRI.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  symex DPImg.psegs fwCE 20%nat NoDirs
    [RVal (EVar 33); RVal (EVar 34); RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38);
     RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
    [(2, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
     (44%nat, 2 ^ 64); (45%nat, 2 ^ 64)]
    NoRegions
    [sp - 112; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
     bv_unsigned (getr regs0 27)]
    NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_fill_window + 0x378)) : word) m s6p_rom) R HR Hfr Hms.
  exists R. split; [exact Hms|].
  symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
  symex_reg HR (18%bv : reg) as A18. symex_reg HR (19%bv : reg) as A19. symex_reg HR (20%bv : reg) as A20.
  symex_reg HR (21%bv : reg) as A21. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
  symex_reg HR (24%bv : reg) as A24. symex_reg HR (25%bv : reg) as A25. symex_reg HR (26%bv : reg) as A26.
  symex_reg HR (27%bv : reg) as A27.
  split; [rewrite A2; f_equal; lia|].
  symex_reg HR (1%bv : reg) as A1. split; [exact A1|].
  split; [exact A8|]. split; [exact A9|]. split; [exact A18|]. split; [exact A19|]. split; [exact A20|].
  split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A24|]. split; [exact A25|].
  split; [exact A26|]. split; [exact A27|].
  fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac cell_tower :=
  first [ apply cell_write_same; lia
        | apply cell_write_other; [cell_tower | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia] ].

(* [comment removed for export] *)
(*             speed (G01): pick the write whose address equals the cell's by `ring` first (the addresses are linear
   in sp; ring ignores the context, a failing lia paid zify over the whole walk context for every other write:
                 's ZprofFD, 494 lia); the original lia match stays as the fallback *)
Local Ltac cell_tower_at :=
  first
    [ match goal with
      | |- cell _ ?m ?a ?w ?v =>
          match m with context [wbytes _ (zw ?b) _] => replace a with b by ring end
      end; cell_tower
    | match goal with
      | |- cell _ ?m ?a ?w ?v =>
          match m with context [wbytes _ (zw ?b) _] => replace a with b by lia end
      end; cell_tower ].

Definition pro_clob : list reg := [2; 8; 10; 11; 20; 21; 22; 23; 24; 25; 26]%bv.

Lemma pro_run :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S ->
  exists R m1, msteps DPImg.psegs (mkst regs0 ((waddr! AddrP.f_fill_window) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x64)) : word) m1 s6p_rom)
    /\ RI m1 ds /\ CSTL ds /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead ds)
    /\ (forall r : reg, reg_in r pro_clob = false -> getr R r = getr regs0 r).
Proof using HD2 HFW HLFimg HROM PV2 ROM_local.
  ltac2:(KReplay.run1z (kr_t_FillWin6Dp ()) [] "#4i`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000S10g000JS11g000mS12g001KS13Q!s%1g0020S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g002US1<p,5regs0g003\S1=Q!t,$4?S1>!s|$!st&?O1S1@g004dS1A!s=$g005BS1Bg005^S1CQ1@Q!sA&O2dO3O2p,2raO3Q10Q1;Q!t:,Q1=!sS'!t0,DQ1BQ!sl&D!sg$S1EO2g006AS1Fp,2spO1!stD!tw$GO1S1H!sw-H!sw&IO2Q1Fp,1SO1O3g007Kg008XS1J!sg'!s%%>!s+1!s%2!sM/!u5&KO1S1LO1S1MO1!s$,S1N!s5/!s9%O!t:7!s/%NO1S1P!sW3Q!tk:!sO4R!sO1MO1S1SO1S1T!sF%Up,3memp,1S!vo$p,1pp,2zpp,2dsp,3HFWO<g009eS1Vg00:@S1WQ1U!wE%2S1XQ1W!s3$g00:\S1YQ1D!tC$!vA2!v5&Z!th'[O1S1\O2S1]O2S1^!xH$;9Q1JQ1OQ1QQ1RQ!tmJQ1VQ1Wg00<ES1_!x;$2S1`!s:&cS1ap,1Sg00=@S1bO2S1cQ1]O2!tA$>N!tAZg00?ZS1dQ1_g00@6S1ep,1pO1O2S1fQ1WQ1aQ!s:'g00ADS1gQ1Dg00AaS1h!sv$!sT%iO2S1j!tb$S1k!te$CA!v$]!t`%DNS1l!t`,m!t`'!s:&Q!tD%n!v$,EZ!tAcFgS1o!tA,p!tA'!s:&Q!uv'H3S1q!uv-rO2S1s!tX,IV!tXcJeS1t!tX,u!tX't!wU+L1S1vO2S1w!tF,M?!tFcNLS1x!sI$!tG%yQ1d!tG$!s;'g00OWS1zg00PoS1{g00QMg00RlS1|!v1'1S1}O2S1~O2!y'%20!tn$TJQ!yN+Q!v`+!s,$g00Ug!u4WS21O4!u9'!#32-9O1S22O1S23O1S24O1S25Q!zv/26!s[$!t`,!se/!s%'24!~P&27!s,%8O1S2!t'$:O2S2;!uP$W4!uP<Q!to24!sH/O2!s=$q!tQ1!t,%<O1S2=!xI&XQS2>!t2C!x3&YmQ!wR/2?O2S2@g00[NS2A!twI_g00\j!sn1BO2Q1dQ2BQ!#5|+!v+$CO2S2DO2O2S2Eg00^LS2F!t{FaQ2?Q!s}%~O2S2GQ21g00_k!sb<O3S2Hg00aI!sI<f0O4Q10Q1{!sI/!xe+3S2Ig00be!sg=1!sg,zQ!{I$dAS2J!sh'2S2KQ1iO3S2Lg00ea!sp=2!sp'g00g>!sK+iO3g00hc!s_=3!tQ4j?S2M!tQ-N!uJ1Og00k]!sw=4!tX-m<!sA&g00n\S2P!{j24O1O2!tq$o9!sx=5!tq,q!sI4O3S2Qg010U!sg=6!uZ3121S2R!uZ-S!sw1Tg013O!sw=7!uZ,14n!sK'2P!|n2!uU+16Q!ss=8!{r0181S2U!ti+!{m$!s5'Q2C!}[%19!ud>9!sv1;2S2V!sv-WQ!s5+g01<RS2W!sD+!t&$>!#3h<f:!~[,1?RS2X!sa+S2Yg01A5!sb=;!}B,!t@'Q!sg-Q1i!tM$B!vI><!uQ1CmS2Z!sg-dQ!s5+Q!#3+$g01ER!sv==!sv1FnS2[!sv1[!sv4HM!sv=>!sv1IiS2\!sv1!s5'!#5/,9O1S2]O2S2^O2O2Q!#6|=f?O4Q2@Q!#6Z=f@O4Q2EQ!#5m=fAO4Q2Gg01K!uB>B!uB1Li!#7I0_!uG&_Q!u,%g01NK!st=C!st1OiS2`!st'!zS%!s5'Q1!w0'QG!#==Vg01RUS2a!sb/!s_/!sZ/O9g01S`!t5ZTnS2b!sS%Q2P!sR$Q1UO2S2cQ1U!~V$V8!tU@dsg01WHS2dg01WcS2e!sUBO8S2fQ1Vg01Y4S2gQ1J!sL+!sH&4S2h!sH%ZES2i!sH9j!sH%[TS2k!sH9l!sH%\cS2m!sH+!#DE'!v-&1S!y'-6S2ng01^4S2o!sz-2zp!sK-4S2pO2S2qO2S2rO2S2sO2S2tf1O3!wT$_CS2u!t?-a!t4%!#Ag-GO1S2vO1S2wO1S2xO1S2yO2S2zg01`KS2{Q!s%'g01`jS2|!zr%}O1S2~O1S30!zh,O5g01aI!w?BQ2dQ2fQ2tf2O3O9Q!tr@!#Pt'?O1S31O1S32!#Px'33O2S34Q30!#5T,5g01b\S35g01cm!zB$!z<8O6S36Q2|!uT$|O1g01e?S37Q1{!s%$_Q1_O4S38g01e_!#FdW39Q1Bg01foS3:g01gKS3;g01h6S3<!tI-!~^%1_!#;0+S3=g01hNS3>g01i3S3?Q1{Q3<g01iRS3@Q1dg01j2S3AQ2|!~h%jTS3B!u2%O2S3C!t,'!#F@'!sD&!t3,D!}3$jnS3Eg01kNS3F!v#$l:S3GQ!s3'ZS3HQ1{!s3$m8S3I!s3+VS3Jg01n:S3K!s;'neS3Lg01oDS3MQ3Mg01odS3Ng020DS3OQ1{g020oS3P!tz,Qg021RS3RQ!s<&!tr,SO4g0229S3TO7g022YQ!t;&Q3NO2S3Ug023;f0f2Q3Bg023mS3Vg024MS3WO2S3XQ10Q!s9%mf0f2O2Q3WO3dg025Y!tR%!|B$4S3Yi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q3=f0i237__arith!s<$3O4i247liafas!sO%4Q1BQ3:Q3;Q3<!w^+!|l+30O1S3ZO1S3[O1S3\!y$&!#K@&AQ1!sC$]O2S3^Q3>Q!x~'Q!xy$Q3A!x[5DQ3\Q3]!xd&!sb%_O<Q3E!xH$Q!xP&Q!xK&Q!xF&Q3J!w#,LQ!x2$Q3NQ!x$$Q3SQ!wk+!sy%`O4Q3TO7Q3UQ3Y!vV%!vJ%!vA'^f0!v6'!v'&!uz,g0268S3ag026XS3b!}4%O2S3cQ36O2S3dO2e!xg$78S3eg028ES3fQ3cQ2|Q36Q38O4S3gQ!s:&!u|&!s?&O2Q35Q!~F&}Q38Q!}J$!wQ-|Q2}!}6,DO2S3h!w#:|Q1_Q3CQ2}Q1D!|['!sX$i!vudQ!vu,!sy%j!vuDh!vu4!uO0}Q!y]+D!wq&k!uO:!uF%i!yF'!y;ej!uD$!y0Ek!y08}Q!xc&Q3eQ!xH,}!xC8~!xC:~!#6S/!#aB'3lO2S3m!xPC~Q3l!|G'!sX$n!xPo!sy%o!v=Dm!xPA~!xP+3l!xP&p!uO:!uF%n!xPmo!xPJp!xP8~!xP9~!xP730!xP930!xP05O1S3qO2S3r!xKB30Q3q!xK'!sX$s!xKp!sy$t!v8Dr!xK@30!xK,q!xK&u!uO9!uF&s!xKmt!xKJu!xK730!xK830!xK8Z!xK:Z!xK0?O1S3vO2S3w!xKCZQ3v!xK'!sX$x!xKp!sy$y!v8Dw!xKAZ!xK,v!xK&z!xK:!uF%x!xKmy!xKJz!xK8Z!xK9Z!xK8[!xK:[!xK0KO1S3{O2S3|!xKC[Q3{!xK'!sX$}!xKp!sy$~!v8D|!xKA[!xK,!#AZ%40!xK:!uF%}!xKm~!xKI40!xK8[!xK9[!xK,g028a!#|@$1!#W',29mS41Q1:!sA%2S42O2S43Q1dQ42Q2^O2S44O2S45p,4HROMp,3!s+%memO1g02:WS46g02;8S47g02<FS48!#P#'g02=R!#~d+2>\!#Je$?9S49Q1{p,1SQ!s0$Q42!s/%!#VC$!s:%!#YB+!s6%!#P<'Q3E!vj$O3!s$'S4:g02?YS4;O3g02@fS4<Q!#go'Q!#cr'Q!#fX'Q1}O4S4=g02B1S4>O4S4?O3S4@g02C;g02DIS4Ag02EUS4B!#Im+!s%e3\O1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\Q2y!#VS0>Q31O1S4]O1S4^O1S4_O!s7$`O3S4aQ4AQ!u|+!sj%bO1S4cO1S4dg02FcS4e!sv01!u0$fO1S4g!sq%hO1S4iQ1_O3S4jO2S4kQ49Q!yQ$GAS4lQ!tg%30!t:&!t,%mO1S4nO4S4o!sU%Q!sP%33!sP-!sK$pO1S4qO4S4rQ3EQ47O1O3S4sO3S4tg02HOS4u!y}+!zK$HmS4v!#en$!zN%`O2S4w!s5$!zJ$iO2S4xO2Q1Wf0Q2zO2O2i251zpB0125!#3M%!#V~$!~f2g02IGS4y!t8%IeS4zQ1{f!|u${f!#3,'O4S4|!#32&g02JCS4}!#376g02JgS4~!#3S8!#3j=g02KKS5!#kx$2KnS51!s1%LQS52!u3$!$/u%2S53!#LA&UO2S54O3S55Q54!|g$M4S56Q!sY&4O2S57!#4e%S58!#5=@!tL$Q57!#V',3!yF1!s+$4^!yB$59O!$,u-5:O2O3S5;Q56Q55!tB&O7S5<g02M[S5=Q3MO1Q!v;V!th34`!t:%>!t:$!sB%!v2'!x|$5?O3!#7S'!t#@3!si-!t,'2y!t,%@!u;+O8!#8B:i264__x1!z%$6i274__x2!s4$!#^1&!z{'Q2Pf1!wz&A!s-&Bf0O2S5C!sH%f0Q5:O2S5DQ5AO2O2S5E!se+f1!{`%5FQ1af2!u_$!{Z%2!sD%2yO2S5GO2O2pB1000pB1126!s+$7f0!#_8&Sf9O3!#:D$i28;!#YE%_de!#Z%$8!|f+1_O2S5Hg02N=S5I!s;$O1O6!t`+g02N^S5JQ4?Q4\O2S5K!tq&LQ1aQ!s?&dO2S5M!w^&N!#ji$1aQ5M!t/&O!s4$K!u5&PO2O2eQ!#:B,!sk$kO4eQ46Q47Q4@Q4oQ4sg02OhS5Q!sO,2zQ!#de-!s0,f9Q4uQ!#:O/1{!#{^2f0O3!#372!#>t2!~|%!}:$R!#>yH57g02Q8Q!}<+!y_;!yW%S5S!ti+f0!ta%1!s>$Tf!#g8-!s[%!x5%8g02Q_S5!#vo/!#qr$g!}{$6O1S5VQ3@Q30!#vB$S5WO2g02R?S5X!s]-5W!ur=!uh-!#5R;RbS5Y!~=U!},&5O2!}D$!#4_+Z!v{CQ56!sd'!|G$[!sa+\O7Q!#3y&!tbXQ!tZ2]!tZD3Rg02SFS5^!sg$jQ12Q18O1!#4:'O7S5_!#3R<!xq%!xn$VQ1WQ25!~|%`!#:w%!uX$aO2!#DP'!zH%bQ1df!#xM&!~X/!yH/fWO2!yJ/O3O6O8g02SiS5cQ3GQ11!t~$6!#7t$dO1S5eQ5e!t;$0g02TCS5fQ5eO1S5gg02TeS5h!#my,FQ5PO1Q30O4g02UkQ5e!u5%i!$Bv%{g02VMS5jf0O1!~|'nO2O3O2i292bs!uw$9!~^7o!~^1!#>z'Q!~^/!#nq1!s0,f8!~^&!sB,!~^+!sK,!~^35SQ!}+$!#oj+!}+0Q5U!sv-5WO2Q5X!s80!sn%p-!#3n$!s%'49Q3Fg02WJS5kg02X6S5l!v<%X_S5m!yR$ZO2Q!s<$Q!s7%2~!s73}!s7'g02YH!s-%Z!uN%DO2!sL'!#oo&O3!s8'|!w7$3O3S5nO3g02ZZS5oO2!~N'O3!#5D+y!t~$!s+$!#A?%f4!s6:!#5p$4O2f4!#Ak+O4O4f!snA!s^%3O2S5p!sa1f4Q4{O4O4S5q!#4$A!#>{G2!tM$2O2S5rQ57O3Q56g02[FS5s!sA$j!#Al&ZO2S5t!}l+S5u!#3P'!tN:5]!sHD!#41\!tc%>!#yL$5vO2S5w!#@kHw!sf$r!#4+,x!tvYg02[iS5y!sB7f6O6S5z!tYBt!tY$[!tY-{!#7E+_O8!s$%!#5p@!#B4$i2:4__x!}b%:i2;4__x4!s4$;i2<4__p!#Bl$<!}03!#A}$3f0O2!$EU$!#6>$|O2S5}Q5b!#6V+4O2S5~Q1Wf4f5!#BE$Vf7!s6$Q2:!s7&Q5~Q1df4!#6x2!s+5!#Bd'!s+$:!s+$;!s+$<f0Q26!$35-V!#@L3!#4Q,FfGfHfWO9!#7q4Q5cQ!#7W,Q5gQ!#7E1!#BE$33O2!#7M%Q!#7A+Q!#7<0q!#7<$!#76<rO4eg02\M!#78$O2O6O6O6g02\nS60!sS1!#Ow$kQ4!|b$S61eQ61g02^;!#7v&!sH%r!s/'!#PS'k!#P2+O3O3S62f0O4Q!t/262O4S63eQ63g02_OS64!$U_>4O1Q1BO3O2S65Q1FQ42O1S66O3!vY&!s_8D!sZ$S67O2S68Q!$Vs,S69!s_?H!s_&:O2S6;!$V`,S6<Q3!s<$=O2Q4uQ1;p,2ra!sm$0Q1;f0Q66O3i2=1b!wQ$=!sL7!s4$!#:['=Q3B!s;'O2Q66g02_j!#\I%O6Q65faO6Q64Q69Q6=f`!s1$<Q3:f_Q1B!#7Z$!uE,!v?%!y+&BQ4bO1S6>O2!$Yc$!sL+8!sL$M!s<2;!s<$K!#9J$!|D$O2S6?eQ6?eg02a6Q4?!vL+49Q3b!#:e$bDS6@O2S6AQ!$+f$6!x#,6>O4Q49Q!sB0DQ4d!s=6HQ4\O4Q3EQ6A!yY,!wS$CeQ6CQ6!u`%`Q1d!$/F$]O2S6D!~<%45!sC$!~q&!x\%2S6E!sS$2sp!#_e$6FO2S6G!sQ/!#Hu,2S6HQ1d!#Hg-AQ1>Q28O1O1S6IO2S6JO2S6K!sh&2YQ1d!#@6-!sV%9!sV%LO2S6MO2S6N!yQ&OO2S6PO2S6QO2!uG$`Q6D!#?`/!#I?S!#:K:5]Q!#8Q93O6S6RO7S6S!#7|+]!#7vG<S6T!#7O&!#6}&0O2f!v[$UQ5b!#6D3<S6Vf0!#[W,5:O!$Rz%6Wp,1Sf`!#R?&!#C0%!v+x6R!#;9A!#XX$!#J&-[!~U%X!#;L+6Y!vN+!#J|DQ!s`,!vxH!vu+f1Q1WQ5D!$X+%S6Z!#JQ$1]!#V%5<f0Q1`!vf7O4Q64Q45Q6Q!s/$3Q4!#kj&6TQ!w[$44Q42f6!wF~!wFM!vQ$!wF,:O3S6!#P-'6!#P--6\!voVdf0!$DG%!#N>%!~m$]!vn843!v56!vm%6GQ6P!s/$EQ6F!vIy!vFA4!#RG06^Q!~%%_!~%T!}~1Uf0O2S6`!~%%a!~%8f0Q1^p,2spfa!yK~!yKO56!|v,S6bO7S6c!y@aWf0!#4M%dO2S6eQ!y<:1X!v$8!y>&KQ6O!s/$HQ6J!#8/yZ!xi$!xf^5!x\$!xY;2;!#W7,Z!x^~!x^/!#[P/!#38E!#\=$6IO2!#6k[!#ZC$df1!sm$!v%96!v%=!x_&NQ3:Q64Q2YQ6MfH!#VL=Q5k!#Us/30O2Q5nO3Q!#U09!#SXD!#RRE!#PZD{!w>VL!w>-!#OyJ!s+$:!s+$;!wT1!s%'5}!#?D+3!#jT$3f4!#O@&6!s6$!#O@'df3!tV$!#O2~1fIfKfZO8!xg2!#HQ&!#HU'!#~K+cRS6fQ4?Q4[O2S6g!$%C$6g!#=l%!#EY/!sO&bO2S6h!sO&h!#:M'!sO5cO2S6i!sO&i!sO>mO2S6j!sO&j!|5%!sO8pO2S6k!sO&k!xF%2!#I}'!#?m$leQ6leg02d\!#P7%3b!$'V$O2S6mQ37!$'d%4[Q1]!#IX%!s=/bQ2^!s=6c!s=9mQ6IO4S6n!s@4pQ6LO4S6oQ3EQ6mO1S6p!$$J,6qO2S6reQ6rQ64Q!#F%,Q!$$SEQ2|f0O6S6s!v+&sQ1AQ23O1S6tO2O2i2>1x!yY$>S6u!t&$!t0S!#`v$!t5%v!t5&vQ!$oX$!t$'w!t$X}!s{%x!s{&x!s{2y!s{X~!s{%z!s{&zQ!v#%!s{'{!#LK%|O2S6}O2!#O}$ekS6~!t',f0!#WG%>Q6ueQ64Q6wQ6}!sR%gIS70!tM,!sR/w!sR%yQ6|Q1{Q70!tj,!sM/y!sM%{!#ot%6~Q1}!sF/{e!}b-!u{2g02hgS71Q4?!xk%3S7!#3`$Q72!ub0!v\3!sZ&!x=+3S73!s_&3!w@0!s_:}!sZ%4!sZ&4!sZG~!sZ%5!sZ&5!to1!}h,S76eQ76eg02j2!}f&!|T/2|Q6t!},5!uC&Q2=!sB6}!s=9~!sp%!};-2S77eQ77Q64g02kAS7!#]$037g02lOS79Q3VQ4jg02m[S7:O4S7;O4S7<Q1VQ!s[4Q!sV&aQ!sQ%=O4S7>!sQ@AQ4dQ4e!#vU$7?!$/R$7@Q3WO4S7AO4S7B!sgI7O1S7CQ7?O3S7D!sg&EO4S7F!sgIMO1S7GQ7CO3S7H!sg&IO4S7J!sgI8O1S7KQ7GO3S7L!sg&MO4S7N!sgH2wO1S7OQ7KO3S7P!sg&QO4S7R!tPISO1S7SQ7OO3S7T!sg&UO4S7V!sgI!$,u'ZO1S7WO1O1S7XO1S7YQ7SO3S7Z!s|&[O4S7\!s|I9O1S7]Q7YO3S7^!sg&_O4S7`!teR>!$Lr$7aO1S7b!tm%cO1S7dQ7]O3S7e!t+&fO4S7g!w=IxO1S7hQ7dO3S7i!sg&jO4S7k!tmN!$f1$S7lO1S7mQ7hO3S7n!st&oO4S7p!stITO1S7qQ7mO3S7r!sg&sO4S7t!sgFiQ7qO3S7u!s_&vO4S7w!#8Q$7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85!#e,%!$8['!#5Q+4xO2S86!#|G%^O2S87!#8&%5Q64Q!sA$!#`u,8!#Kfb!#ST,!#rRF!t4$57Q5?O3S89!#QE&8:!#_:I8;!tx&6a!uh&!$2_$iO2S8<O2S8=!#_>58>!#T>,cO3S8?!#Eu-S8@!u|cc!#J0K56Q!#ZL+8A!#NCO6eQ1W!#Z1&8B!#Ss?!u]$C!#HT15HQ!$4_-!yM+5NO2S8DQ1WQ5O!t,&EO2eg02n;S8FQ4?Q4jO2eQ3Vp-0g02oFS8G!{V&7!$F9$ocS8H!{x/g030mS8I!sM-S8JO4Q!sw%8JO2n010!s#$20101eQ7<eQ64Q7>Q8!zn$!tm%2zO2Q1WQ4w!tj$!wscS!zqP@!#S5V6U!vx'G!#S/9!#fQ%b!#V+o!#eMK>!zF0!uQQZ!y=$F!wQ$!#e<>b!#UT3!z-,P!x?%5L!#NQ%e!y&&4a!y{+Q!yv,=O3Q!yq1Q!yl,=O3S8K!yl,K!yl6>!yl%BQ84!#685!td'!$=w&7?O2S8LO2S8MQ87!#On%WQ!#AK$2S8N!$r@&31JS8O!tg,1FQ8LO1S8Pg032JS8QQ2PQ1_!sy$O1S8RO4Q3WO3!#E_$!#7<&1VQ8MQ88!t8%!t,'Q!t$/8PQ4C!sc&S8S!{k'Q!#\Co^Q6bO7S8T!#^h+!$'e\!#89&!#XN$!vr%UO3S8V!#5T'WQ8A!z<E!wm&6`Q6dO2S8X!wx/f1!t%&YO2S8ZQ8B!zS1!$Cf%fcO2S8[!|y064Q8NQ8S!vh&!ve3!$XXO8UQ56Q3Q!uQ&!uG;Q8N!$XX&!s+$4g032jS8\!xW-LQ4C!#='l8W!#<HJ]!#<H+8Z!#<36^Q!#;}0!#;z~!#;z-!t-$8V!y_&5VO2S8_O3S8`!#4sUS8a!#<;-Q1aQ8Y!s{$!#4~9S8bQ!#<60!yF';g034?S8!$xT+4C!#5,$!#}k&!tz%d!$_t+8cQ3@Q1Wg034Y!s]+!$|1,4CQ5V!$bQ%!sd%e!$|1e56Q8_!zYDd!$`32S8fQ1;!||&8LQ41Q1:f0O2S8!#`3%8g!v_$LQ3@Q4CO1S8hO2S8iO2O2fAf1g035;S8j!sj31O2S8kO2S8l!sm$kQ8iO2S8m!#5X%!s<'!t'%5V!#TW%8ng035bS8oQ8lQ8m!sO31{f0!#Wn%5VO1S8pO2S8qO2g036KS8rQ8lO1Q3>Q!#do%d!sY/!s4$!wl$rQ1df1f0O2O1i2?1y!sH$?!sN%S8s!u#$k!wm&!u>%tQ8iQ8qg036iS8u!t/'!s%/a!t;0!s19a!sS&!t%$g037!x1$!s1$8!$R,$!td$4O2i2@1m!s]$@i2A1n!s1$AS8vQ8L!wX$!tk%LO2Q8hQ8pg038V!zE&!t2&@!zK$!tW83?!$in&@f0O1!#[e'!z^%8eO<S8wOBO<O6f0O4Q!w`$9;S8xQ1DQ1\O2S8yQ3h!#7N&!$~Y&_!#}20000S8z!sK'DO2S8{Q3:g039cS8|!sr%f1O3pB0000i2B2Ha!tY$BS8}Q!sS$!sd'!#~20BS8~Q!t\%2CO2S90!t\,2C!t\+2D!t\291!s|&!tL%2C!tL,!tF&92!tF0!sh0!sF$3!tF']O2S94!tF-]!tF,^!tF35!tF1]!tF56!tF1^!tF3!$YN&!#342!$`0+!#|Mn8VQ56Q5!$\=K3RQ8!$m?&!$Q9a51Q!#Mb%4O3S98!tWT!#9I$98!sg$!tb+S99!#qMH!|Q'!#?l$af0!#?i$9:f!%;a$f1Q1aQ9:!#7h$9;O!#ma&WQ5Af!#qA%2Q5BO2O2S9<!#9k37f0!#6#%9O2!#@N$7O3S9=!#7F$i2C8__sat18!tl%Ci2D!s8'!$R+$Di2E!s8'!#:U$Ei2F!s8'!#8-$Fi2G!s8'5!s8$Gi2H!s8'6!s8$Hi2I3Hx!v%%IO2i2J2Hx!u}$J!~q%O8O4!#Ph8!#C'+Q5M!vA&>O2Q8E!#Ff=1FQ9>O1Q!#GP/e!#It27@O4!#JE4A!#JE>AO3S9?!#JE'9?!#JE5B!#JE$FQ83!#He%!#J71CO2S9@!#={$8L!#sU-WQ!#cx$2S9A!uM:@O1S9B!#I=,9C!#I=`!#Hvw!uY$DO3S9E!#Hv&9F!~iG!#Bg+!#IHG!#I=4!tH$GO2S9H!v~$Y!v~&!|,/Q!#I:49AQ9C!#I:f9DQ56Q8U!#A_B9A!#I:0Q!#I5-9@!#I5o9F!#FUI9I!#I5+9H!#FE59J!#I5~!#I5B9EQ8_O3S9K!#I&V9L!#I&29G!#I&?9M!#I&2!#FI-9@Q!#F?09@Q8hO2S9N!#F7&Q!#F2'9@!#Ch$9O!#EA%9NO2S9P!~V%!s<+!sl%!#F$'9QQ8oQ9OQ9P!sJ38pO2S9RO2Q8rQ9OO!#Ef>!#EA'8tQ9NQ9RQ!#E1^8vQ9@Q9@!#Ca%9@!#DJ&Q!#CR/9QQ8yQ8zQ8}Q8~Q90Q91Q92Q93Q94Q95Q96Q!#?S~!#?S59E!#=zS9K!#?S4!#=w]CO2S9S!#=w0S!#=w%TO2O2Q!#=^6Q!#=I&!s+$!zP%D!s+$E!s+$F!s+$G!s+$H!s+$I!#H9%!#<L0!#<=5!t_$U!#:%$9>!#:%,!#9v;UO1Q!#]#$7?!sf$O1!#<R?D!#<R6E!#<R>EO3S9V!#<R+V!#<R5F!#<R$JQ82!#<R8GO2S9W!uO&@!#<R1G!uo&X!uZ:WO1S9Y!#<R-Z!#<R~!#<RY!uY$[O3S9\!#<R']!{hG!#<Rc!tH$^O2S9_!v~$G!#<RIXQ9Z!#<Rg[Q56Q9D!#<RCX!#<R>W!#<Rp!$T?J9`!#<R,_!#9m6a!#<R~!#<RC\!#<R%b!#<RWc!#<R3^!#<R@d!#<R?W!#<R2W!#<R%e!#<R5W!#<R%f!#<R&eO2S9g!#5#%f!#<-,W!#<R,hQ8oQ9fQ9g!sJ3!#<R$i!#<R%fO!#<RKeQ9i!#<Rc!uG$!#<R%W!#<R9h!#<R~!#<RX\!#<RTb!#<RoGO2S9j!#<R0j!#<R%k!#<R~!#<R:!t_$l!#:%%U!#<R-!#9v:l!#<R+C!sf$!#<RAH!#<R6I!#<R>IO3S9m!#<R+m!#<R5J!#<R$NQ81!#<R8KO2S9n!uO&W!#<R1K!uo&o!uZ:nO1S9p!#<R-q!#<R~!#<RY!uY$rO3S9s!#<R't!{hG!#<Rc!tH$uO2S9v!v~$^!#<RIoQ9q!#<RgrQ56Q9[!#<RCo!#<R>n!#<Rpt!#9}Jw!#<R,v!#9m6x!#<R~!#<RCs!#<R%y!#<RWz!#<R3u!#<R@{!#<R?n!#<R2n!#<R%|!#<R5n!#<R%}!#<R&|O2S9~!#5#%}!#<-,n!#<R+:0Q8oQ9}Q9~!sJ38pO2S:1!#<R%}O!#<RK|Q:1!#<RcnQ9n!#<R&n!#<R8:0!#<R~!#<RXs!#<RTy!#<RoKO2S:2!#<R/:2!#<R$:3!#<R~!#<R:!t_$4!#:%%l!#<R-!#9v9:4!#<R+G!sf$!#<RAL!#<R6M!#<R>MO3S:5!#<R':5!#<R5N!#<R$RQ80!#<R8OO2S:6!uO&n!#<R1O!uo&7!uZ:6O1S:8!#<R,:9!#<R~!#<RY!uY$:O3S:;!#<R&:<!{hG!#<Rc!tH$=O2S:>!v~$u!#<RH:7Q:9!#<Rf::Q56Q9r!#<RB:7!#<R=:6!#<Ro:<!#9}I:?!#<R+:>!#9m5:@!#<R~!#<RB:;!#<R$:A!#<RV:B!#<R2:=!#<R?:C!#<R>:6!#<R1:6!#<R$:D!#<R4:6!#<R$:E!#;p%:DO2S:F!~V%!s<+!sl%!#<R+GQ8oQ:EQ:F!sJ3!#<R$H!#<R$:EO!#<RJ:DQ:H!#<Rb:6Q:6!#<R%:6!#<R9G!#<R~!#<RW:;!#<RS:A!#<RoOO2S:I!#<R0I!#<R%J!#<R~!#<R:!t_$K!#:%$:4!#:%,!#9v;K!#<R+K!sf$!#<RAP!#<R6Q!#<R>QO3S:L!#<R+L!#<R5R!#<R$VQ7~!#<R8SO2S:M!uO&6!#<R1S!uo&!$#M9:MO1S:O!#<R-P!#<R~!#<RY!uY$!vK$R!#<R'S!{hG!#<Rc!tH$TO2S:U!v~$=!#<RINQ:P!#<Rg!v-$::!#<RCN!#<R>M!#<RpS!#9}JV!#<R,U!#9m6W!#<R~!#<RCR!#<R%X!#<RWY!#<R3T!#<R@Z!#<R?M!#<R2M!#<R%[!#<R5M!#<R%\!#<R&[O2S:]!#5#%\!#<-,M!#<R,^Q8oQ:\Q:]!sJ3!#<R$_!#<R%\O!#<RK[Q:_!#<RcMQ:M!#<R&M!#<R9^!#<R~!#<RXR!#<RTX!#<RoSO2S:`!#<R0`!#<R%a!#<R~!#<R:!t_$b!#:%%K!#<R-!#9v:b!#<R+O!sf$!#<RAT!#<R6U!#<R>UO3S:c!#<R+c!#<R5V!#<R$\Q7}!#<R8YO2S:d!uO&M!#<R1Y!uo&e!uZ:dO1S:f!#<R-g!#<R~!#<RY!uY$hO3S:i!#<R'j!{hG!#<Rc!tH$kO2S:l!v~$T!#<RIeQ:g!#<RghQ56Q:!$\fC:e!#<R>d!#<Rpj!#9}Jm!#<R,l!#9m6n!#<R~!#<RCi!#<R%o!#<RWp!#<R3k!#<R@q!#<R?d!#<R2d!#<R%r!#<R5d!#<R%s!#<R&rO2S:t!#5#%s!#<-,d!#<R,uQ8oQ:sQ:t!sJ3!#<R$v!#<R%sO!#<RKrQ:v!#<RcdQ:d!#<R&d!#<R9u!#<R~!#<RXi!#<RTo!#<RoYO2S:w!#<R0w!#<R%x!#<R~!#<R:!t_$y!#:%%b!#<R-!#9v:y!#<R+S!sf$!#<RAZ!#<R6[!#<R>[O3S:z!#<R+z!#<R5\!#<R$`Q7|!#<R8]O2S:{!uO&d!#<R1]!uo&|!uZ:{O1S:}!#<R-~!#<R~!#<RY]O2S;0O3S;1!#<R&;2!{hG!#<Rc!tH$3O2S;4!v~$k!#<RI|Q:~!#<Rf;0Q56Q:h!#<RC|!#<R>{!#<Ro;2!#9}I;5!#<R+;4!#9m5;6!#<R~!#<RB;1!#<R$;7!#<RV;8!#<R2;3!#<R?;9!#<R?{!#<R2{!#<R$;:!#<R5!$lh%;;!#;p%;:O2S;<!~V%!s<+!sl%!#<R';=Q8oQ;;Q;<!sJ38pO2S;>!#<R$;;O!#<RJ;:Q;>!#<Rc{Q:!&WQ&:{!#<R8;=!#<R~!#<RW;1!#<RS;7!#<Ro]O2S;?!#<R/;?!#<R$;@!#<R~!#<R:!t_$A!#:%%y!#<R-!#9v9;A!#<R+Y!sf$!#<RA^!#<R6_!#<R>!~@$B!#<R';B!#<R5`!#<R$gQ7{!#<R8dO2S;!$|O%:{!#<R1d!uo&D!uZ:CO1S;E!#<R,;F!#<R~!#<RY!uY$GO3S;H!#<R'I!{hG!#<Rc!tH$JO2S;KQ1WQ;3!#<RH;DQ;F!#<RgGQ56Q;0!#<RB;D!#<R=;C!#<RpI!#9}JL!#<R,K!#9m6M!#<R~!#<RCH!#<R%N!#<RWO!#<R3J!#<R@P!#<R>;C!#<R1;C!#<R%Q!#<R4;C!#<R%R!#<R&QO2S;S!#<R%R!#<-+;C!#<R,TQ8oQ;RQ;S!sJ3!#<R$U!#<R%RO!#<RKQQ;U!#<Rb;CQ;C!#<R%;C!#<R9T!#<R~!#<RXH!#<RTN!#<RodO2S;V!#<R0V!#<R%W!#<R~!#<R:!t_$X!#:%$;A!#:%,!#9v;X!#<R+]!sf$!#<RAe!#<R6f!#<R>fO3S;Y!#<R+Y!#<R5g!#<R$kQ7z!#<R8!}?$Z!uO&C!#<R1h!uo&[!uZ:ZO1S;\!#<R-]!#<R~!#<RY!uY$^O3S;!%:p&S;`!{hG!#<Rc!tH$aO2S;b!v~$J!#<RI[Q;]!#<Rg^Q56Q;G!#<RC[!#<R>Z!#<Rp`!#9}Jc!#<R,!&:Z6;d!#<R~!#<RC_!#<R%e!#<RWf!#<R3a!#<R@g!#<R?Z!#<R2Z!#<R%h!#<R5Z!#<R%i!#<R&!sP$j!#5#%i!#<-,Z!#<R,kQ8oQ;iQ;j!sJ3!#<R$l!#<R%iO!#<RKhQ;l!#<RcZQ;Z!#<R&Z!#<R9k!#<R~!#<RX_!#<RTe!#<Ro!xc$m!#<R0m!#<R%n!#<R~!#<R:!t_$o!#:%%X!#<R-!#9v:o!#<R+d!sf$!#<RAi!#<R6j!#<R>jO3S;p!#<R+p!#<R5k!#<R$pQ7y!#<R8mO2S;q!uO&Z!#<R1m!uo&r!uZ:qO1S;s!#<R-t!#<R~!#<RY!uY$uO3S;v!#<R'w!{hG!#<Rc!tH$xO2S;y!v~$a!#<RIrQ;t!#<RguQ56Q;^!#<RCr!#<R>q!#<Rpw!#9}Jz!#<R,y!#9m6{!#<R~!#<RCv!#<R%|!#<RW}!#<R3x!#<R@~!#<R?q!#<R2q!#<R$<0!#<R5q!#<R$<1!#;p%<0O2S<!~V&!s<+!sl%!#<R'<3Q8oQ<1Q<2!sJ38pO2S<4!#<R$<1O!#<RJ<0Q<4!#<RcqQ;!'Jo&;q!#<R8<3!#<R~!#<RXv!#<RT|!#<RomO2S<5!#<R/<5!#<R$<6!#<R~!#<R:!t_$7!#:%%o!#<R-!#9v9<7!#<R+h!sf$!#<RAn!#<R6o!#<R>oO3S<8!#<R'<8!#<R5p!#<R$tQ7x!#<R8qO2S<9!uO&q!#<R1q!uo&:!uZ:9O1S<;!#<R,<<!#<R~!#<RY!uY$=O3S<>!#<R&<?!{hG!#<Rc!tH$@O2S<A!v~$x!#<RH<:Q<<!#<Rf<=Q56Q;u!#<RB<:!#<R=<9!#<Ro<?!#9}I<!$b}'aQ<A!#9m5<C!#<R~!#<RB<>!#<R$<D!#<RV<E!#<R2<@!#<R?<F!#<R><9!#<R1<9!#<R%G!#<R4<9!#<R%H!#<R&GO2S<I!#<R%H!#<-+<9!#<R,JQ8oQ<HQ<I!sJ3!#<R$K!#<R%HO!#<RKGQ<K!#<Rb<9Q<9!#<R%<9!#<R9J!#<R~!#<RW<>!#<RS<D!#<RoqO2S<L!#<R0!%r`$S<M!#<R~!#<R:!t_$!'B=%<7!#:%,!#9v;N!#<R+m!sf$!#<RAr!#<R6s!#<R>sO3S<O!#<R+O!#<R5t!#<R$wQ!&^k$1V!&=R$Q<9!#<=0!&?M$2S<P!uE94xO1S<Q!#<=-R!#<=~!sH$:!zeG!#;OW8=!u{$@!#;:IPQ<R!#;:f5?Q56Q<=!#;:CP!#;:=4xQ4CQ!&?S~!&?S0!t-$89!#9H%S!#9HWT!#9H28<!#9H@U!#9H>4x!#9H14x!#9H%V!#9H44x!#9H%W!#9H&VO2S<X!}u&W!#8|+4x!#9H,YQ8oQ<WQ<X!sJ3!#9H$Z!#9H%WO!#9HKVQ<Z!#9Hb4xQ4x!#9H%4x!#9H9Y!#9H~!#9HW89!#9HTS!#9Hn4iO2S<[!#9H0[!#9H%\!#9H~!#9H,!&GA$<N!#95-!#6n95!#95,q!'W3$!#95@u!#956v!#95>vO3S<]!#95+]!#955w!&`U-!s$9g03:G!t10!&hw$!t4$O2S<^Q7;Q49Q<^Q7=!s/'A!s/'E!s/'I!s/'M!s/'Q!s/'U!s/'[!s/'_!s/'f!s/'j!s/'o!s/'s!s/'vQ3EQ<^!'jN-!s$7S<_O4S<`eQ<`g03;Vp,2fxQ1Jg03<hS<a!'i:/4pO1S<b!'`,%<cg03>9S<dQ49Q5fQ6@O1g03?FS<eQ4nO1!s>-Q<eQ4qO1Q3E!s9'!tj%S<fQ6BQ6qQ<_!'7`+:Q4;Q4=Q4>!'aj,!+j11!s24!&[1%<gO1!s$9S<hQ1=Q1:Q<hQ!+kt%:Q<h!+kt$<i!x=%g03@QS<jg03Abg03C1S<k!'cA3!+jg-!s5'!tH?lO1S<mQ49Q6@Q4B!&;<%!s4$6>!s/%g03D?S<nQ4dQ<k!&Z3%7XO1S<oO1S<pO1O2!sh-~!sh+4BQ30!s40Z!s40[!s40\!s4,\!s=,4DO1S<q!s7'!s/'!uq%!+_D$!sS-G!s40H!s40I!s40J!s40K!s40L!s40MO1S<r!s7-NO1S<s!tW'nQ4\Q!wP0!xm-!'nw$!w7/t!vL/n!uD,3l!tC+<kQ1D!s40A!yg-8O1S<u!su'v!sN,nQ4n!wg,1>Q!sL,w!tC-!sv&4!vX2VO1S<x!s7-W!sE0X!s40Y!s40Z!|N%!|K$3!s$aS<yQ49g03EMS<zg03FYS<{!&_c%4CQ<x!&kJ$<zQ!s=%7qQ4C!tT$UO1!sB3m!sB'T!sB5h!sB'S!sB5d!sB'R!sB5]!sB'Q!sB5Y!sB'P!sB5S!sB'O!sB5O!uQ$s!s=3K!s=$r!s=3G!s=$q!s=3C!t/'C!t/5?Q4C!'E#$3EQ<z!wn?S<|Q<b!xL$!&zu1!+i^6!s%~!s%C2<O1!s$~1S<}!vg'!&}`1!v$%!sE$1S<~!sJ6cQ!s=-!&}\'6o!sO32|Q!sf7!&Je&!sB8}!s=9~!s=830!s=9Z!s=9[!s=9\!s=84C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9!yl&!',h-!s$cQ49Q79Q4j!s/'a!s/&7@!s/'D!s/'H!s/'L!s/'P!s/'T!s/'Z!s/'^!s/'e!s/'i!s/'n!s/'r!s/'uQ3EQ79!#66?=0!t~'!#H@$79O2S=1Q!&sK$!u1&j!#7%$=1O1O3Q=!'Uc&!s%%6@Q1{O2S=2Q3?O2S=3Q6@O2S=4Q37Q!s4$!s/$2Q3?Q37!sV%!+,S$O4!']~$4!#8e%!sYD2y!sY+n!tb&4!uU&9S=5Q62Q3BQ3bg03GeS=6Q3G!']5$2S=7!sy$!s9+Q!sU$O4S=8O2Q10Q=7g03I4Q1JQ<aQ<cQ3WQ<dQ<fg03J;Q<h!#H$%3a!t[$:O2Q<_O5Q!'^@&8Q=8O3dQ3Xg03KMS=9Q11f0O1Q11f1O!+8F$0Q11f2O1f1f0!'`j'41f3f2O2!s/%1O2O3S=:!#PZ$!sI,!%_S$!s/$0O2!sc&1f3O!sA%3!sV%S=;Q=:!sB&4O!t$%!sB&g03Kkf2!tJ%f0n20!#Nl&12!s-%0i2K2b!#Q6$Ki2L2b!'f%$L!s+$AS=<Q!uM4=!'<L$K!s+$L!s+$AS==f0Q1:!#J?-O3S=>Q1FQ<hO1S=!&U/&<h!wE%!u[$Q1:Q=>!u]$!s1$?O2O3dO4i2M1!#R|$Mf4f3!u:&LQ5cg03LOQ1@Q1;O2S=@Q=@Q1Vg03M;S=A!&r[$NFQ=5O1S=Bf0O3S=C!wQ$1Q1@O1S=!$N%%g03OPS=Ef0g03P]g03QkQ6Bg03S9O2Q=BO2O2Q7:O3S=FQ!'b'&!w\&!'b4+f!z&$G!w9'i2N1r!v2$NS=H!th%TB!#RK/=5O4S=Ig03ULS=J!#P=$VUS=Kp,2fx!#O,'!#Mh&Q<jO5Q!sD&f0Q!'a6&g03W\!u_$O2O1S=Lg03XdS=MQ4?!#NJ'Z1!sH%3S=N!so$S=O!#Ug$O2i2O1R!xW$OO2Q5cQ!vl'Q!vP%!u6$Q=IQ!ts$Q!tn3=>!tn-S=PQ!t$,S=Q!s~%!s|,5cQ1;Q5fQ5dO1S=R!z|'SQ=S!t5$!t2%P!u_+1!yb'l!yb&Tf0!t9$O3!vu%[:S=!+h/B2ra!t~'!+B$$f0!'9Q$;S=V!sm%\J!sR'dsO2S=W!s=%]\S=X!s~-2!,%r$S=Y!~6'!x}$1Q6:O2Q1F!'z4-S=ZO3Q!z#'Q!yz&^oS=[!yi+\!sj,!~a$Q=GO3S=!'Q?-NS=^!vn%!wt%P2m!}T%P!#[x%OS=_O2S=`f0!w+$Q!vg$A!y{$Bf!'fz%=DQ=FQ!t#1!xF1!w:/=LQ!y?&!x:%Q!t'%!sz'3!sz/!u7+6!u7+!t3G4!t35!sy57!syP5!sy2!u+&!sy19!syP8!sy3!sN:9!sN0!tG&!sN6<!sN2!sF3=Q1FQ<lO1S=ag03`NS=bQ!s%F!}:&8Pg03aVS=cQ4CQ4!}:$dO3S=eQ9BQ!s<&1Q1:!'ow45V!|o&f!}q%gO2S=hO3S=iQ9Y!sbA1AQ7a!'qu'O2S=jO2S=kO3S=lQ9p!sdEb!sd0mO2S=nO3S=oQ:8!sdD1>!tM$S=p!sl0qO2S=rO3S=sQ:O!slD2vO1S=t!u|&u!sj%vO2S=wO3S=xQ:f!sjD5!sj$y!sj&z!sj%{O2S=|O3S=}Q:}!sjD32O1S=~!sj%>0!sj$>1O2S>2O3S>3Q;E!sjD4]O1S>4!sj&5!sj%6O2S>7O3S>8Q;\!vtEMO1S>9!sj&:!sj%;O2S><O3S>=Q;s!w`G1LO1O1S>>!so&?!so%@O2S>AO3S>BQ<;!uGEgO1S>C!sj&!,<6$>EO2S>FO3S>GQ<Q!t[G4fO1!y:/>HO2S>IO3S>J!}J&S>K!#pI'!}U9!'vu$<mO2O1Q!#<V,Q<|O3!~8<>Q=aQ!t4+!#4&$ef0O1Q>KQ=<Q!#Aq&=TQ=a!#A[&l!#A[2T!#A[+a!#A[%!#AV$!#57&!#;s+!#ep&l!#ep$>LQ=aO3!'zI$Q=a!s+$!ts3@f0!tr/012=f1Q=Tf0O6!sT5?Q=T!sU,g03bSS>MQ=@Q=_f@Q>MQ!#=n<AQ!#=`0Q=V!s+$W!s+$!#<a2A!#oq%!#7k&A!#<^$!#<O&!#<5-C!#8-7O!#</'!#<%$Q>JQ64!uw6!uI0!tZ$!#?CSQ>!'Rj%;S>N!uK>@!uK2@!uK=B!uK@f0g03bmS>OQ49Q3cQ!,&u'!,2;'AQ<oO1S>PO2S>QQ>P!#M]$3cO1S>RO3S>S!{'&>GQ4xQ>IQ>OQ!s;,BQ<9Q>F!s;1=Q;qQ>A!s;18Q;ZQ><!s;13Q;CQ>7!s;0=}Q:{Q>2!s;1xQ:dQ=|!s;1sQ:MQ=w!s;1oQ:6Q=r!s;1lQ9nQ=n!s;1iQ9WQ=k!s;1eQ9@Q=h!s;/!#<3&LQ=dg03dA!s@+!$-0'8]Q8^!'Bl,xO3S>T!$#W/4uQ3?Q4CQ3?!$$B&L!&zf'S>!&CN$!#Mo$!s{'aQ8b!'A2,!s{$V!s{03aQ5dQ=dO2S>Wg03eSS>X!#=z'>YO6g03fiS>ZQ!xM$Q>R!'%N%>WO1!$0=G!#|I@!&uJ&!$Dm$!y^%[O3S>\Q56Q!'5k'!$/nD1WQ2Pf0!si&]Q9:O2!#|$$!'5B%!+Bm1!vm2>UQ1a!uZ%O2S>!vi3!uY^!'1F$!$-4$>\Q!uT%_!uNO9;!tj$]!tj&`!uOA>WQ>YO6O7O!&,%&9IQ9JQ!yeD9@!ye-a!ye-S>b!sp'LQ9MQ!yZ9hO2S>cQ!yU%=gO2S>dO6Q!yP/!t0$Q>c!yPg!y7%!&r+'!vgH>]Q9S!y,QaQ!xzo!&m>$!xlRTQ!xaDcQ>d!xa1`Q9a!xaFW!xa-e!xa0f!sp'cQ9d!xa:kO2S>g!xa'jO2S>h!xa3W!xa$g!xan\!xaSj!xaQe!xaqb!xaVk!xaEgQ>h!xa1wQ9x!xaFn!xa-i!xa0j!sp'zQ9{!xa:nO2S>k!xa'mO2S>l!xa3n!xa$k!xans!xaR:2!xaQi!xaqy!xaU:3!xaEkQ>l!xa0:?Q:@!xaE:6!xa-m!xa0n!sp'BQ:C!xa:rO2S>o!xa'qO2S>p!xa2!t0$Q>o!xam!&BY'!xaLI!xaQm!xap!&=k$!xaRJ!xaEoQ>p!xa1VQ:W!xaFM!xa-q!xa0r!sp'YQ:Z!xa:wO2S>s!xa'vO2S>t!xa3M!xa$s!xanR!xaS`!xaQq!xaqX!xaVa!xaEsQ>t!xa1mQ:n!xaFd!xa-u!xa0v!sp'pQ:q!xa:|O2S>w!xa'{O2S>x!xa3d!xa$w!xani!xaSw!xaQu!xaqo!xaVx!xaEwQ>x!xa0;5Q;6!xaF!'KO+S>y!xa0z!sp'8Q;9!xa9>2O2S>{!xa&!#aA$|!xa3{!xa${!xam!%k-'!xaK;?!xaQy!xap!%f@$!xaQ;@!xaE{Q>|!xa1LQ;M!xaE;C!xa-}!xa0!%m+&;OQ;P!xa:7O2S?0!xa'6O2S?1!xa2!t0$Q?0!xanH!xaSV!xaQ}!xaqN!xaVW!xaD?0Q?1!xa1cQ;d!xaFZ!xa,?2!xa/?3!sp'fQ;g!xa:<O2S?4!xa';O2S?5!xa3Z!xa$4!xan_!xaSm!xaP?2!xaqe!xaVn!xaE4Q?5!xa1zQ;{!xaFq!xa-6!xa07!sp'}Q;~!xa:AO2S?8!xa'@O2S?9!xa3q!xa$8!xanv!xaR<5!xaQ6!xaq|!xaU<6!xaE8Q?9!xa0<BQ<C!xaE<9!xa-:!xa0;!sp'EQ<F!xa:FO2S?<!xa'EO2S?=!xa2!t0$Q?<!xam!%'j'!xaLL!xaQ:!xap!$~|$!xaRM!xaE<Q?=!xa08;Q8>!xaE4x!xa->!xa0?!xa'TQ<U!xa:IO2S?@!xa'HO2S?A!xa2!t0$Q?@!xam!+3c'!xaL[!xaQ>!xaqS!xaV\!xaE@Q?A!xa%g03h=S?B!#tD,JO3Q1;g03iJS?CQ10Q=!,|0%f0O1Q5=!$9\$?DO3O1S?Eg03icS?FQ>IQ>GQ<Qf1Q?FQ>FQ>BQ<;!s4&AQ>=Q;s!s4&<Q>8Q;\!s4&7Q>3Q;E!s4&2Q=}Q:}!s4%=|Q=xQ:f!s4&wQ=sQ:O!s4&rQ=oQ:8!s4&nQ=lQ9p!s4&kQ=iQ9Y!s4&hQ=eQ9B!s4&d!#u%&Pf1f0O5!s$;!vv$!$mP%Q1;Q?EQ!v/'Q=b!uc%Q>If1O4Q!v,%!#y~,>S?GQ21Q2Hg03k1g03kN!xV%1!-9n%O1Q1}Q1}Q3Bg03lcS?HQ1}O2S?IO6!$$o%1~Q1~O3Q64Q!#{|?D!#{|1D!#{|<F!#{|;S?J!$72$2fQ2t!s/$!-0E/Q>Jp!-0B5S?K!$=m$n7!t`'!#~;+Q>JO4S?L!st$bQ>JQ!-/t%S?M!s:+!+z-$bO3S?N!sO,!-Oi&!-A%$?O!s@-l!s@0P!s@-!-MH'rO3S?Q!s@-!--i%Q1vO3S?RQ1VQ?Bg03oH!$$S2dsO4S?!{w/S?T!sV$G!$$Z'O1S?UO2S?VO2S?WO2S?XO2S?YO2S?ZO2S?[O2S?\O2S?]O2S?^O2S?_fY!v{-hQ2sQ?_f0!s1&1VQ2jQ2r!s:&!s1$1VQ2lQ2q!s:&!s1$1VQ2nQ2p!s:&!s1$64Q?KQ?^Q64Q!-3=0!w|1dsO8!sg$gQ1J!sA%!ui,`!s@$i!s@6a!s@$k!s@6b!s@$m!s@%!-2oA?cQ2o!sj'!-2g2?dO2S?eO2S?fO2S?gO2g040X!uB1!w\,!uK0fAfGg041oS?h!#97'!ym&!#7-+!#715!$|OE<!${7'!,T<W!&uP$!#~h$3!#|/$?!#\#+!sa@!~a$?i!s[$!sl$!+tf'?j!%'tI!$-r&!,Rz05:O2S?kQ2Pf2!#}-$?!'G8%1aQ?l!s9$f1O2S?!#LG$!$|v1!#9M%p,1Sfk!+@:1!t4&cQ>Q!sx%>^p,1SO2O2eg043DS?n!~N'2O!#J-&!+|A&!+A7$p+01P!s~2!sN$!%0,\!+A:J!&q\1!%/wG!%/t&ZQ1WQ?k!%/l9!+A:'!uT8!vQ$2^O2eO?!~'$`Q?gQ!,T7%iQ1{g044XS?!|M&!#5s,!+3-%!+_,'g045aS?pQ1{Q!-PJ-?qO!+mR$5g0479S?r!sH$K!yz$!-=8+!t$>Q!si,f=Q1ip+01AO6!sdHQ1i!se$g047US?s!u=$!~',!s^BfHQ!~6-!sS-g!sV+1iO2S?t!~K0!~N7!,Go${f1Q5pO4S?u!yQC!,_i]!~S%!,Ei'!,bo$?v!+$q$?w!s-$!~62x!t#H7Q!,HU+3O3S?yO3S?zQ56Q?!,Fm&O7S?{!#4i`!t;2SQ?yO!t=$|!#5&+?v!#5&%}!#5&N}!#5&6~!#5&J!s+$!xS-!,ak-2!,ac$@0!s-$f0O2S@1!#5O%0Q5|O2S@2Q@!$Ix$@3!#5l-!yd/gQ1Df!sI$4!sP%5Q2Pf3!#6'$@6!#6''@6!#6'+@7!#6'6!s+$:!#61%!,:{-!{'&fk!$ED%!#Hm'n!{G,?t!#5{,!{23!+>0U3S!#JjA!uM$!-=I,!zr$!%@M11WQ3@!,S5'!sN-eS@!#7Ob!%Z&Y3R!,ak,!,']a1d!,<E,!,1?;k!wk+!#:LB!#?\X!u~9!,?994O6S@9!vDA!~}%!,<>-@:!#;[H?!%lJU7!vt1{Q1Vf!ys$@2!,<G&@;!s6$5!#;v87!w1,f!|D6!w;%!|G0f0O?i2Q2Hw!s6$QQ2K!#:@'!&KO$?aQ?fQ!,iT5!#<E+!#Jx'DQ2}f0Q!#<6%!-d/,@<!#;K&Q!#<1%NQ!#<12!sl3!sZ,f!-c_,f~!#<'2!s^0!tq-@<O7Q!#;{5!sV=!#;x2!#MH+!#;hB!#;XD!#9Ma!#:F%!#8~'!#8FRS@=!u4,!#7h0@4O2S@>Q@6O2Q!#75>S@?!#785!vC&fj!#785!-xL-!#78ijQ56Q!-GKD1WQ1DQ1D!#7-:}!xo$O2eS@@!#\bG!xE:!t{F!#6b+!#6]LS@A!wr$WQ1Df0!#6P3S@Bf0!v}+p,3PV2O!,kD/!#6Kd!#5?Kz!#5?[S@C!tp,!#50%>!#50?S@Df0Q1m!z?6p+01O!#536R2H!,yo$RQ2N!#3E$a!#50$bQ?e!#50&q!#507o!#508!-o],@E!#502SQ!#502!sl3!sZ,f5!tH,f{!#502!s^0!tq-@E!#508!sV=!#502!#[8+!{c&@=Q!~<-!v',!sO&fi!~<6!#[},2O7Q!|W+@AQ!z^%o!z^+HD!z^8Q@CQ!x@%!tC7p+01N!x@7S2H!-Yg$SQ2S!vU%b!x@%cQ?dg048h!v:4!#YZ<f1fG!v<1!#^4+!#XUa!#889!-/MK>[O3S@FQ5!--o/!#9?_!st%!#YC+!#XcS4vQ!-+|,!#IQ$G!-+|%!#9M-!s@%HQ?lO2Q!#Xa?!w7+fg!#Xf8w!#Xf,!sS+O2O2e!zF$!#c',!#Xk4!#K8$!sJ+>PO!#B&$!y$,+01L!#Y-o!#E]9!,P$B!w`%6!'>\5!s]G!#YtW!,ZW&@G!,Ci'WQ@H!#Z'=u!vVA!ws$!#Z0$=!#4P6!/3_&!#WX4~!#6Z%1}O2!}F3!s\,!#P{,~O2S@I!#Bwd!|S:!#VSL3O3S@J!#VE1!#VBq5!%;2$@K!#D4`!vF,4vQ!#U8+!#T7$L!#U7%!#U48f!%/n$@M!#DVD!~5+~!x%,ff!#975!xF+@I!#98$8!}s220!sK,p+01K!#P@~!#P@,!#O}B@JQ!,d[/!}aKK!#OzkdQ@L!}j/M!#OwCy!wV0!vl%!#<J3Q?de!%c^+Q?K!#<E$LQ?]Q64!-wX$!~#$aQ>Q!%ga$@N!$#s%5Q1V!sH31A!,?k$@OO2S@P!$-$%5S@Q!sS6>9O2S@R!$40%5S@S!sK62CO2S@T!$:8%5S@U!tE92wO1S@!to$W!sS$6O5S@X!tr:SO1S@YO2S@Z!sS$1O5S@[!sS97XO1S@\O2S@]Q!$Lh$5S@^!tz7]O2S@_!sK$vO5S@`!sx:cO1S@aO2S@b!sS$qO5S@c!sx7yO2S@d!sK$mO5S@e!sx:lO1S@fO2S@g!sS$jO5S@h!ut:TO1S@iO2S@j!sS$gO5S@k!sS94hO1S@lO2S@!%[,$2O5S@n!,<;$@oO2S@pO2S@qO2S@rO2S@sO2S@tO2S@uO2S@vO2S@wO2S@xO2S@y!,\,%bg04:?S@!#}{%!s-&O2S@{O1S@|Q3GQ!s1%}Q!-U=,!-Tu'S@~Q3G!s3$g04:iSA0g04;XSA1f0f1g04<GSA!,OO$4=!$#7$4O2SA3g04=[SA4Q1!-Hj$O3SA5Q!sQ'>EQ1{QA3Q!sG%>P!sG%6!s6&5V!s6%!#?]$!-yg'4>o!t0$!-}p'Q1aQ1gQ2Pg04?`SA8g04@=SA9g04@ZSA:f1O:SA;Q3G!%K\%!tL$A;O2g04Ac!v+&O1SA<g04BKSA=!tg$9g04C1SA>!t>:QA8QA9QA:QA1f0QA5O<Q!sSL7O<O4i2T3lm!#MY$TQ3WO3dO7i2U7fv_li!-{-%Ui2V8hyp!s8,V!%+]&xQ@NO3SA?eQA?!#M;%4xQ1{!yt+f0!#3I&!#M+$g04C^SA@!sD$G!%~+%>!,b~%!$6%$!${?+p+01RO3SAA!#4{-SAB!sU&<TQ<U!$zq+!sU+!%|J/SADO7Q@Nf0O!+ku$MQ64Q@QQ@yQ@|Q@}Q!yu,QA0!v=$f1!y;%!y3,7q!x{%E!s?'!y<'@O!s?%F!y</QA;QA<Q!x6'!w\ME!x1OFO<!#85%!x&+!ww%!wk0<9Q@PO3SAGeQAG!wk&<9!wk6E!wk-E1SAH!wk&!&?,$>E!%'9%!x'&B!s>,!wT&BQ<CQ!wr3!#CM&!$@=$!wa3JO7QAIQAJQAB!$8K+??QAD!$6U&SAK!$8e/!#@Q$<G!%~_$!$8s$<9!%0C'!$8uH!#CAV!$>o$!$;9,!sS@SQ!$AI-!$9cF!uO&MQ<[!uO%<\Q<LO2!$9sH=Q@P!{I2SQ@x!{IOm!{0%L!{I3>9!s?%M!{IhL!{IOM!{IH;qQ@!~W$NeQAN!{I&;q!{I6@!{I'Q!{D+!&\w$>@!{D'!s>%B!s>,!%3Z$!{\&=!s>,!y~%!$O&$!{\3O!sD'}Q;~!{\4PO7QAOQAPQAI!{\-;QAJ!$Dn&SAQ!{\70Q!&OX&?:Q;q!{\~!{\'!$M0$!$IR,!|1E!$Ob'!{\N6!{Q$!{g'5!{\D!$H4%=!vf'BQ!#3,80!#3,-!vO~!vO3!#3,O!vOZ!#3,,5!#3,MR!#3,1UQ@w!#3,Nh!~l%R!#3,22C!s?%S!#3,gR!#3,NS!#3,HZQ@TO3SATeQAT!#3,&ZQ!#3,4;!#3,5!#J\$;!#3,3!s>'!#3,%H!#3,&!s>'!%?d$!#3E%8!s>,!#3#%cQ;d!#3E3U!sD'fQ;g!#3E3VO7QAUQAVQAO!#3E,7QAP!$Vp&SAW!{t6;hQ!&qK&?6Q;Z!{t~!{t+e!{G0!|IG!$ad'!{tM;n!{i$!|#&;m!{tD!$Z6%=!vf'IQ!#6n7;h!#6n/!vO~!vO2!#6nP!vOY!#6n+!vOF!#6n+!vO%!#6n9;h!#6n/!vO~!vO2!#6nP!vOY!#6n+!vOF!#6n+T!#6n1XQ@v!#6nNd!#6U$X!#K@3!#QV%Y!#6ngX!#6nNY!#6nHCQ@WO3SAZeQAZ!#6n&CQ!#6n46!#6n5C!s@%!#6n3!s>'!#6n2!s>'!#6n%H!#6n&!s>+ZQ><!#7-&3!s>,!#6h%LQ;M!#7-3[!sD'OQ;P!#7-3\O7QA[QA\QAU!#7-,3QAV!$l[&SA]!|47QQ!'?#&?2Q;C!|4~!|4+N!{_0!#7[GH!|4UW!|%$!|?&;V!|4D!$oy%=!vf'OQ!#:W8Q!#:W/!vO~!vO3!#:WO!vOX!#:W-V!#:WM!vO%!#:W:Q!#:W/!vO~!vO2!#:WP!vOY!#:W,V!#:WM!vO%!#:W:Q!#:W/!vO~!vO2!#:WP!vOY!#:W,V!#:WMW!#:W1[Q@u!#:WN]!#:>$^!#:W3Y!s?%_!#:Wg^!#:WN_!#:WG:{Q@ZO3SA`eQA`!#:W%:{Q!#:W41!#:W4!'ts$>1!#:W2!s>+!#:W1!s>+!#:W1!s>,!#:W$!s>%3!s>-CQ>7!#:o%!%c,$!s>%!#:Q%5Q;6!#:o3a!sD'8Q;9!#:o3bO7QAaQAbQA[!|2,>~QA\!%-/&SAc!|L7!#3j$Q!%0M$:{!|L~!|L+7!{w0!#7sG1!|LU@!|A$!|W&;?!|LD!%1M%=!vf'UQ!#>@8:!#>@-!vO~!vO4!#>@O!vOY!#>@,?!#>@M!vO%!#>@::!#>@-!vO~!vO4!#>@O!vOX!#>@-?!#>@M!vO%!#>@::!#>@-!vO~!vO3!#>@P!vOY!#>@,?!#>@M!vO%!#>@::!#>@-!vO~!vO3!#>@P!vOY!#>@,?!#>@MZ!#>@1^Q@t!#>@N!#>#%d!#>@3\!s?%e!#>@gd!#>@Ne!#>@HdQ@]O3SAfeQAf!#>@&dQ!#>@3={!#>@5!$'K${!#>@3!s>'!#>@2!s>'!#>@2!s>+!#>@1!s>+!#>@$H!#>@&!s>'!%zP$!#>X%x!s>,!{-%!%UX$!#>X2!+M@&!%U+$!#>X2hO7QAgQAhQAa!#>X,zQAb!%KD&SAi!|d6:rQ!+=J&>yQ:d!|d~!|d'!%S^$!%P$,!}9E!%V8'!|dM:x!|Y$!|o&:w!|dC!%Nb&=!vf'[Q!#B%7:r!#B%/!vO~!vO3!#B%N!vOZ!#B%+!vOE!#B%,!vO%!#B%9:r!#B%/!vO~!vO3!#B%N!vOZ!#B%+!vOF!#B%+!vO%!#B%9:r!#B%/!vO~!vO3!#B%N!vOY!#B%,!vOF!#B%+!vO%!#B%9:r!#B%/!vO~!vO2!#B%O!vOZ!#B%+!vOF!#B%+!vO%!#B%9:r!#B%/!vO~!vO2!#B%O!vOZ!#B%+!vOF!#B%+]!#B%1`Q@s!#B%NS!#Ah$j!#|d3!#Y\%k!#B%gj!#B%Nk!#B%HMQ@_O3SAleQAl!#B%&MQ!#B%4v!#B%5M!s@%!#B%3!s>'!#B%2!s>'!#B%2!s>+!#B%1!s>+!#B%1!s>'!#B%%H!#B%&!s>+dQ=|!#BA&s!s>,!#A{%VQ:W!#BA3m!sD'YQ:Z!#BA3nO7QAmQAnQAg!#BA,vQAh!%lB&SAo!||7[Q!+n9&>uQ:M!||~!||+X!|O0!}QG!%w6'!||Na!|q$!}/&:`!#BAC!%o`%=!vf'aQ!#Ej8[!#Ej/!vO~!vO2!#EjP!vOX!#Ej-`!#EjM!vO%!#Ej:[!#Ej/!vO~!vO3!#EjO!vOY!#Ej,`!#EjM!vO%!#Ej:[!#Ej/!vO~!vO3!#EjO!vOY!#Ej,`!#EjM!vO%!#Ej:[!#Ej/!vO~!vO3!#EjO!vOX!#Ej-`!#EjM!vO%!#Ej:[!#Ej/!vO~!vO2!#EjP!vOY!#Ej,`!#EjM!vO%!#Ej:[!#Ej/!vO~!vO2!#EjP!vOY!#Ej,`!#EjM_!#Ej1cQ@r!#EjN!$Wa%p!#`m3a!s?%q!#Ejgp!#EjNq!#EjH6Q@bO3SAreQAr!#Ej&!vs$!#Ej1q!#Ej56!s@%!#Ej3!s>'!#Ej2!s>'!#Ej2!s>+!#Ej1!s>+!#Ej1!s>'!#Ej2!s>+!#Ej$H!#Ej&!s>+MQ=w!#F&&o!s>,!#Ed%?Q:@!#F&3s!sD'BQ:C!#F&3tO7QAsQAtQAm!#F&,rQAn!&9%&SAu!}<7DQ!,Ji&>qQ:6!}<~!}<+A!|g0!#FWG;!}<UJ!}1$!}G&:I!#BYC!&<G%=!vf'gQ!#IS8D!#IS/!vO~!vO3!#ISO!vOY!#IS,I!#ISM!vO%!#IS:D!#IS/!vO~!vO2!#ISP!vOX!#IS-I!#ISM!vO%!#IS:D!#IS/!vO~!vO3!#ISO!vOY!#IS,I!#ISM!vO%!#IS:D!#IS/!vO~!vO3!#ISO!vOY!#IS,I!#ISM!vO%!#IS:D!#IS/!vO~!vO3!#ISO!vOX!#IS-I!#ISM!vO%!#IS:D!#IS/!vO~!vO2!#ISP!vOY!#IS,I!#ISM!vO%!#IS:D!#IS/!vO~!vO2!#ISP!vOY!#IS,I!#ISMb!#IS1eQ@q!#ISNK!#I:$v!#h?3!0J?$Aw!#ISgv!#ISNw!#ISG9nQ@dO3SAxeQAx!#IS%9nQ!#IS4m!#IS4!-6Q$=m!#IS2!s>+!#IS1!s>+!#IS1!s>,!#IS0!s>,!#IS0!s>+!#IS1!s>,!#IS0!s>,!#IS$!s>%o!s>-6Q=r!#Ik&l!s>,!{v%!&ke$!#Ik2y!sD'zQ9{!#Ik3zO7QAyQAzQAs!#Ik,nQAt!&aQ&SA{!}T69|Q!-'&&>mQ9n!}T~!}T'!&ik$!&f5,!~%E!&lE'!}TN3!}I$!}_&:2!#BqC!&do%=!vf'mQ!#M<79|!#M<-!vO~!vO4!#M<N!vOZ!#M<,!vOE!#M<+!vO%!#M<99|!#M<-!vO~!vO4!#M<N!vOZ!#M<,!vOE!#M<+!vO%!#M<99|!#M<-!vO~!vO3!#M<O!vOY!#M<-!vOE!#M<+!vO%!#M<99|!#M<-!vO~!vO4!#M<N!vOZ!#M<,!vOD!#M<,!vO%!#M<99|!#M<-!vO~!vO4!#M<N!vOZ!#M<,!vOE!#M<+!vO%!#M<99|!#M<-!vO~!vO4!#M<N!vOY!#M<-!vOE!#M<+!vO%!#M<99|!#M<-!vO~!vO3!#M<O!vOZ!#M<,!vOE!#M<+!vO%!#M<99|!#M<-!vO~!vO3!#M<O!vOZ!#M<,!vOE!#M<+d!#M<1hQ@p!#M<NG!#L{$|!#oi3f!s?%}!#M<g|!#M<N}!#M<HWQ@gO3SA~eQA~!#M<&WQ!#M<4j!#M<5W!s@%!#M<3!s>'!#M<2!s>'!#M<2!s>+!#M<1!s>+!#M<1!s>'!#M<2!s>+!#M<1!s>+!#M<1!s>+!#M<$H!#M<&!s>'!'M6$!#MT%i!s>,!#M6%`Q9a!#MT2B0!sD'cQ9d!#MT2B1O7QB0QB1QAy!#MT,jQAz!'5b&SB2!}l7eQ!-g+&>iQ9W!}l~!}l+b!}?0!~AG!'@V'!}lM9k!}a$!}w&9j!#C1C!'9$%=!vf'sQ!#P}8e!#P}/!vO~!vO2!#P}P!vOY!#P}+!vOF!#P}'!vO&!#P}:e!#P}/!vO~!vO3!#P}O!vOY!#P}+!vOF!#P}'!vO&!#P}:e!#P}/!vO~!vO3!#P}O!vOY!#P}+!vOF!#P}'!vO&!#P}:e!#P}/!vO~!vO2!#P}P!vOX!#P},!vOF!#P}'!vO&!#P}:e!#P}/!vO~!vO3!#P}O!vOY!#P}+!vOE!#P}+!vO&!#P}:e!#P}/!vO~!vO3!#P}O!vOY!#P}+!vOF!#P}'!vO&!#P}:e!#P}/!vO~!vO3!#P}O!vOX!#P},!vOF!#P}'!vO&!#P}:e!#P}/!vO~!vO2!#P}P!vOY!#P}+!vOF!#P}'!vO&!#P}:e!#P}/!vO~!vO2!#P}P!vOY!#P}+!vOF!#P}+g!#P}1kQ@o!#P}N!%]y$B3!#P}3!%yS$B4!#P}fB3!#P}MB4!#P}H@Q@jO3SB5eQB!&Ef&9@Q!#P}4g!#P}5@!s@%!#P}3!s>'!#P}2!s>'!#P}2!s>+!#P}1!s>+!#P}1!s>'!#P}2!s>+!#P}1!s>+!#P}1!s>+!#P}1!s>'!#P}%H!#P}&!s>+WQ=k!#Q=&e!s>,!#Pw%IQ9J!#Q=3!%P`&!'oD$!#Q=27O7QB6QB7QB0!#Q=,fQB1!'e\&SB8!~+7NQ!/No&>eQ9@!~+~!~++K!}W0!~YG!'pP'!~+NT!}y$!~7&9S!#CIC!'hz%=!vf&AyQ!#Tf8N!#Tf/!vO~!vO3!#TfO!vOX!#Tf-!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO2!#TfP!vOY!#Tf,!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO3!#TfO!vOY!#Tf,!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO3!#TfO!vOY!#Tf,!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO2!#TfP!vOX!#Tf-!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO3!#TfO!vOY!#Tf,!vOD!#Tf,!vO%!#Tf:N!#Tf/!vO~!vO3!#TfO!vOY!#Tf,!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO3!#TfO!vOX!#Tf-!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO2!#TfP!vOY!#Tf,!vOE!#Tf+!vO%!#Tf:N!#Tf/!vO~!vO2!#TfP!vOY!#Tf,!vOE!#Tf+j!#Tf1nQ3:!#TfN?!#TM$9!#Tf3l!s?%:!#Tfg9!#TfN:!#TfG8LQ@mO3SB;eQB;!#Tf%8LQ!#Tf342!#Tf4!0Q]$42!#Tf2!s>+!#Tf1!s>+!#Tf1!s>,!#Tf0!s>,!#Tf0!s>+!#Tf1!s>,!#Tf0!s>,!#Tf0!s>,!#Tf0!s>+!#Tf1!s>,!#Tf$!s>%e!s>-@Q=h!#T~$!'Vr&!sA'!|i%8]Q8^!#U%3!,eh&8aQ8b!#U%3=O7QB<QB!~6$!#U%+bQB7!+AB&!~D68!#QJ$Q1WQ>aQ8L!~D~!~D'!+Ir$!+E{,!~qFV!~DU;!~9$!~O&9:!#CaC!+D]%=!vc'0Q!#XO78i!#XO-!vO~!vO4!#XON!vOZ!#XO,!vOE!#XO+!vO$!#XO:8i!#XO-!vO~!vO4!#XON!vOY!#XO-!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO3!#XOO!vOZ!#XO,!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO4!#XON!vOZ!#XO,!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO4!#XON!vOZ!#XO,!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO3!#XOO!vOY!#XO-!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO4!#XON!vOZ!#XO,!vOD!#XO,!vO%!#XO98i!#XO-!vO~!vO4!#XON!vOZ!#XO,!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO4!#XON!vOY!#XO-!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO3!#XOO!vOZ!#XO,!vOE!#XO+!vO%!#XO98i!#XO-!vO~!vO3!#XOO!vOZ!#XO,!vOE!#XO+m!#XO,!,mJ>g04FE!#Un$Q>Q!,KR%1{!,KD$B>!+{{%3?Q5V!-#T$49Q!s=/@O!s=8>9!s=82C!sk9!t&:Y!s=9\!t&9]!sT9a!sT9y!sT9f!s=9i!s=9l!-&`%EQB>!,P$>!',=$Q>H!s/'E!s/'@!s/';!s/'6!s/'1!s/&={!s/'v!s/'q!s/'m!s/'j!s/'g!s/&42Q!2\F3!s$45eQ?L!'6V$MQ?\Q!,}j'2c!,}j1!+'|$2O2O2Q!+2J~!+2J~fnf!+9@,!~s6!'=;D99!,{D`2Pf!'o?$SB!/3f0B?!v~,!0sC?3!0sC&2!'?g0O2!+4wI?M!x_%NQ?[!x_+p,1S!x`0c!xX~!xX~!xX&g04GOQ!35ESf1f0O>!vfK!033$?OQ?Z!|G,!'rX'!vk/j!vk~!vk~!vk,H^!vk~!vk$O!vk%PQ?Y!vk-l!vk6n!vk~!vk~!vk,Im!vk~!vk$P!vk%QQ?X!vk-o!vk6s!vk~!vk~!vk,K<!vk~!vk$Q!vk%RQ?W!vk-t!vk6w!vk~!vk~!vk,LK!vk~!vk$!0+k$?TQ?Vg04MZQ>SQ!+BH,fG!'EB$NnSB@Q>S!2KD$B!'S`$!'Q-,!#=Q4!'YS[!+$?V>!0_<T!+O''O7g04P<!sW7O5!'ZKD99!u?<!+#A85O6!uqo!+1v%v!,@A%1!,~P,=p!,{~'BA!#{m$B!vFT!t-%BBQ8_!17+,!u8~!u8,>Q5v!u8,!$T$%D!u8[D!t--LO1SBEO2!uH~!uH-<t!u1%F!u1[FQ3t!ty/5zO7!s$+!'`qM!s+$<i2W4__p!sF%WSBG!~%34v!#6S%>]!#G9+>`O2O2g04P`SBH!'a@$9<Q4vf4!sW,1af3QBAO2SBI!1<1+1aQBI!-Ir'!sT3CO2SBJ!sT1JQ!wd$!sT5<tO2SBK!sT1KQ3q!sT%!2X=$O!%,V&!'b`7!s+$<!s+$WSBLf0!t1/p!3Ws3!s%$!2x|0O2SBM!21?$df3!tQ$M!u#$SBN!u&2!+9I&!sS,j!sH2l!sH4n!sH2o!sH4s!sH2t!sH4!'o<-9O2SBO!vk3!sG,@iO2SBP!uG1P!'`O$BQ!s^$BH!vv,O2!vL422!v3%R!sj1R!3@E$B!$2F$,1Sf3!#M@&6!#Xu/B@Q!,U$2cQ1U!#U6$!s=/!sy%!s=4!tX&BAO2Q5V!sF=CO2QBE!sF<!ys%T!t18!xP%!s`5!+Xa,!sC5l!sC?!'{h,!sC5!x'-!tY5!wb$4Q>R!#VC8SBUf1O2eQB@Q?S!s1$!#>2-!2Y6$?GQ?UfFQ2d!,]T$!,s7%1O1!#B2'g04Q=!#B-,g04R!x}$SBVQ10Q=Rf3f1O1f4f1O1!+]T/>!su&2O!+_h+000i2X2m'!sH$X!s+$@!tH,0O1g04Sef1!sZ-12@p,9ROM_local!#?}+bQ1;QBVfIf1QB@Q>S!-W'$BWp,6HLFimg!#TL%!t}$X!#Vc%BGQ!~O1BM!sM&4O2SBY!u`%BYQ!}~;Q!sJ-!~$;!sJ0!~&:!sJ0!~+:!sJ/!}u3BP!sD0!}[>BR!sP0!}A+QBY!}B<BUQBX!yW+!s2%f1O3i2Y2HG!y\$YQ?CQBWO1e!#fX%!ys'7!#cZ6i2Z3Hi!1XK$Zi2[3Hz!2v+$[!1Xx$!-'2'1012!s/$0!,hj$M!s+$S!sLHR!sLHQ!sLCi2\3Hsc!s3$\!sS'1!sS4Q>!#Vl$=WQ?JQ64Q2!+e$$!+dC$T!wD$0Q?H!+gx$O3SBZ!s:&1{!3pZ,!3ps+3SB!'mj$IQ2QO2SB\O2SB]O2SB^O2SB_O2fl!t7$OQB_fj!s1$TQB^fgQ64QBZQB]Q?I!s2$[QB\!,jz%!3q|-64!t+%!sA&!2`w,!s8'!+05&O2!x,/Q=Weg04U9SB`!+iE'!,vM,!4?1%5VO2dO3Q=DeSBaO2SBb!-'E,4UWSBcQ<yQBa!z`$1!2gs'f@QBaO!3gp$!2h1,2!+k;%;Q!so$!s<&3Q!tS+EQ1E!t<%dO2SBe!,nt+!t7&d!t7+!/%''<pO2O1SBffAQBd!tC+Bf!t=/eQBf!t7/F!ud&=t!ud,=t!ud-gO2SBh!tN4g!tN,BTO1SBifBQBg!tD,iO2SBj!tG,hQBi!tG/G!tG'y!tG-y!tG-kO2SBl!tG4k!uo-!xT+1SBmfCQBk!tN,mO2SBn!tN,lQBm!tN/H!tN'~!tN-~!tN-oO2SBp!tN4o!tN,3lO1SBqfDQBo!tG,q!w5/pQBq!tD/I!tD&>4!tD,>4!tD-rO2SBs!tD4r!ul-DO1SBtfEQBr!tD,t!tD/sQBt!tD/J!tD'9!tD-9!tD-uO2SBv!tD4u!tD,<vO1SBwfFQBu!tD,w!tD/vQBw!tD/K!tD'>!tD->!tD-xO2SBy!tD4x!{A/!+@@,<w!{F%zfGQBx!tS,zO2SB{!tV,yQBz!tV/L!tV'C!tV-C!tV-|O2SB}!tV4|!tV-!$L^$O1SB~fHQB|!tL,~!uy/}QB~!tI/MQ1I!t2$C0O2SC1!t23C0!t2&=ZfIQC0!s}+=ZO2SC!t$,C1!+v^$64!+w64NO4SC!2uy/fNQ6:O2SC4!s\$SC5!+w?2P!+w?7SC6!2nj%!so,=fO!4MT-!t537O2SC7Q1FQ>QO1SC8O3SC9!sL2=uO2SC:!~`$SC;!sD3zO2SC<!}V$SC=!sD2>0O2!|S$SC>!sA35O2!{P$SC?!sA3:O2!zM$SC@!sA3?O2SCA!y;$SCB!sA0DO2!x0$SCCO2SCDO2SCEO2SCFO2SCGO2SCHO2SCIO2f9Q64QC9QCIQ!,}$$B!-sn$0!2xo$C8O!2xG/QC8O2QC7f8!#E|$C;QCH!s`'i!s`/Bi!s`+BjQC:f7!sX&=QCG!sX'm!sX0m!sX,nQC<f6!sX&>QCFf5!s1$?QCEf4!s1$@QCDf!yb$CBQCC!sy'z!sy0z!sy,{QCAf2O6f1!#A42QC3e!sn$5QC6!sn&=Z!sn/=Z!sn+C2QC4!-#n$DQ=\fHf1g04Vaf1Q49Q=DQ67!s/&=f!s8':!s/&!-0&+!-++&!sQ'u!s/'z!s/&>0!s/'5!s/'!sl'>?!s/'DQ3EQ=D!#zO:Q=[Q3Xf0O5O2i2]2Hr!u:$]!s+$N!#C~$^3A1!#W;$^i2_3A2!#EC$_i2`3A2!1iF$`i2a3A2!$XY$ai2b3A!#Ed%bi2c3A2!+IS$ci2d3A!#X'%di2e3A!#X>%ei2f2A!sL%fi2g2A!2]-$g!tR%h3KIL!s7$hi2i3HW'!s3$ii2j3Hgr!s3$ji2k3Hag!s3$k!#F4&l3Hms!s9$l!s+$Mi2m4__rc!s4$!1w~$li2n4Hinv!s4$n!#D`'1!#E5:o3Hf!vH%o!sSEp2H!-EK$p!sRC!s+$O!#F\'!sL-12>000i2q1e!u-$qi2r4Hsok!s4$ri2s3Hfb!s3$si2t3Hv!s3%ti2u5Hpin!uy%ui2v4Hsc!w:%v!s+$\i2w5HROM!s;%wi2x2U!wh%xi2y3AP!xD%yi2z3AP!xD%zi2{3AP!wv%{i2|3AP!sZ%|i2}3AP!ss%}i2~2AP!s2$~i304C18!s@$30i313C!s3&1i322MF!s2$2i332Hz!s2$3i345Vwr!4&B$34i353Vti!s3$5i366Vinlen!s6$6i373Va!sC%7i383Vn!s3%8i393Vhw!s3$9i3:3Vih!s3$:i3;3V!y5%3;i3<3Vs!y<$3<i3=5Vlo!w#%3=i3>4V!vd&3>i3?7Vhshift!s7$?i3@6Vhmas!sU%@i3A3Vh!sq%Ai3B3Vh!sa%Bi3C6Vw!sP+Ci3D3Vp!sP%Di3E4Vws!us%Ei3F3Vw!sA%Fi3G3Vw!sk%Gi3H2HW!s2$H!-K7/!-432!-L/1<iQ1;e!#T0%<!-M{-1Q>LQ1;e!-4V<!-I|21I!,4y'!-I&,!{$$!-H|'O2ei3I4Lil!xV%Ii3J4Lai!s4%Ji3K4Ln!s4&Ki3L3L!vE&Li3M3L!ue&Mi3N3LIN!s3$Ni3O5Lstrm!s5$Oi3P3LHD!s3$Pi3Q3LPV!s3$Qi3R2L!vC%Ri3S2LS!s2$Si3T3Ls!yh%Ti3U3H1!}5$3Ui3V2H!u1$3Vi3W2H1!s2$Wo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fill_window_high_wf : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma reg_in_true_In : forall (r : reg) l, reg_in r l = true -> In r l.
Proof using .
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_false : forall (r : reg) l1 l2, reg_in r l1 = false -> reg_in r l2 = false -> reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

(* [comment removed for export] *)
Theorem fill_window_correct :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S ->
  exists R m', msteps DPImg.psegs (mkst regs0 ((waddr! AddrP.f_fill_window) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs0 r)
    /\ zstR m' S p zp (fill_window ds)
    /\ fw_wf ws hs (fill_window ds) /\ CSTL (fill_window ds)
    /\ agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWin6Dp ()) [] "#'VSp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000JS11g000mS12g001KS13Q!s%1g0020S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g002US1;p,5regs0g003\S1<Q!t&$4?S1=!sy$!sq&>O1S1?g004dS1@!s=$g005BS1Ag005^S1BQ1?Q!sA&O2dO3S1CO2p,2raO3Q10Q1:Q!t=,Q1<!sV'!t3,DQ1AQ!so&D!sj&EO2g006AS1Fp,2spO1!stD!tz$GO1S1H!sw-H!sw&IO2Q1Fp,1SO1O3g00Ugg008XS1J!sg'!s%%=!s+1!s%2!sM/!u5&KO1S1LO1S1MO1!s$,S1N!s5/!s9%O!t:7!s/%NO1S1P!sW3Q!tk:!sO4R!sO1!tY+S1Sp,3memp,1S!vi$p,1pp,2zpp,2dsp,3HFWO<g00_kS1Tg00AaS1U!sC$!x\$H3S1V!s5&!s,%3g04X2Q1JQ1OQ1QQ1RQ!t4M?Zg01?RS1W!t1+4YAS1XO2g01>4Q!tJ+Q!tE1f1O4g00:@S1Yg00<ES1ZQ!sl+O2g04Zef5f4f3O3g02SiS1[g03LO!xw$:O2S1\Q1\Q1[Q1:g02TCQ11Q12Q!|;']O1S1^pB1!}3$_Q1_g009eS1`g03ULS1aQ1Jg03VUS1bp,2fx!zH09!wI-!yJ2!s25!s/+4!wn'c!s,%d!xH1!s$,S1e!{>'9Q1e!{>$Q1:e!w?%g03@QS1fO5Q!tj&f1!td4!z75!s5+dO1S1g!tH;h!tH-h!tH+S1if0Q1fO5O3Q!vC$[:S1j!xxB2ra!vU'p,3ROMf0!x2%;S1k!sm%\JS1l!sU'dsO2S1m!s@%]\S1n!t%-!y-&S1oQ1`!#3#'f1Q!~O&!y7-1S1pO3!xa$?O1S1qQ10g023mS1rg03OPS1sf0g03^oS1tO2g02m[S1uO3S1v!t%,3f1O2S1w!#46,!s8%xO3S1y!yT%i201rpB1120S1zO2!s$'i212m1pB0121O2i221R!s3$2O2!zU$!z^+_!s%$`Q!z1$Q!z+:eQ1AO3!w5%!wM$S1{!xl5h!sL$S1|!wr/Q!w1$Q!vu$Q!v[5!#6V$H!s`&}O2Q!vZ%!uA-!u;'S1~!u9%!u7@!tf-!xp$!tZ1!tH4D!tH%20!#7\%!#8P%S21!sV$q!sY$rQ!ww%4\CS!v`%uO3S23Q!wL'!wG%!yO$1RUS24!#4a-f0!y]%!z[&g04]US25!yD'9!t7$T!#4<6Q!sL,3S26!sO$!zl%!s@-2S27!zq%h=S28g03oH!{y3dsO4S29!x/%f0!v'&:g03iJS2:!u[$^!sD+1g02M[S2;Q1]O1S2<O3O1S2=Q!sP'f2f1O1Q!s?%!zF'31x!u}$3!|z'O1!x2,S2>!zV'42m'!x6$4!xI&2S2?O2S2@f0!xB$~!xEA2Q!yw?!}i32O4S2A!xj02Q!y~-qQ!}%/4!|o$2BQ1xO3!xI/!zL3Q!t|%!tp94!tpP4O4S2C!tp04!tp=6!tp%D!tp>!tb85Q1|f1!tb/!#6<T!#='%;!uC>5O4S2E!uC05!uC=7!uC%F!uC<!w,&!uC37Q1|f3!uCa4!uCE8O4S2G!uC08!uC=:!uC%H!uC=!twY5!twE9O4S2I!tw09!tw=;!tw%J!tw:!w:&!twU7!twE<O4S2K!tw0<!tw=>!tw%L!tw;!t6==O4S2M!t60=!t6=?!t6%N!t68!v,&!t69@O4S2O!t60@!t6=B!t6%P!t69!t-7AO4S2Q!t-0A!t-=C!t-%R!t-6!u<&!t-3CO4!t'0D!t'=F!t'%S!t'7!si/E!si=G!si%T!si4!tl&!sN+!si=J!si%U!si4g04_4g01`KS2VQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%\g01`j!#N28!s$~!s$~!s$~!s$~!s$~!s$TS2WfIfE!#;w%fOf9f5f1fNQ1Ag01fog00PoS2Xg01jnS2Yg01kNS2ZO1g01l:Q!s0%2IeQ2Xf1O2g01m8Q2X!s<$JCg01n:S2[!s8&1neS2\g01oDS2]Q2]g01odS2^g01mVS2_Q!sQ&Q2\Q!sG$Q2^g020DS2`Q2Xg020oS2aQ2XQ1ZO2g02M4S2bg02LQ!s;$4O2S2cO4g0229S2dO7Q2;Q2]O1Q!t+9Q!t#'Kn!s-&KS2eQ2XQ!s+&!t;%@!#W_&8!vV'fO2!sC-!#`-'2gO2O3!s@-4O1!s8%cO3Q2b!sZ1!s%%7O1S2hO1S2i!sj%jO2O4Q2dO7O8g022Y!u0,^!ul$3;f0f2g01jTS2kQ1rg024MS2lO2S2mQ10!s9&mf0f2O2Q2lO3dg025Y!vY%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#VN$8!so$YQ1Zf0O2Q1Yg00n\S2ng00<cS2oQ2oQ2fQ2gO2!u~,f1O2Q2jO2!#=L,8f0!#Y,+fOO2i297__arith!tG$9i2:;liafast_de!tk%:Q1YQ2nQ1X!#_{01iRQ2WO1O2eO;!#X3EfKQ1ifGQ!#]aG!#_2-!s+%gO1S2p!|h9q!#]\+2q!#]\+2r!#O}0!#]WUg04`SQ2!un%!#V2+O3S2sO;S2t!t#$!#U{&sO2S2u!s9$!#V_9sO3S2v!sH$o!#X=3b7S2wO!#X=&x!#Be&wQ1;fM!#Bh$yO3S2z!xB-3O!#S10!#U<'O!#\gFfLQ1|fH!wZ9!vu$O3S2{!ve&S2|!vh%!um%!u`%!uD/!u&2N!u&%}O3S2~!u&GQ!#W;'!u#<NQ1|fJ!u#%!t]RP!t]$30O3S31!t]A!tO>OQ1|fK!vP12Q!vB+!t`;2A!t`02BQ1;fQ!t`%2O3S33!t`?!#XN5!tI&QQ1|fM!t]14!t]FC!t]1DQ1;fS!t]%4O3S35!t]9!tO5RQ1|fN!tO15Q2{!#XLcQ2!#R;%!u-0E!u-1FQ1;fT!u-%6O3S37!u-7!#W~/!tr&TQ1|fP!u-17Q2{!#X7c!u-9G!u-1HQ1;fW!u-%8O3S39!u-8!tQY5!tQ9I!tQ1JQ1;fX!tQ%:O3S3;!tQ5!#WC\!tQ9K!tQ1LQ1;f[!tQ%<O3S3=!tQ6!sj3M!sj1NQ1;f\!sj%>O3S3?!sj3!u;%!sj0O!sj1PQ1;f_!sj%@O3S3A!sj4!sb,Q!sb1RQ1;f`!sb%BO!}|2!tI&!#4B$!#Ud2DO4!sq1SQ1;fc!sq%C!sq4!si7E!si3TQ1;fd!si%D!si1!#W:9G!si3UQ1;fg!si%E!si1g04cWfIfEQ2sf=f5f9f1O7!#>:H2r!#>:D!#vF1!s2$!#>293F!#>2+3F!#>2+3G!#>2fe6Q2sO1S3HO;S3!#`y$!#=F4fZS3J!#=F&3KQ!#=//!#^t%!#='X2{!#=':!un$O3S3L!#='&3M!ua%!tu/3KQ!#<`/!t[8!#<\G2{!#<\&!t6:!#<9/!t62!#<5?2{!#<54!uL+!t9/!#<%$3KQ33!t9;!#;f>2{!#;f4!t69C!t6'5!t65!t$5RQ2{!#;?43L!#;?d3H!#69%E!t_'7!t_3!#:p82{!#:p43L!#:pd!t_+G!t_'9!t_4!#:IZ!t&+I!t&';!t&1!#9z]!t&+K!t&'=!t&2!#9G'3KQ!#90/0!#6,9?!#6,$3KQ!#8s/0f1Q!#g`1B!$44,6O1S3N!}p&OO!$3x-!sZ2!td%FQ2n!tC$!#M/0c!#5W'2O1S3P!sd4!$5N/G!#6#$Q!tE&R!t#&op,1S!$-P3!$+j-!s8%>O1S3SO1S3T!#7$5!tO$U!tO>=!tO+V!tO&W!tO%!#M[+1S3X!u9@3S!sL%Y!sh&Z!u9&gO1S3[!sa=3TO1S3\!s\&]!tF&DO1S3^!t?>MO1S3_!s\&`!s\&!uA%3Q2h!ur'S3a!unAL!sL%b!sp&c!w?'!uq,g02Fc!s|$i!vl,dO3!x:<=Q1KO1S3e!t%%f!t%&g!ts,!#Xc$3hO!#H|,!#30,!s~'DQ!z>?E!z>%!yp4EQ3RO2S3iQ!xb4EQ3WO2S3jQ!x;4EQ3ZO2S3kQ!ws4EQ3]O2S3lQ!wX4EQ3`O2S3mQ!w-4EQ3cO2S3nQ!vK1EQ3gO2S3oQ!uv6!sg/F!uV:F!uV$!uS5F!uS$!uP5F!uP$!uM5F!uM$!uJ5F!uJ$!uG5F!uG$!uD2F!uD$!uA4!x72H!uA:I!wq&p!uD5I!wq&q!uG5I!wq&r!uJ5I!wq&s!uM5I!wq&t!uP5I!wq&u!uS2I!wq&v!uV4g04h7fJfFQ3Hf>f1O5!#Ab,!#D~43G!#D~20!$3G$G!#;4-!tE'0Q1EO!$39/!sE3!$Es-!s@1!}>$3N!$Dj+3N!$Dj$3wO2!$EL-3wO2!se:!~x&5O1S3xO1S3y!su-y!su&z!su2z!su@3Q3x!~R%{!sr-{!sr&|!sr2|!tiB!sr'}!sr-}!sr&~!sr2~!sr<3Q!se-Q!se%40!se140!se=V!se-V!se&1!se21!se=Y!se-Y!se&2!se22!se=\!se-\!se&3!se23!se=_!se-_!se&4!se24!se=b!se-b!se&5!se25!se=f!se-f!se&6!se26!xsC!#9U$47!sr,47!sr&8!sr28!sr%!#M%1iUS49O!#M%%4:!t7,2f1O2S4;Q2y!$5_:!s$7!#MM5!#MD43L!#MD2!~i&H!~i92!$>|24<!v3<4O1!#<Z$4=!#3#'S4>!sV2!#<B$!|1-OO2S4?O3S4@!wu9y!s|&A!vu2AO2S4BO3S4C!s_9{!s_&D!s_2DO2S4EO3S4F!s_9}!s_&G!s_2GO2S4HO3S4I!uL3R!uL2RO2S4JO3S4K!sQ3W!sQ2WO2S4LO3S4M!sQ3Z!sQ2ZO2S4NO3S4O!sQ3]!sQ2]O2S4PO3S4Q!sQ3`!sQ2`O2S4RO3S4S!sQ3c!sQ2cO2S4TO3S4U!sQ3g!sQ2gO2S4VO3S4W!w+8!|I$O3S4X!w+2XO2S4YO3S4ZQ1qQ!|%+4;Q2}!{xU!#Tj+!#Ta43L!#Ta&!{u2J!{u-!{Y%!{/%!zb%!z/%!yT%!xy%!xT%!x/%!wb%!w=%!vp%!vK%!u~%!uK530!uKO!u=5OQ3L!#Uv2!$J@%K!u=-!$In%!wM'1Q!}]-!s@2!}Z$4?!s>4!}9$4B!s>5DO2Q4E!s>5GO2Q4H!t-5RO2Q4J!s>5WO2Q4L!s>5ZO2Q4N!s>5]O2Q4P!s>5`O2Q4R!s>5cO2Q4T!s>5gO2Q4V!u65XO2Q4Y!#7c$!#7I+wQ32!wyM!#V~6QQ3L!#Ya23!wy%M!#7/64!#7/3!sE2!x:;4!x::4!x::4!x::4!x::4!x::4!x::4!x::4!x::4!x::4!x::4!x::4!x::2DQ36!x:N!sz/5!w[A5!w[<5!w[:5!w[:5!w[:5!w[:5!w[:5!w[:5!w[:5!w[:5!w[:5!w[:5!w[:5!w[;FQ1;fUf1O!|uL!#OX17!waA8!wa<8!wa:8!wa:8!wa:8!wa:8!wa:8!wa:8!wa:8!wa:8!wa:8!wa:8!wa:8!wa;HQ3:!w[L!sx/9!w:<9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w:;JQ1;fY!{uM!{s2;!w@<<!w@:<!w@:<!w@:<!w@:<!w@:<!w@:<!w@:<!w@:<!w@:<!w@:<!w@:<!w@;LQ3>!w:J!sv/=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv;NQ1;f]!{8K!{62?!v|:@!v|:@!v|:@!v|:@!v|:@!v|:@!v|:@!v|:@!v|:@!v|:@!v|:@!v|;PQ!$&=1!vv;!st/A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\;RQ1;fa!zZI!zX2C!vb:D!vb:D!vb:D!vb:D!vb:D!vb:D!vb:D!vb:D!vb:D!vb:D!vb;SQ!$/y1!v\9!sr/E!vB:E!vB73i!v;23j!v423k!v,23l!u~23m!uw23n!up23o!ui5E!ui;TQ1;fe!yMG!yK2G!uo:H!y3:H!y3:H!y3:H!y3:H!y3:H!y3:H!y3:H!y3:H!vH;UQ1;fh!vHH!sv/I!xw8p!xw3q!xw3r!xw3s!xw3t!xw3u!xw3v!uU5I!#Ut:;fKf!#kO$fi!u[E!x{2K!xc:L!xc:L!xc:L!xc:L!xc:L!xc:L!xc:L!xc:L!xc;}Q1;fl!v-F!st/M!ul:M!ul:M!ul:M!ul:M!ul:M!ul:M!ul:M!xz=O!xz'm!urC!xx2O!ur:P!ur:P!ur:P!ur:P!ur:P!ur:P!ur:P!ur=R!ur'p!#o8$[!uu@!s{/Q!u[:Q!u[:Q!u[:Q!u[:Q!u[:Q!u[:Q!u[:34Q1;fq!xIA!xG2S!uR:T!uR:T!uR:T!uR:T!uR:T!uR:T!x/=V!x/'t!uXB!sv/U!u>:U!u>:U!u>:U!u>:U!u>:U!wj;8Q1;fu!u8?!wh2W!u8:X!u8:X!u8:X!u8:X!u8:X!wP=Z!wP'x!u>@!st/Y!t|:Y!t|:Y!t|:Y!t|:Y!w6;<Q1;fy!~Q%\!ty9!w72[!ty:\!ty:\!ty:\!ty:\!vw=^!vw'|!vw=!sr0]!tb:]!tb:]!tb:]!v];@Q1;f}!v]%]!t_7!v[2_!t_:`!t_:`!t_:`!vC=b!vC&p+01A!vF;!ss0a!tK:a!tK:a!v+;C!tE&!%,8$4^!tH5!v,2c!tH:d!tH:d!um=f!um-E!um9!sq0e!t1:e!uS;E!t'&!%,X$4_!t-3!uQ2g!t-:h!u9=j!u9-I!u97!so0i!so=k!so-!%-%$4`!sr1!t{2k!sr=n!sr-M!tc5g03bSS4aQ1\Q2?fmQ4a!$R93!%;8+n!#v5$!%FJ7n!#lu8qQ2!$;m&4[!%1%5!%Bo%!$RN$p+01Hg02_OS4b!tM5m!$L}$+01!$/h$S4c!tS2m!$/k5d!tV31;fo!v4%!t\2S4eQ1`Q!%G^0!t=$!$MD$!$NX%Q!%G\1!%G9$27!s+$8Q!%F_&!s_$!tn&:Q!%F6,!xE'!%F90!tQ$!%F4%!sa%1O2O2S4f!v@%S4gO2S4hO2g04k4S4i!v<1p+02FQ1|p+02B!v=&jQ4cp+02>Q!sT%4j!sT-1iQ2{p+01e!sT&k!sT%1a!sT'k!sT/LQ3L!wA,!sQ&DfiO6O6O6Q4bQ4dQ4hfe!s1$eQ4g!w;'sf1Q!$6<$rQ2kQ1r!$x?$!$6^&2!sC$!%J,$r!s=,4!s=-!w}'sf5O2S4l!$-A,f5O2O3i2;1E!v`$;f1!sj,3!sj$S4mQ2lO3g04lA!s~$f0!s4$mfS4nQ1q!t:%3g02HmS4o!sf$qQ4=f5O3Q!sH%5g02?9S4p!uK$0Q!s/%3O!s/&4A!s/'D!s/'G!sJ'R!s/'W!s/'Z!s/']!s/'`!s/'c!s/'g!sn'XQ2YQ1qO1S4qO3S4rO3S4sO3S4tO3S4uO3S4vO3S4wO3S4xO3S4yO3S4zO3S4{O3S4|O3S4}O3S4~!vk/tf!$<60f6O2S50O3!#3`%!ux$6!vG$79S51!s8%Q!|X2w!|X+i2<2H!%U[$<!~,$0!wO+Q4=Q!%Qh'g02HOS52Q1:!~-$!so$0Q1:f0!$3a/=O2S53O3i2=1b!sw$=g04n=S54Q1:Q53!~l'2XO4Q1;fv!sZ$fjO6!sT$<f7f0f6O7i2>1H!s9$>f0O1!x@&6Q!v,$!x]+20f7!x]+7Q4}!vJ/vf!$>f0f8O2!vG-20f8O3Q!vB%20!vB04\!#3n&!v6620!v6,Q!v1$!#4j+!v6:20O2S55O3!v1%Q!v+&5!s_,p+02Y!v1%x!sU$fp!v1+9f0f8O7!v+48!ug%!v++3Of9!v++9Q4|!v+/xf:!v+1:!v+03Of:!v++3O!yH3{!#6z-!v263O!v2,fj!u-&;f0f:!u-6:!ti%!}k,Af;!u-+;Q4{!u-/zf<!u-1<!u-04Af<!u-+4A!x41]!u$>4A!u$-h!u$&=f0f<!u$6<!tc%!u$,Df=!u$+=Q4z!u$/|f>!u$1>!u$1Df>!u$,D!w02p+01@!w3B4D!u1-f!u1&?f0f>!u16>!tl%!u1,Gf?!u1+?Q4y!u1/~f@!u11@!u11Gf@!u1,G!w31^!u$?G!u$-d!u$&Af0f@!u$6@!tc%!{=,RfA!u$+AQ4xO!vM1AfB!u'1B!{@1RfB!{@,R!w66D!{CCR!u4-!#5+$<fCf0fB!u46B!to%!u4,WfC!u4+CQ4w!u42Cf!$Gd0fD!u41WfD!u4,W!w91_!u'?W!u'-`!u'&Ef0fD!u'6D!tf%!u',ZfE!u'+EQ4v!u'2EfF!u'1F!u'1ZfF!u',Z!w96H!w9CZ!u4-^!u4&Gf0fF!u46F!to%!u4,]fG!u4+GQ4u!u42GfH!u41H!u41]fH!u4,]!w91`!u'?]!u'-\!u'&If0fH!u'6H!tf%!u',`fI!u'+IQ4t!u'2IfJ!u'1J!u'1`fJ!u',`!w96L!w9C`!u4-Z!u4&Kf0fJ!u46J!to%!u4,cfK!u4+KQ4s!u42KfL!u41L!u41cfL!u4,c!u46N!u4Cc!u4-X!u4&Mf0fL!u46L!to%!u4,gfM!u4+MQ4r!u42MfN!u41N!u41gfN!u4,g!u46P!u4Cg!u4-V!u4&Of0fN!u46N!to%!#7x+XfO!u4+OQ4q!u42OfP!u41P!#7{0XfP!#7{+X!u46R!#:-BX!u4-T!u4&Qf0fP!u46P!to$g04P`!t30Qf!$U80fR!tt%n010!s#%!sq,n20!s<'2110!s3&!sF?1!sF31!sF~!sF~!sF~!sF~!sF'212;!sL$;!yS&4m!#J|%4nYf4Q22Q49f3f0O5!yt+f4g02>\!zU$2Q49O3S56O!#HL0!zd&5O2S57!s8$0!#HQ$50!#HA&S58!sT0o!sT%9Q!s>12Lf5O2Q58p+023f5g04VaS5:f5Q1tQ56Q2mf0O!sI$9p+01Vf5Q!sD$2w!sD/O6Q57p+01A!sF'3J!sF24lf6f5f1O2O6i2?4Hbig!v@$?!v@%n0112=00020101f0O1!v^'212=!sJ$!}?+!#XME3HO9!%x9$n7S5;!%#+&!%$7,+01HO4!%z#$TnS5<!s8$!$~;+SO2S5=Q1SO3Q1`Q!sF&p,1Sg00=@S5>!s?0g00@6S5?p,1pO1g00ADS5@Q1D!$|c,2S5A!s[3DNS5B!s[%Q!sD5FgS5C!sD'!st%V!st-D!sV3JeS5E!tQ+L1S5FO3Q!#Z=&O!#i6,!v`5I!#\/ZIO!#\/9K!#\/CI!%{@-p+01@!tg6J!xI8Q!xD;K!%kp$!v3%KQ!x24Kp,1SQ!x,1KQ!x$'!wK2KQ!wd:KQ!w_,D!s?2!wH&Q!wC$!vN5K!vN;M!vNDK!vN/!x=/!v';L!v'/L!v'5L!v'6L!v';L!v';L!v';L!v'DL!v';N!v'DL!v'5Q!{@8M!{@[M!tk;O!tkDM!tk/f0!wg<N!wg/O!wg5O!wg6O!wg;O!wg;O!wg;O!wgDO!uz;Q!uzDO!wg9!tH%P!ub5P!ub6P!ub;P!ub;P!ub;P!ubDP!ub;R!ubDP!ub3Q!zI8Q!zI[Q!ti;S!tiDQ!zI3!v+$R!wF5S!wF6S!wF;S!wF;S!wF;S!wFDS!u[;U!u[DS!wF7!tF%T!uM6T!uM;T!uM;T!uM;T!uMDT!uM;V!uMDT!uM1Q!yk8U!yk[U!tg;W!tgDU!yk8V!w16W!w1;W!w1;W!w1;W!w1DW!uH;Y!uHDW!w15!tD%X!u7;X!u7;X!u7;X!u7DX!u7;Z!u7DX!u7/Q!y@8Y!y@[Y!te;[!teDY!y@8Z!vs;[!vs;[!vs;[!vsD[!u4;]!u4D[!vs3!tB%\!tt;\!tt;\!ttD\!tt;^!ttD\!tt,!xg9]!xg[]!tc;_!tcD]!xg8^!vX;_!vX;_!vXD_!ts;a!tsD_!vX1!t@%`!tY;`!tYD`!tY;b!tYD`!tY'!x19a!x1[a!ta;c!taDa!x18b!v=;c!v=Dc!tZ;e!tZDc!v=/!t>%d!t>Dd!t>;f!t>Dd!t>%!wS9e!wS[e!t_;g!t_De!wS8f!uzDg!tA;i!tADg!uz-!s{1h!s{;j!s{DhO1!vu;i!vu[i!t];k!t]Di!vu2!t$2j!t$;m!t$Dk!u_'!sc5n!scDlO1!vB9m!vB[m!u@;o!t[Dm!vB2!sj420!sjDoO1Q4b!uG52!&ZS0Q3HO9S5!&Os$!&&i83HO3S5H!sH$!&'F%3HO2S5I!ul520O3S5J!uo822!u':S5K!u-+20O1O2S5LO2S5MO2S5NO2S5OfUQ4bQ5HQ5Ng050@Q2sp+02=O2!s>$IQ5Mg051jS5Pg01IiS5Q!%nW$5Rg00g>!s3&SO2S5TQ1r!s%$`Q10Q2Xg00OWS5U!s1%dAS5V!sU&WO2S5XQ5AO3S5Y!sW+Q!sR'j?S5Z!sR$O2!&-r/5[!sS4121S5\!sS+V!sS-]!sS%g03lcS5^g00QMS5_g00RlS5`!sZ%1Q5_Q5`!s]'1S5aO3S5b!u=-1OiS5c!sU$Q5c!t/-d!t\,1U!sF%!t|0e!sC'!uo%!tl1fO2S5gO2S5hO2S5iO2S5jO2S5kO2S5l!u_2Q5VQ1rg052GS5mf1Q1rQ5mQ5PQ5RQ2og01<R!t3&W!v'&S5nO2S5og053mS5pg055RS5qQ2sg0573S5r!t#$WQ5ng058LS5sQ1!s:%Pg059cS5tQ2nQ5SQ!sq%uO2Q5tQ5u!#r>'20001S5vO1S5wQ1ZO5S5xO2Q2oQ5nQ5vO2O2S5y!t|2!sB$tO2S5zO2S5{Q5pQ!tf$Q!ta,RQ!t\-!tT'RO2S5|!s4$z!s4&}O2Q5|Q5}!tb-101S5~O1S60!tb%61O2S6!te%QQ62O1Q5~!tj$63Q2s!sa264!s735!sK66!z/$!#D+&!wq0ZQ!sD&!x|-!sK4\!sK+V!sK35^!zS%!sH%1Q5a!sf0c!s>$!zI/!zF0!sC$!tH0!zC'!s@%!t=,!#5d+O2i2@3HK2pB112@f0Q5o!~,&!zI:Q!zD$5yQ!vL57!v8@7!v8G7!v8D7!v8:7!v8?7!v8<7!v8=!v1,2!t3$X!s+$!v4,f!#Iz%5k!sR'i2A1zpB012AS68Q5lg05;BS69Q5YQ5kQ5l!s/&69Q5[Q5j!s8$!s/$69Q5]Q5i!s8$!s/$69Q5bQ5h!s8$!s/$69Q5dQ5g!s8$!s/$69Q5eQ5f!s8$!s/$4b!t1%f;!s1$[Q5jf9!s1$]Q5if7!s1$bQ5hf5!s1$dQ5gf3!s1$eQ5ff1f0O4!s$,i2B2H8!uI$Bi2C2H!$@5$Cf0O5i2D2H!#~r$Di2E2H5!s2$Ef0O!s0%Ci2F2H4!s2$F!s<+Ei2G2H!#yw$G!s<+Fi2H2H!#xN$H!s<+G!s+$>!s6+@S6:!yD'xO2g05;_S6;!s6$WQ5nQ!#4;%O6!z}95y!za?!sD&!zaA!sK'!za=!sH$!za65y!za>!sC$!za8!s@%!za?eQ5{!}kG!#5J7<!}k@<!}kG<!}kD<!}k:<!}k?<!}k<<!}kO68Q!yK+61O2Q!yF,RQ!#8w%!yF;63!v<@3!v<G3!v<D3!v<:3!v<?3!v<<3!yFE6:!$$@%1!xu%!$$6$!s:7!sQ:!z#>Q5TQ!#<#7=!vj@=!vjG=!vjD=!vj:=!vj?=!vj<=!vjE2uQ5I!s3&p+02A!#JH$5JQ5L!#6c%!#H^0!#6b0Q1`Q5GQ5OO2!$]r8!#K$2!#MI:5M!tf%ei2I5Hrom!#6K$Ii2J4Hgr!s4%J!tK$2n21!wc%1012!wl&!#6i$i2K4Hag!sT%K!sT'!$2@%!sT6L3_!#8F%L!sSEM3_!#8]%M!sSEN3_!#8^%N!sSEO3_H!$c%$O!sSEP3_H!&WI$P!sSEQ3_!#:K%Q!sSER2_!$Wn$R!sRES3Hz!uV%S!w[+!sS4!#<x-T4Hfr!v]%Ti2U3C2!#<k$U!xBEV3C2!#=P$V!t:=!sS'W3C2!xA%W!sSEX3C2!tb%X!sSEY3C2!ui%Y!sSEZ3C2!xA%Z!sSE[3C2!xA%[!sSE\3C2!s3%\!sSE]3C19!s3$]!sSE^3C1!#Ad$^!sSE_2C!t#%_!yCE`2C!s~%`!sREa2C!v%%a!sREb2C!w&%b!sREc4Hms!xZ%c!uTEd2R!sR%d!t$7123000i2e1epB212e!sQ$Qi2f2B!t_%f!t_C!s+$!|v@2!tW$g4Hf!#5T%gi2h3HL!s3%h!sa+!|E<i4HRI!sT%i!uh+!sT<j4Hms!sT%j!v>Ek2!#7G%k!v>=!sR'l2R!sR%l!sR?212ei2m4Hfr!va%mi2n3HL!s3%n!ueEo3HW!sS%o!udC!s+$@!u\Ep4HRI!sz%p!sTEq4Hms!sT%q!sTEr2m!sR%r!v`Es2R!sR%s!v`Et4Hfr!|P%ti2u3A1!sm%u!v`Ev3HL!s`%v!z}Ci2w3HK!sS%w!sSEx4HRI!sT%x!sTEy4Hms!sT%y!vgC!s+$1!vaEz2R!sx%z!vaE{5Vlook!s5${i2|5H!s5+|i2}2HW!s2$}i2~3H!v}&~i302!#=[$30i312!#=:$31o").
Qed.

End Walk.
End FXG.
