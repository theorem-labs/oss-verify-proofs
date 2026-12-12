                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_1 DeflSlow6u_2 DeflSlow6u_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import L1SymSplitE1.   (*      split:       's helper                            , placed in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6u_4 () := KReplay.lz_vm "#&'UC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!sue!t|$BlkApi6u=DSLOW_FRAME6u!t'r:!t''!t$lSlow6u_15HREGSC9!s{Z3D6S@!sv+_2_free3PLR!yK25Logic3and!yf4!sA%2eq00C8!y^[PropExec4getrK!{:D!|O>1Z!|H/!tp-4True01!vI\2E1:SymEx2Expr2zwC!|Dx?ds_match_length!t4y>ds_prev!t3'56Stdlib6ZArith6BinInt1Z2le!w1@1!tmy;ds_strstart!tj<3mul!tMy9ds_w_size!t-y=!wD'!xW$!wC>!us>po!z?z<ds_lookahead!tN=ad!sC>sub!y/~ym_next!|$}lit_buf!xo}:!u=&endI!|m?0!tMl6ZIface7arr_get!#4j|dyn_ltree_fc!t4~yn_d!t4'!#;Ci5_free7sdist_D!#;+9x00I!#;+Z6CatSim6msteps!#AGf6Segs6u8s6u_segs!#<oemkst!tgl7s6u_rom!wir!wh$st!s|q3ILS!#GQ;4bool00!#>{^9!#>{$Tac6reg_inK!t;<list!#@T3!sF31K!t{A2!t{_7BitsLib2BR!x{e!#I,,Fd!supRZ!#>?}ind!#<Rz7!#>?%!t+}head!t+}strm!#?d|hash!#B\$!{$f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#S[7notK!#ZAB2!vDf5cell!xyi8p!#5u%!u/<3na!#:a>!sE$1!#F\wlen!uZh6p!#7I$!srjhea!z_aZ!#43&z!#43q6p!#7v$!tkg9zsl_inpu!#Dre<D!#_$-zsl_outA!#_$f!#?$+6RZmisc!syo3CST!usr5rod!unq3GDo!#4<75proj1!t9e:TreesRod6uAtrees_rod_clear!#e4s;got6u!t'%!uK=2!#3tr3arr!#A;x8cs!|S&!#YX:6of_natC!#9-;!#as~:cs_out_!#F?{<cs_avai!~P$!x@86eq_in!#Jko<region_facts!#5cg6zp!#EQc!sr'5zp_i!#:w`!}H'@!#Ad$!}G$apart!~Lp3!#oJg!sw-9trod_ok6uI!#lE<0I4!|8&9micromega:ZM!s1';!|M%!tY$!#ug=!#S_$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKi!#as-!u@3uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Y9=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#tO72eq!#ZsC1!t:A=!t:0C!zh<4find!v^E!w%F7!#dV8or!#^k`!#4['5tr_lo!sqlhi!sqh8tr_sdes!#hJk1_free6wf_lbs!#4-?3!sD@!|mF5!u&k!#~k$4hide!syq6hidden!#=sn9dsh_flush!s|o8!#<8%i!|x6;ZifyClasses;rew_iff_rev!#@]2Peano2lt!siB5mkrelI!#SV?0!#D]24Znat5Nat2Z6inj_lt!#6YH5!#E-;3fs!#Bo,5Lists7ListDef3nth!#:/<prod!~r^!y?+!#Ik%!#ky$ZRFK!t@A1!uA=sndC!$,@?;bv_unsigned!#Kyq6zrh_S8!#IV<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!~6<4lxor!$5h?3!#?9twsz!u\e4DS6u<ds6u_sym_buf!#B$^!#ha%4cell!tjj=!tj+!$2;_!ug;e!#Vlf!sz$?!sz$!$7f,!uvp!$;<&!s{i>!s{$!$7u+!s|i@!ux,!#]>$!#?}H1!#[Q78!#[Q$_!#_ry!$4B0dl!t4~!$4B'!t4{=ds_bl_!$6\~!t20!u>{;!t2%coun!$:$y!$%y%p!t+y8ds_dep!{^8!#Nl14!#9A;9mod_smal!w'm!#iO%5wrap8!#8,^9BitsModel:!sr$_mod'!u@<=mod_pos_b!#Xj;3and01!$D_<div!sC<7div_pos!sG<Bdiv_lt_upper!tS%!#<s_A!#<s+5b!$9h$t!$>S$!vr_!$PK,6szwr!z[n!#W~$TabA!#75$_code!v#&!#3'x!t6/a!u>u?!w5$!u<~!u<$;!t4,a!#;`d<!yL+u_3:!yG%lo_u!~<s6wrap16!s}x32!u~yhi_u!#S2<shiftr!|jj<!|j%!#6X$K!#eD?!#ml/2!#@RC5Psatz06!sOK5!sOK7!sOK2!uFN!#b$E6!#76<opp!#jzE6!yDe!#_s,apart_ij!xw`FillWinMem5!#ur$!#]Go:zr_!#y]$s!#zu;sym!vv=ltb!{n=ltb_g!$_V,!#`,06Forall02I!#Nv^!|7%8sidecond!#lT`!st+c_deno!#{p_!$M5+3mkE!#a+<app!t5i6NoVa!$;V]!#T]73dfF!u|jF0'K!xXo5K!#6_h4e!#wA$!sto3!u`p1K!$wt?5Instr;branch_!v:&!sXS1!uvp8!stp=!stp1!wbp!xXg6!#7%$!wJr;!stp9!stp>!z^T6!tNp<!stp:!$c,d3rdn!$MKC1!%'\:?!s<26BvBase=bytes_le_to_Z!#dMe<cell_read_at!#CBM3!#Rj<add_0_!#GSj2ed!#CmE!$+R85False!#zS4!#@^0!#zQE!#F[%4!#F/=3Pol!$}Q`!$;D+!#Qq-r!$NSb!s|'>tr_!t#-!#B3bAux=lxor_m1_mod64!sw_7TreeMem8pb!ug$4!uhi!#SC+!vdl<tr_!s}+!#G-B1!#F8e9scs!#F9n=!tj%_o!$+Y$!szh7pins_okI!#7%n0!#3Gjv!u\j8vb_goal!$d6l;LmatchModel8wb_range!t+yp!t+'!vsi3vf1!vtjf!vt'!zIirg!su$!#Q8e!#CJ&!#Q6f7flat_ok!sqf6sok_ok!$6G=9is_nonneg!$7X59SatDivModCZ_div!sP&!sWJmod!sW2!#<I:>pow_pos!sNC:pow!tK+!#ABH>Riscv!sE+8store!v{b!yX,>symex_!s{'I!$;S8e!$:iEe!$;wA7!$<b%!sMB9and_morph!#z;8!$=L$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$>JDapp!#BV<to!$[b$!u$Aeq!v=$!#3nh!~w&!#3ni;!y<&!#li_!#h_714dsCu!#Q:e9sym!%K_%1!#5efsentry00K!srm!#R}p4I!vSp!#8Ff3run!z/j!vP$!ti%!%<?=N00!$D`@5bv_eq!#:qfregs!#:qj_reg!#>@jchang!$|Y`!st-sr_pi!%$,`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Kkd!vF+_log!#Yw[7CatExec6wbytes!#YWRZ_to_le_!sc&!#<_59eq_rect_r!|xA4BvWf!#IDw2pb!w-\!#m&75dfF_2!szv3!#v}n>DI_st!%M3~ate<set!$C%m!#y3,!u4%p!%PEy?set!%1?/!$&[q7arr_se!%QI}!u3/!zHqmm8_8!x:vfcK!v+x7tree_id!%3Em!%;y+4toff!s~v5t!%@^_!$P%8addm16!s{q8sx!s}&!x'x;set!$F>~!y5'!z;~!z;%2!|@o?!|@%!$Ned!u2@=set!$Oqn!u6,A!#7d%!%gw,!#7m}!$Q,-!#?h52ex01!uTo7DI_eqs!%:pj!$;a&9!%Wl%6u!vKy@set!%^f0!t5~!%a'-!#4>i!%Z4$5sdis!#<Fy6d!#rK$!#\#7f_equal2!#ZE;?!$@E$_!$Kd$w!$Apr<!y5+_eq!t&q19HREGS_via!$Z0;tra!#O>g6s!%h>$3!#J'$7tactics<!v}&_hel!$7vi:!%_<$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSLOW_FRAME6u DSLOW_FR6u.
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DSLOW_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).

Let HL : ZRH6u DSLOW_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflSlow6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflSlow6u_1.HREGS_via S flush sp).
Local Abbreviation LOC := (DeflSlow6u_1.LOC sp).
Local Abbreviation LOC_DI := (DeflSlow6u_1.LOC_DI ROM mem S p zp ds flush ra sp HH).
Local Abbreviation avail0_st := DeflSlow6_3_free.avail0_st.
Local Abbreviation avail0_blk := (DeflSlow6u_1.avail0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation head_pc := DeflSlow6u_1.head_pc.
Local Abbreviation head_blk := (DeflSlow6u_1.head_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation fillr_pc := (DeflSlow6u_1.fillr_pc flush).
Local Abbreviation fillr_blk := (DeflSlow6u_1.fillr_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ret0_blk := (DeflSlow6u_1.ret0_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ltail_st := DeflSlow6_2_free.ltail_st.
Local Abbreviation ltail_blk := (DeflSlow6u_1.ltail_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation avail_pc := DeflSlow6_6_free.avail_pc.
Local Abbreviation avo_blk := (DeflSlow6u_1.avo_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ins_str := DeflSlow6_2_free.ins_str.
Local Abbreviation prev_st := DeflSlow6_2_free.prev_st.
Local Abbreviation PLR := DeflSlow6_2_free.PLR.
Local Abbreviation lm_filter := DeflSlow6_3_free.lm_filter.
Local Abbreviation dec_cond := DeflSlow6_3_free.dec_cond.
Local Abbreviation ins_blk := (DeflSlow6u_2.ins_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation nil_blk := (DeflSlow6u_2.nil_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation setup_pc := (DeflSlow6u_2.setup_pc ds).
Local Abbreviation setup_blk := (DeflSlow6u_2.setup_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lmret_pc := DeflSlow6u_2.lmret_pc.
Local Abbreviation lmret_blk := (DeflSlow6u_2.lmret_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation lm2_blk := (DeflSlow6u_2.lm2_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dec_pc := DeflSlow6u_2.dec_pc.
Local Abbreviation dec_blk := (DeflSlow6u_2.dec_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation mavail_pc := DeflSlow6u_2.mavail_pc.
Local Abbreviation mavail_blk := (DeflSlow6u_2.mavail_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation dist_blk_near := (DeflSlow6u_3.dist_blk_near ROM mem S p zp ds flush ra sp HH).
Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

(* [comment removed for export] *)
Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

(* [comment removed for export] *)
Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
(*      split (             , G02 with       ; statements unchanged): the far-distance run below (1.4) is opened by       's
   L1SymSplitE1 (l1sx_open, then its cut tactics), and every tagged goal is closed by close1 in goal-range sentences, the
   last range first. close1 tries this text's own closers first, each guarded by the goal's shape (dist_code_read on the
   dist-code read; unhide + lia on the `<=` / `\/` goals), then symex_auto's branches in their order with a text-local
   store closer (sx_store_kw), then side_closer's branches by goal kind, their order kept within each kind. *)
Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    l1sx_open s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* a premise equal to the goal up to syntax only (assumption's conversion checks were the cost on `<=` goals) *)
Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
(* a region's base: its lower bound with numeral offsets stripped (S + 5888 -> S) *)
Local Ltac lo_base lo :=
  lazymatch lo with
  | ?b + ?k => lazymatch isZcst k with true => lo_base b | false => lo end
  | _ => lo
  end.
(* keep_within A: clear every Prop hypothesis that is not a linear relation whose maximal subterms each occur in A, or
   are numerals, or are built by + - * ^ from such *)
Local Ltac kw_z e A :=
  lazymatch A with
  | context [e] => idtac
  | _ => lazymatch e with
         | ?a + ?b => kw_z a A; kw_z b A
         | ?a - ?b => kw_z a A; kw_z b A
         | ?a * ?b => kw_z a A; kw_z b A
         | ?a ^ ?b => kw_z a A; kw_z b A
         | - ?a => kw_z a A
         | _ => lazymatch isZcst e with true => idtac end
         end
  end.
Local Ltac kw_p P A :=
  lazymatch P with
  | ?a /\ ?b => kw_p a A; kw_p b A
  | (?a <= ?b)%Z => kw_z a A; kw_z b A
  | (?a < ?b)%Z => kw_z a A; kw_z b A
  | (?a >= ?b)%Z => kw_z a A; kw_z b A
  | (?a > ?b)%Z => kw_z a A; kw_z b A
  | @eq Z ?a ?b => kw_z a A; kw_z b A
  end.
Local Ltac keep_within A :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac end;
      tryif (kw_p T A) then fail else clear H
  end.
(* symex_store_auto's step (SymEx2Tac) with its writability subgoal in three passes over the candidate region facts W:
   only the stored bytes' range (clear - Hx); then, for a W whose region base occurs in that range, only the facts over
   the range's and the region's atoms (keep_within); then symex_store_auto's own `apply W; lia` *)
Local Ltac sx_store_kw :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    first [ match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; clear - Hx; lia
            end
          | match goal with
            | W : forall y : word, ?lo <= bv_unsigned y < _ -> ?m y <> None |- ?m' x <> None =>
                let b := lo_base lo in let T := type of Hx in
                lazymatch T with context [b] => idtac end;
                apply W; match goal with |- ?G => let A := constr:(T /\ G) in keep_within A end; lia
            end
          | match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
            end ] ].
(* symex_auto's branches (SymEx2Tac) in their order, the store branch = sx_store_kw *)
Local Ltac auto_f :=
  first [ solve [sassum_ce | lazymatch goal with |- _ = _ => reflexivity end]
        | solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia]
        | solve [symex_ret_auto]
        | solve [symex_read_auto]
        | solve [sx_store_kw]
        | solve [symex_sok_auto]
        | solve [lia]
        | solve [split; lia] ].
(* side_closer's branches, one by one *)
Local Ltac s_lia := solve [nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]].
Local Ltac s_getr := solve [match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end].
Local Ltac s_even := solve [apply even_plus_shl1; [assumption | lia | nf; lia]].
Local Ltac s_zcond := solve [nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close].
Local Ltac s_head := solve [nf; head_read].
Local Ltac s_read := solve [nf; symex_read_auto].
Local Ltac s_rod := solve [nf; rod_read].
Local Ltac s_sok := solve [nf; symex_sok_auto].
Local Ltac s_store := solve [nf; symex_store_auto].
Local Ltac s_intros := solve [intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia]].
(* side_closer by goal kind: each kind keeps side_closer's order and drops the branches that cannot close it *)
Local Ltac side_f :=
  lazymatch goal with
  | |- _ \/ _ => solve [sassum_ce]
  | |- ~ _ => first [ solve [sassum_ce] | s_zcond ]
  | |- forall _, _ => first [ solve [sassum_ce] | s_intros ]
  | |- exists _, _ => first [ solve [sassum_ce] | s_head | s_read | s_rod ]
  | |- (_ <= _)%Z => first [ solve [sassum_ce] | s_zcond | s_intros ]
  | |- _ => first [ solve [assumption] | s_lia | s_getr | s_even | s_zcond | s_head | s_read | s_rod | s_sok | s_store
                  | s_intros ]
  end.
(* this text's own closers (they were its sentences after the run) *)
Local Ltac t_dist ED m HRT D :=
  solve [rewrite ED; nf; eapply (dist_code_read R6u s6u_segs m trod_ok6u HRT (256 + D / 2 ^ 7));
         first [reflexivity | cbn [tr_dist_code R6u]; lia]].
Local Ltac t_unh ED A15 RP2 RS2 := solve [rewrite ?ED; first [unhide A15; lia | unhide RP2; lia | unhide RS2; lia]].
(* one tagged goal (L1SymSplitE1's tags: 0 = scs, 3 = fb, 4 = rg): closed, or close1 fails and `try` leaves it as it was *)
Local Ltac close1 ED m HRT D A15 RP2 RS2 :=
  lazymatch goal with
  | |- l1sx_todo 0%nat ?G => change G;
      first [ lazymatch goal with |- exists _, _ => t_dist ED m HRT D end
            | lazymatch goal with |- (_ <= _)%Z => t_unh ED A15 RP2 RS2 | |- _ \/ _ => t_unh ED A15 RP2 RS2 end
            | auto_f
            | side_f ]
  | |- l1sx_todo 3%nat ?G => change G;
      try (intros; symex_cbn; solve [auto | split; auto | lia]);
      first [ lazymatch goal with |- forall _, _ => s_intros end | auto_f | side_f ]
  | |- l1sx_todo 4%nat ?G => change G;
      try (split; [lia|]); try (split; [lia|]);
      first [ lazymatch goal with |- (_ <= 2 ^ 64)%Z => t_unh ED A15 RP2 RS2 end
            | auto_f
            | side_f ]
  end.
(*      (             ): E1's symex_cbn_in (SymEx2Tac) word for word except its last step: the recast of Hms to its
   cbn form is done as       's l1_symex_cbn_in does (                  (1);                     BuildTree6u_10), an
   unchecked T2 = T and eq_rect_r, so the elaborator does not compare the two forms; #[local]: this text only *)
#[local] Ltac SymEx2Tac.symex_cbn_in H ::=
  let T := type of H in
  let T1 := eval cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in T in
  let T2 := eval cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in T1 in
  let E := fresh "__rcE" in
  let H' := fresh "__rc" in
  assert (E : T2 = T) by exact_no_check (@eq_refl Prop T2);
  assert (H' : T2) by exact (@eq_rect_r Prop T (fun P : Prop => P) H T2 E);
  clear E H; rename H' into H;
  rewrite ?Z.add_0_r in H.
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
(* [comment removed for export] *)
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

(* [comment removed for export] *)
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSLOW_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSLOW_FRAME6u, DSLOW_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P19 := fresh "P19" in let P20 := fresh "P20" in
  let P27 := fresh "P27" in let P21 := fresh "P21" in let P18 := fresh "P18" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P24 := fresh "P24" in
  pose proof HRG as (P8 & P2 & P9 & P19 & P20 & P27 & P21 & P18 & P22 & P23 & P25 & P26 & P24).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
(*      (             ): st_peel's f_equal2 chain alone, its leaves left as goals (st_close = cbn; dsred; this; then
   st_leaf on each leaf, which is what st_peel does at each level) *)
Local Ltac st_peel_open :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel_open | idtac]
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].


(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DSLOW_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

Local Abbreviation sdist := DeflSlow6_5_free.sdist.
Local Abbreviation sdist_D := DeflSlow6_5_free.sdist_D.
Local Abbreviation ILS := DeflSlow6_5_free.ILS.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dist_blk_far : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> PLR regs X ->
  3 <= ds_prev_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_prev_match X < 2 ^ 32 ->
  0 <= ds_lookahead X <= 2 * ws -> 3 <= ds_strstart X + ds_lookahead X -> ds_prev_length X - 1 <= ds_lookahead X ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  sdist_D X < 32768 -> 256 <= sdist_D X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0x23c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_slow + 0x3c4)) : word) M s6u_rom)
    /\ DI m1 M (DeflSlow6_5_free.dist_st X)
    /\ HREGS R
    /\ ILS R (ds_strstart X + 1) (ds_strstart X + ds_lookahead X - 3) (ds_prev_length X - 3) (ds_sym_next X + 3) (ds_sym_end X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6u_4 ()) [] "#>b@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&!sX$@O1S1AO1S1BpB1000S1CQ1Cg003nS1Dg005TS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Fg008@S1Gf2f1f0O<g009ZS1H!s]%5flush!sW$f4O4g00:of5f2O2g00<AS1Ig00<\S1J!u$%=6S1Kf6g00>=S1LQ!v2$>`S1M!ux$!vE$NO1g00?>S1OO3S1P!sr$?ZS1Qg00@dS1Rf!vH$O3Q!s}$Q1Kf6Q!ss$Q!sn&2Q11!vn+SO1S1TO1S1UQ!sy%VO2Q!st$BJS1W!st,Ig00CoS1X!sn$!sh,YQ1Wf4O1O2Q1X!s2&!t9'1Q!wc%Z!sQ%[O2O2Q1IQ1Xg00DKS1\g00DiS1]f5!sh+!s2$g00FKS1^!sp'!t;&_g00FhS1`!wR$O1O2S1a!s|,Q!sw$HHS1bf6O1!v;$IlS1cQ!s7%g00JHS1dQ1_!t#$!yU$eO2S1f!sk3JeS1gf7!td+!s2$Q!t;'XQ1Yg00LHS1hQ1]f8O1Q1gf8O1!sF&g00LeS1iQ1Wf9!v/&3!ss%gf9!s|+\g00MBS1jf:!s:+hQ1jf;O1Q1YO2Q1^!t9%NdS1k!ul-l!t}1PIS1mf<!sk%cQ!s2%Q!u`,!wS%!|L$nO1S1oO1S1pO2S1qO!zO%QjS1r!sy+f0O2S1sQ1cf0!x_'!sj%!s%+!|b$t!y5$!s$&S1uO2O2S1v!ti/RHS1wQ1rg00S`S1xf?O1f1O3S1y!t{&y!zY-!s%;!y^$zO1S1{O1S1|!tF1}O1S1~O1S20O2O2!~=%i201ipB1120Q!uQ&!uG=!yw%2!s'$2O1S2!s7&4!uH$25!uH+Q!uC'UFS26f@!uC&27!uC%27Q!tR/!tM'cg00VlS28f?!x|&}O1S29!xb&MQ!uM$2:Q28f@!zx&XBS2;Q1>Q1>Q2;Q1C!s%$Ig00X\S2<g00YeS2=g00[7S2>p,2fxfF!~K$<!~K1!s%/2!s+49!vd&2?!vs/!v}-2@!~z%2AfDg00\>S2BO5Q!tA'1!tA7!x,2!tJ$!t/=C!t/&Df0Q2BO5S2EO3!w9$!#75FQ1FQ1GfEf0g00]OS2FfCO1O<!sg$!#7351O4S2G!vi%^eS2Hf1!},$]fC!}a1i!s=/g!s{$2!}M&!~8$C!}\+!}k$!s5,m!sR$6Q16Q15O1S2IQ1Jg00`7S2!s-$WS2K!t}$adS2LQ2IQ1PQ!s/&!#7S'1!#8C$2MO1!v>&N!sJ'V!sS7SO1S2O!sS+!sw52Q!{G%Q!sJ+R!sJ322!sB&!sc49O1S2S!sB9t!s[&g00bDS2TQ2IO1O3!s$1S2U!{>$bdS2VO3S2W!#:B+3f1O2S2XQ1KfHf1O2O3!}{'11r!|T$1O2!s$%i221MpB012!s3$31R!s3$3!}&-!s+hf0!tn,8Q1PO2Q1QQ1Rf5!zu$!#<P,9Q!#;}%Q1Wf6!sD'!#37$YQ1W!#9>,!s2$Q!#;Q-Q1\!#99%!sI&!#9E%!#:v0Q1b!#9-&c!s2&Q!#:T1Q1g!#9=,!s2$!#:O/!{3&;!{3%;!#:J'!{3&<!{b1g!#9D&!t%%jf=!#:@0>!{S+!#:%-Q1mf?!#9|,?O1Q!#9Y$Q1rQ!#8g,!#6E$Q1xfB!#6@&!ss$cQ2Y!#6@7rQ!#7'3Q26fC!sd'Z!sd&Z!#6~8Q28fBO1Q!#6q&!#6i$!~0$fC!#3mOFfEfDO<!#3E$cDS2[Q2=!#:`3!#5Y4!s;-2OO1S2\O1S2]!#5]-^O1S2_!#5s2`!t'71Q!sO5a!tT:1Q2^!sR1O1S2bg00dK!ub=O6S2c!v/1Q1^Q!#?l'!t;$7O1S2dO2S2efFfEO;!v5%eZS2f!vqMGfFg00fiS2gfEO1g00hIS2h!s2&igS2i!s2&kES2jfEO1O?!x{$J!y[$`fEO1Q!#DD+3!sB+g00lcS2k!sG$2k!sG-!s`%!s?%!#B8+3!#3i$Q!#<g6Q2<Q2=!#;='KQ2AfIQ!#;Q$!#:MUJf0Q2FfH!#:H&2G!s+$!#:'+HO!#:'7!s=$g!s^$!#:'/HO!#:'/!s5,m!sR$6Q2IQ!#6q'!#6h$M!#6h-!#6c0!#6^&!#6Y&f0Q!{O%2`Q2aQ2bQ!y342efHfG!xq$Q!xlOJfIQ2!uG$Q2h!s,%i!s,%!u<$!xX2H!xX:Q2k!s[%!xS7H!xS8!tvRKfJQ2gfI!tv%!s,$i!s,%jfI!tv4I!tv>I!tv;I!tv5!zIGOQ2AfM!zI]N!zI%L!zI<L!zI9!s=$g!s^$!zI0L!zI1!s5,m!sR$!zI7Q!zIQ!w}NMfLQ2gfK!w}%!s,$i!s,%jfK!w}4L!w}>L!w};L!w}6!s{/M!s{>M!s{;M!s{3!xxGSQ2AfQ!xx]R!xx%P!xx<P!xx9!s=$g!s^$!xx0P!xx1!s5,m!sR$!xx7U!xxP!w&+O!w&>P!w&;P!w&4!s]/Q!s];Q!s]1!w_GWQ2AfU!w_]V!w_%T!w_<T!w_9!s=$g!s^$!w_0T!w_1!s5,m!sR$!w_7Y!w_V2kfS!vd;T!vd1g00nF!#9XCVfUf=!#B\&oQS2l!sY/fV!sR'fUO8!sK$10bS2mQ2=!sB%fUO4!s>%22S2nfUO1!s5%3OS2o!sM'p!sM,4^S2p!tY+fV!x%$g015kS2q!sz%g0175S2r!xD%2qfVg018CS2sp,1pO1Q2eO3Q1=g019VS2t!uy$B!sw&0O1g019oS2uQ1AO1S2vO3O1S2wQ!sP'fXf1O1Q!s?%!wE%i241x!wJ$4!wJ'O!#:s+!v21W!v2+V!v2$Q!v,%!s=$fV!u^$Q2nfV!v$$Q!u{%W!sV&!sC%!uv-W!u[+!sf$Q!ul-WQ!ug3Q!u;/Y!u;4!u65!|XG\Q2AfZ!|X][!|X%Y!|X<Y!|X9!s=$g!s^$!|X0Y!|X1!s5,m!sR$!|X7^!#;3P!x=1Y!x=+X!x=/Z!x=$Y!x=+Y!x=/Z!sV$Y!x=5Z!x++Z!x=3Z!x=A\!x=G!tl+[!tl$Z!tl+Z!tl/[!tl$Z!tl5[!t[+[!tl3[!tlA]!tlD!z%G`Q2Af^!z%]_!z%%]!z%<]!z%9!s=$g!s^$!z%0]!z%1!s5,m!sR$!z%7b!z%Q!ws$]!ws$\!ws+]!ws/^!ws$]!ws5^!wb+^!ws3^!wsA`!wsE!tW%^!tW/_!tW$^!tW5_!tF+_!tW3_!tWAa!tWB!yJGdQ2Afb!yJ]c!yJ%a!yJ<a!yJ9!s=$g!s^$!yJ0a!yJ1!s5,m!sR$!yJ7f!yJQnf`!w^/b!w^$a!w^5b!wM+b!w^3b!w^Ad!w^C!tK+c!tK$b!tK5c!t:+c!tK3c!tKAe!tK@!y%GhQ2Aff!y%]g!y%%e!y%<e!y%9!s=$g!s^$!y%0e!y%1!s5,m!sR$!y%7j!y%Q!wR$e!wR$d!wR5f!wA+f!wR3f!wRAh!wRA!t62g!s}+g!t63g!t6Ai!t6>!x`GlQ2Afj!x`]k!x`%i!x`<i!x`9!s=$g!s^$!x`0i!x`1!s5,m!sR$!x`7n!x`Q!w=-i!w++j!w=3j!w=Al!w=?!sh%k!sy3k!syAm!sy<!x6GpQ2Afn!x6]o!x6%m!x6<m!x69!s=$g!s^$!x60m!x61!s5,m!sR$!x67r!x6Qqfm!w$3n!w$Ap!w$=!sf%o!sfAq!sf:!wfGtQ2Afr!wf]s!wf%q!wf<q!wf9!s=$g!s^$!wf0q!wf1!s5,m!sR$!wf7v!wfSq!vmAt!vm:fV!#^tOtfsQ2gfrO1Q2h!s,%i!s,%jfr!#^t%g01:QS2xQ2=ftg01;ZS2y!ti&!vS&g01<hS2zg01=GS2{!s8$=fS2|Q1rQ2gfs!va%w!s5/O7!wL$!s~+?>S2}!s~'_Q2z!s%${!#o,$~Q!sr&h!sr1h!sr9@JS30!sr-!se+i!se1i!se-g01AVS31!sj'BgS32!sj%!v[&1SQ2j!sX$6!sV%D3S33!sV$!sH$!sD'!#VR%EBS34!sA23!sA%F\S35!wmMuft!sg'<g01GoS36!sK$!vk&!u~&!uF&!sQ'5!yx'!#:nJyQ2Afw!|v]x!|v%v!|v<v!|v9!s=$g!s^$!|v0v!|v1!s5,m!sR$!|v7{!|vQ!yG$vQ!{63!z8'!yL'gfu!{#1u!z33wQ!zz0!zm-v!zm1v!s`5!zh;!s`0i!s`/!zc%wQ!z^8!v9%1IQ!zY%w!z>+v!zY&Q34!s<2!xX$!zOOxfw!sb'<Q!zJ-v!zJ%!s,$!u$$!sL'!zJ1!us+x!vU<w!vU1w!vU3x!vU<!s`0i!s`/!vU%x!vU9w!vU1x!v?+w!vU-!s<1!vUTyfx!sb'!vU0w!vU%!s,$!u$$!sL'5!}wQ}Q2Af{!}w]|!}w%z!}w<z!}w9!s=$g!s^$!}w0z!}w1!s5,m!sR$!}w6p+01@!}zVz!y_<y!y_1y!y_3{!y_<z!y_1z!y_3{!y_9z!y_1{!yI+z!y_-!s<1!y_T|f{!sb'!y_0z!y_%!s,$!u$$!sL'5!}47|!uq<{!uq1{!uq3|!uq9{!uq1|!u[+{!uq-!s<1!uqT}f|!sb'!uq0{!uq%!s,$!u$$!sL'5!|PNp+01BQ2A!zE$!|V\p+01A!|Y%~!|Y<~!|Y9!s=$g!s^$!|Y0~!|Y1!s5,m!sR$!|Y:D!|YV~!y+<}!y+1}!y+2!vS%!y/8~!y/0!sO$!xt+~!y2,!s?5!y5S!wA$!x+&!sh%!y;0~!y;%!s,$i!s,%!sL%5!|+/!uD+A!uD8!t,$!uG4A!u-'!sE'!uJ-!sB4!uMWB!t`%!sk,!uP/!s:&Q2h!s0+i!s0+!sX+5!{oPF!{o&D!{o`E!{o$p+01C!{r;!sC&!{u6!s@+g!sg'!{{/!sD+!{~+!s81m!s['!|+:H!|+P!y++C!y+<B!y+4D!xh/C!y+1!sB4!y+WE!sp$!sk-!y+3C!y++C!y++C!y++C!y+-!u-/E!tj/D!u-1!sB4!u-W!y$$E!sk-!u-3D!u-+D!u-+D!u-+D!u-'!{2JJ!{2&H!{2`I!{2+G!{2?G!{2<G!{2+G!{26G!{24G!{21G!{2=L!{2Q!xV'G!x:/F!xV1H!sB/G!xVZI!w<&!sk+!xV3G!xV+G!xV+G!xV+G!xV+!te+I!te/H!teZJ!sp$!sk-!te3H!te+H!te+H!te+H!te%!z;JN!z;&L!z;`M!z;+K!z;?K!z;<K!z;+K!z;6K!z;4K!z;1K!z;=P!z;Q!x5$K!x5/J!x5ZM!vu&j!v5,!x51K!x5+K!x5+K!x5+K!x5&!tGUN!tL$!sm&L!tG6L!tG+L!tG+L!tG+LO1O5!yTJR!yT&P!yT`Q!yT+O!yT?O!yT<O!yT+O!yT6O!yT4O!yT1O!yT=T!yTQ!woQP!tK$!w=&N!uq&g01I?S37!sG$O1Q1I!sz&!s6+Q2pg01JTS38!t1@!t#&OO1O8!w,$!si%!wh$2q!s3$Q1i!sW'O2S39Q1FO!#fN2p+01R!#uL@!yu1P!yu+P!yu+P!yu+P!yuNV!yu&T!yu`U!yu+S!yu?S!yu<S!yu+S!yu6S!yu4S!yu1S!yu=X!yuM!sJ%f0Q!y1%R!y12S!y1'Q!y+IR!y+'T!sd%!y+-SQ!xw=U!#{EB!t`,T!t`RS!t`'U!sd%!t`-T!t`>V!#wX>!zW1T!zW+T!zW+T!zW+T!zWNZ!zW&X!zW`Y!zW+W!zW?W!zW<W!zW+W!zW6W!zW4W!zW1W!zW=\!zWU!xh,V!xhRV!xh'X!td%!xh-W!xh>Y!#}BB!tNKW!tN'Y!tS$!tN/X!tN>Z!#ym<!z61X!z6+X!z6+X!z6+X!z6N^!z6&\!z6`]!z6+[!z6?[!z6<[!z6+[!z66[!z64[!z61[!z6=`!#5gU!xVLY!xV'[p+01Z!xV/[!xV>]!$#EA!wW%!sf=^!$#E:!y<1\!y<+\!y<+\!y<+\!y<Nb!y<&`!y<`a!y<+_!y<?_!y<<_!y<+_!y<6_!y<4_!y<1_!y<=d!y<W!wn$^!wn>a!wnI_!wn+_!wn+_!wn+_O1O5g01Kdg01L?S3:!t%$O1g01M^S3;!s5&f>O3Q!sC/O9S3<!s8&bO1Q!sP%bO1f?O3!s4-!#3c2b!t]+b!t]+b!t]+b!yM$1!$[Y'!#y&%p+01c!w[%a!y3&!sF/h!sF-!$]#7!#eL%!sM,!$Xm/!$~i$1OTS3=g01PhS3>!t^&cO1O1Q!s5%!sW&1S3?!t'/1hg01RGS3@g01RgS3AQ1rg01SGS3B!sm/O2O1S3Cg01ThS3D!sA/S3E!yp%3@Q!sf$Q!sa%!tA'O2S3FO1S3GQ!s_%!s?/H!t\&XQ1\Q!so%XQ3GQ3C!y{'O!#Z{Li!}B&g!}B`h!}B+f!}B?f!}B<f!}B+f!}B6f!}B4f!}B1f!}B=k!#M8O!zE5e!zEBf!zEIf!zE9Q3=Q!z;+f!z;%!z+2!y:3!sO'!yu%IQ!yp+!s<$S3JO2Q!y:2J!y:,I!y:0!uH8g!uHIg!uHFg!uHKg!uH,K!uH,!s<$S3L!uH5L!uH,K!{ZTm!{Z&k!{Z`l!{Z+j!{Z?j!{Z<j!{Z+j!{Z6j!{Z4j!{Z1j!{Z=o!{Z]!xp$i!xpIj!xpFj!xpKj!xp,M!xp,!s<$S3N!xp5N!xp,M!{8>!tw$k!twFk!twKk!tw,O!tw,!s<$S3P!tw5P!tw,O!zgQ21!zg&o!zg_20!zg+n!zg?n!zg<n!zg+n!zg6n!zg4n!zg1n!zg<23!zg]!xG$m!xGFn!xGKn!xG,Q!xG,!s<$S3R!xG5R!xG,Q!z>2!tN/o!tNKo!tN,S!tN,!s<$S3T!tN5T!tN,S!ymP5!ym%23!ym`4!ym'22!ym>!%@<$!ym7!s@%g!sg'!ym2!sD%!ym/!s8-m!s['!ym:7!ymS!wv-21!wvJ!tO$!wv&U!wv+!s<%S3V!wv5V!wv,U!#4\2!t/83!t/,W!t/,!s<$S3X!t/5X!t/,W!x}N9!x}&7!x}`8!x}+6!x}?6!x}<6!x}+6!x}66!x}46!x}16!x}=;!#3lU!wW85!wW'!wT,!s9&!wQ3!sE'!%EA$!w]+!sx4!sF&!s&$2!sf67!sfB7!sf,!x\J=!x\&;!x\`<!x\+:!x\?:!x\<:!x\+:!x\6:!x\4:!x\1:!x\=?!x\Q!w619!w6B:!w6,g01VKS3Y!#:2,!uF$;!sg%r!$7y$!w9&!$LS9f0!$LF'!vt$!t&$7i251z!tr$5ftQ1afEO6!st,<!$MI<1a!su0!%J_$7Q!tr0h!t7+!tr0>!$CK1!th,!sW$=!sq%!tc&q!#DJ+fB!tj/=!$D92!sN+!st0<!tg7i!t6+!tg0?!$;Y1!tg,!sW$>!tg0n!#>J+f?!tg/>!$<G3k!tg2!tM,O7g01Vg!{vC!%WV'ra!|'/,2HH!{w%!~+&F!sD$!yj$!sN&!%a&'!%JD$2O1S3ZO1S3[O1S3\O2S3]O2S3^O2S3_!sq-\p,1SO2S3`!s5$hp,1S!so$!%Jp6!%Jv%MO1S3aO1S3b!#9/$!#WB$!s$&S3dO2S3eQ!t@%fO2S3g!t@'cQ1\!z'+O2S3h!tE%!z?-aO2S3i!sd$O2S3j!t{/!xz+O2S3k!sa'}!sa0l!tG&mO2S3n!sd0!ww'O2S3o!sd&!x3,^!x6$!#D#'!tL$p!ss&qO2S3r!tY1s!ss,s!tY'!$`s,2S3t!sd&uO2S3v!tY12!sd,w!tY'2!};-!wC'2QO1S3x!v|&2S3y!s{&zO2S3{!s{/g01X@S3!$H`$!{\%!s~%!s8'Q3HO2!vx+}!s_/YLS3~!s_-c!s_$!s8'!|_&3?O2S40!sj,41O2S4!s0$3O2S44O2S45O2S46O2S47O2S48!#9|$3_Q48!#9GIE!#9G%C!#9G_D!#9G'B!#9G>BO!#9G:!s@$g!sg'!#9G2BO!#9G2!s8,m!s['!#9G9G!$&BP!vY$1IQ3gQ47!vbJI!vb&G!vb`H!vb+F!vb?F!vb<F!vb+F!vb6F!vb4F!vb1F!vb=K!vbQ!vY$1IQ3jQ46!vbJM!vb&K!vb`L!vb+J!vb?J!vb<J!vb+J!vb6J!vb4J!vb1J!vb=O!vbQ!vY$1IQ3nQ4!#qPI2Q!vb&O!vb`P!vb+N!vb?N!vb<N!vb+N!vb6N!vb4N!vb1N!vb=S!vbQ!vY$1IQ3rQ44!vbJU!vb&S!vb`T!vb+R!vb?R!vb<R!vb+R!vb6R!vb4R!vb1R!vb=W!vbQ!vY$1IQ3vQ43!vbJY!vb&W!vb`X!vb+V!vb?V!vb<V!vb+V!vb6V!vb4V!vb1V!vb=[!vbQ!vY$1IQ3{Q4!#OOJ]!vb&[!vb`\!vb+Z!vb?Z!vb<Z!vb+Z!vb6Z!vb4Z!vb1Z!vb=_!vbQ!vY$1IQ3}Q41!vbJa!vb&_!vb``!vb+^!vb?^!vb<^!vb+^!vb6^!vb4^!vb1^!vb=c!vbQ}Q41g01ZWS49g01[mS4:!#Mx%`p,1SQ3dg01]>S4;fnp+01bQ1Og01^US4<p-!%s'$Tg01_1S4=O1g01_]S4>Q!s3&`=S4?Q1rf1O2S4@g01`[S4AQ1r!sE$a9S4Bg01a]S4C!s;'bHS4Dg01bgS4EQ4Eg01cGS4Fg01cgS4GQ!sQ&Q4DQ!sG$Q!sB$dKS4H!sB;oS4I!#}l$eZS4!#[W$\O2S4Kg01f=S4Lg01fdS4M!sA$3O2S4NO4g01gGS4OO7S4Pg01ggS4Q!t27f3O6S4RO7S4SQ2uQ4EO1Q4PO8g01hK!sX,FO2S4Tg01hmf0f2g01i_S4UQ2Jg01j9S4VO2S4!xD$!s9%Yf0f2O2Q4VO!wQ$kE!u2%f1O3O4S4Xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!xs$9i2:4__p!s4%:S4Y!xA&1IQ1s!wz%Z!#Kk$!s3%[!yn-9!s+$:S4\f0Q3fp,1SfKO3i2;7__arith!t@$;i2<;liafast_de!td%<Q1OQ!yW-!yE$Q!yM&Q4@Q!y9&Q4B!w47Q!xs9Q4RQ!xq9Q!xl'kdS4]Q1rQ4NQ!xu%3dO2S4^O3S4_Q!xu$lGS4`!sJ$!y>%_O2S4aQ10Q3[O1O3S4bO4Q!y'%cO7S4d!x`,!tL>Q!t-$Q!t%&aQ1<O3S4e!sq&O8Q4TQ4X!x5%!x%%!wx%!wp%!wh%!we+f1!#Pl$f0!u7&f!#QN$4gO2S4!#U,%f1!sC&i!#WI,;O1S4jO2S4kO2!x=5f0Q3`!x:'!x/%!wx%O:!$OR$ljS4lQ1XQ3eg01mDS4mQ4!#a%$!s>$g01nOS4n!s;$!#X,$!sT$d!}#&oO2!sQ'!si%oZS4p!si0Q1hQ!s9&!#X[0TO1S4q!#X7%4rO2S4s!t1&!s~%O2Q49Q!#4q'a!#Ui-Q4;fop+01_!z;%Q4YQ!zz%u!sM+f<!uk1g020h!#8P%3HW!}t$tQ!#Tg%!#`:%!&=z-4uQ1c!%}F-!w=$2SO2S4vO2S4wO2S4x!{d0!{g5g022=S4y!y?$?Q1rf2O2S4zf!s@$[S4{!yy$O4S4|!|8[!#4t84O6S4}!{,B!|N&g0239S4~!s4$!#65$!&C|%2S50!|K&2dO2S51O3S52O3S53!{i$!|N+54O7!|KI!s`&!|=Ki2=4__x!#;2$=!|K1!|N$2!|N+1^f1!tv$!#YO%S55O!sD'1Q1^f2!u<&6O2S57Q!|F8=!|L,s!xn-!yn+=O4!yn/i2>1H!s1$>!|f$!{v'tQ!|\2Q!|W&!#^-,Q1XQ2e!|\%58!|\/tQ!|W34s!s_/!sT%O2g023\S59!tG-e!|w'!&?^1!&/}41Q1nO1S5:!};$5;O1S5<!#b`-!#bh'5=O2S5>!~2'!#c\:!#ce05:O1S5?O1S5@!s|7O1S5A!#dd%5B!~U&S5C!u?,2`!#3N-2`Q4rO2S5D!#3//S5EO2S5Ff1!v,$4oS5GQ5FO1Q!v50tQ!u;%H!s7&5A!#bW-5I!vq&S5J!sX,!tN-5D!wE5S5KO2S5Lf!s9$GQ5L!~O$6D!#hmd!#gw$!sN%O2S5MQ1X!s6'!wF$4O1S5NO2S5OO2p+02H!%EwNp+02fp+02e!#nM%d!$CP&!s0%i!s0+j!s0&!%~#$!#kz'f!%=rD!t,$!{L%w!s82!%3-,!ss&!%3k8!si4h!si=!%&{9!si4i!si2!$z]&2f!$z]:!sT$!$z]/2f!sI$!sE-!$r}+!sB5!#P+$!$euO!vJ%f!sk-!$jf12e!ww+e!ww+e!ww+eO!%E}Tp+02k!#Mj%i!#Mj_j!#Mj'h!#Mj>h!#Mj;h!#Mj'hO!#Mj4h!#Mj3h!#Mj0h!#Mj<m!#MjO!yu+h!{UIg!{U4g!zj6i!{U?h!{U4h!si8!{U>h!{U4h!{U6i!{U<h!{U4i!{9/h!{U1!sB4!{UWj!v6&!sk+!{U3h!{U+h!{U+h!{U+hO!%G0:!t'$!w6?i!w64i!w66j!w6?i!w64i!w66j!w6<i!w64j!vr/i!w61!sB4!w6Wk!v6&!sk+!w63i!w6+i!w6+i!w6+iO!%GiRp+02o!#3c%m!#3c_n!#3c'l!#3c>l!#3c;l!#3c'l!#3c5l!#3c3l!#3c0l!#3c;31!#3cXl!z^?k!z^4k!z^6m!z^?l!z^4l!z^6m!z^<l!z^4m!zB/l!z^1!sB4!z^Wn!t`%!sk,!z^3l!z^+l!z^+l!z^+lO!%Hh8!t%$!vI?m!vI4m!vI6n!vI<m!vI4n!v,/m!vI1!sB4!vIWo!t`%!sk,!vI3m!vI+m!vI+m!vI+mO!%I@S33!~#%31!~#_32!~#'30!~#>30!~#;!s@%g!sg'!~#2!sD%!~#/!s8-m!s['!~#:5!~#X30!yq?o!yq4o!yq531!yq;!t}&!yq-31!yU-!sE$!yq,!sB5!yqV32!t`%!sk,!yq2!vp$!yq$!s0%i!s0+!sX+!%Iv732!u\<1!u\42!u@/1!u\1!sB4!u\W3!t`%!sk,!u\31!u\+1!u\+1!u\+1O!%IvQ37!|M&5!|M`6!|M+4!|M?4!|M<4!|M+4!|M64!|M44!|M14!|M=9!#nwP!y+'4!y+<3!y+45!xh/4!y+1!sB4!y+W6!sp$!sk-!y+34!y++4!y++4!y++4O!%Iv7!si$!tj+5!u-1!sB4!u-W7!sp$!sk-!u-35!u-+5!u-+5!u-+5O!%IvO3;!{2&9!{2`:!{2+8!{2?8!{2<8!{2+8!{268!{248!{218!{2==!{2Q!xV'8!x:/7!xV19!sB/8!xVZ:!w<&!sk+!xV38!xV+8!xV+8!xV+8O!%Iv23:!te/9!teZ;!sp$!sk-!te39!te+9!te+9!te+9O!%IvM3?!z;&=!z;`>!z;+<!z;?<!z;<<!z;+<!z;6<!z;4<!z;1<!z;=A!z;Q!x5$<!x5/;!x5Z>!vu&j!v5,!x51<!x5+<!x5+<!x5+<O!%IvY3?!tL$!sm&=!tG6=!tG+=!tG+=!tG+=!%-$L3C!yT&A!yT`B!yT+@!yT?@!yT<@!yT+@!yT6@!yT4@!yT1@!yT=E!yTQ!woQ!vY$@!w=&?!uq'!#9u$AO!%Cf/!s6&!%5BK!uJ$8!v{$!sd%!w^$2q!s3$!%/j<3C!%I_M!tb$!y^%A!y^+A!y^+A!y^NG!y^&E!y^`F!y^+D!y^?D!y^<D!y^+D!y^6D!y^4D!y^1D!y^=I!y^M!sJ%f!%I_%3C!xw2D!xwRC!xw'E!sd%!xw-D!xw>F!%I_K3E!t`RD!t`'!wq$E!t`/E!t`>G!%I_K!t`$!zW%E!zW+E!zW+E!zWNK!zW&I!zW`J!zW+H!zW?H!zW<H!zW+H!zW6H!zW4H!zW1H!zW=M!zWU!xh,G!xhRG!xh'I!td%!xh-H!xh>J!%I_i!u~$!tN$J!tS$!tN/I!tN>K!%I_I3I!z6+I!z6+I!z6+I!z6NO!z6&M!z6`N!z6+L!z6?L!z6<L!z6+L!z66L!z64L!z61L!z6=Q!#5gU!xVLJ!xV'Lp+03K!xV/L!xV>N!%I_D3M!sf>O!%DoG3M!y<+M!y<+M!y<+M!y<NS!y<&Q!y<`R!y<+P!y<?P!y<<P!y<+P!y<6P!y<4P!y<1P!y<=U!y<W!wn$O!wn>R!wnI!%cN'3!%cN'3!%cN'!u+$5g027ZS5P!w6C!$-'=Q2~!$:^$g028oS5Qg029ZS5RQ2~!&JG&!s%/~O1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO!$ie$!$@'$8O1S5YO2S5Zg02:2S5[g02:WS5\Q1rQ5RQ3@Q1cg02;6S5]!tY$_Q4UQ!$C-&5^Q5XQ5Y!s:&!sr%_O<!$E:4!$<2$!$<,+!$;9?ag02;XS5`!$:u%!s~%a!$:'%!$:%:Q5Zf0!$8E$O4i2?7!$G,%!s9$?O>Q2q!wH%g02<?S5b!u=$rg02<\S5cg02=8S5d!s<%O2S5eQ2~g02=!$t3$1S!wa$!x%1O6S5fg02>jS5g!s`%Q1\Q1\O4S5hO4S5iO3g02?JS5j!sF&5iO3!z6%!$3L$!$%,&g02?gS5kQ1<f0O2S5l!ws%5lQ3iO2O2S5mf4f1!'_2%2S5nO2i2@2Hx!{K$@!s+$4Q1=Q5m!{70!%el1!sQ$!{7$!zXa5S!$Ca%5QQ5RQ5SQ!yv+Y!wz&oQ5[Q!yd1Q5]!s`$!yK'!~H$!y\%!yQfJ!sy'S5pQ5`Q!yLFo!yL,!yA4Q!y<'Q5cQ5e!uZ$fQ!xH%qO3Q!xC,q!xC2!#ye&!x4/l!x4%rf6f1Q5n!#4K%!w~/r!w~0W!w~zT!w~1T!w~+2d!w~&s!w~:TQ2d!w~&!$C+$t!x%l51!wvJs!wvOT!wv,u!wv0u!wv1!#s\'!wv/p!wv%vf8!wv;v!wv0Y!wvzV!wv1V!|v,M!'Wz$5w!w~&x!w~:VQ5w!#7K&w!|~t5wO2S5y!x-Jx!x-OV!x-,z!x-0z!x-22!x-6y!x-%{f:!x-;{!x-0[!x-:g02@QQ1F!x,/!#8Y3p,2HLO8!st$rg02AgS5|p,1S!wa&}Q1\O3g02BG!sqLc!%-2'g02C]!s^P!%&T,g02E6!u6PQ5!&LU+!u6&~!u6'FO!tVQ!$Hb+g02Gf!u;R!%'g+g02I;!u<U!#~m+O2S60!u<'JR!sqT!$2a,O2S61!sq'Ki!sqK4l!uM'!%,U-!t-$4!th%!u]$M>!tjLXQ1_!%1a,g02NT!scQ!%3++g02Oj!scK3hp+03c!'ge6p+03h!#qD$!#H~$!#H{$i!'d=%5Y!'e1$62O2Q1Q!{F$!%X2,!sU31_!sU&3!sU$!&,i+MQ1zO1S64O2S65O1S66!sl>M!$SO$67!st&8!tK&!$N~%!tO?M!$S,$69!sa&:!tW&!%8N8!s%'!%8>%6;O1S6!$Ta,S6=O2S6>O1S6?!u#A2Q1NO1S6@O1S6A!tL&B!tL:1Q2\O1S6C!t5'DO2S6EO1S6F!t5A1Q2O!sY%G!t2&H!uX=1Q12Q!$V'&S6I!s/'JO2S6KO1S6L!t<C!uK%MO1S6N!t?&O!t?$g02Q?S6PQ6Eg02Q]S6Q!$]y&6RO1S6S!t%>p!sq&T!u2%6PQ6KQ!sg-UO1S6V!w7C2!te$WO1S6X!sw&Y!v'&M!$ZM0!s%~!s%i3[!w`%ZO1!s$oS6[O!sMH!zL$]!w7@3aO1S6^!w/&_!w/0!z&%:!sv,`O1S6a!ysDTO1S6bO1S6c!s~&d!s~&YO1S6e!sg@!|Q%f!s_&g!s_&eO1S6hO3!s\;4qO1S6i!s\&j!u=+3ZO1S6kO1S6l!'_:&!s$3!#ZiIl!#Zi%j!#Zi_k!#Zi'i!#Zi>i!#Zi;i!#Zi'i!#Zi5i!#Zi3i!#Zi0i!#Zi<!'0\P!wO/kQ!#9@AlQ63O2Q!#8m6lQ!#8WElQ6:O2Q!#7T6lQ6BO2Q!#6`6lQ6HO2Q!#5e6lQ6OO2Q!#4}6lQ6TO2Q!#4W6lQ6YO2Q!|a7lQ!|K$!|+7lQ!{f$!{^7lQ!{H$!{@4lQ!{&$!zr>!so2m!w#=m!w#Gm!w#=m!w#=m!w#=m!w#=m!w#=m!w#=m!w#=m!w#=m!w#:m!w#A!~qI40!~q&n!~q`o!~q+m!~q?m!~q<m!~q+m!~q6m!~q4m!~q1m!~q<42!~q\o!zO<40!zOF40!zO<40!zO<40!zO<40!zO<40!zO<40!zO<40!zO<40!zO<40!zO940!zOB!sm21!vbG1!vb=1!vb=1!vb=1!vb=1!vb=1!vb=1!vb=1!vb=1!vb:1!vb?!~1J4!~1%42!~1_43!~1'41!~1>41!~1;!s@%g!sg'!~12!sD%!~1/!s8-m!s['!~1:6!~1[43!z2G4!z2=4!z2=4!z2=4!z2=4!z2=4!z2=4!z2=4!z2=4!z2:4!z2@!sk25!v;=5!v;=5!v;=5!v;=5!v;=5!v;=5!v;=5!v;=5!v;:5!v;=!}EJ8!}E&6!}E`7!}E+5!}E?5!}E<5!}E+5!}E65!}E45!}E15!}E=:!}E\7!yc=8!yc=8!yc=8!yc=8!yc=8!yc=8!yc=8!yc=8!yc:8!yc>!si29!uv=9!uv=9!uv=9!uv=9!uv=9!uv=9!uv=9!uv:9!uv;!|YJ<!|Y&:!|Y`;!|Y+9!|Y?9!|Y<9!|Y+9!|Y69!|Y49!|Y19!|Y=>!|Y\;!yF=<!yF=<!yF=<!yF=<!yF=<!yF=<!yF=<!yF:<!yF<!sg2=!uY==!uY==!uY==!uY==!uY==!uY==!uY:=!uY9!{wJ@!{w&>!{w`?!{w+=!{w?=!{w<=!{w+=!{w6=!{w4=!{w1=!{w=B!{w\?!y%=@!y%=@!y%=@!y%=@!y%=@!y%=@!y%:@!y%:!se2A!u<=A!u<=A!u<=A!u<=A!u<=A!u<:A!u<7!{=JD!{=&B!{=`C!{=+A!{=?A!{=<A!{=+A!{=6A!{=4A!{=1A!{==F!{=\C!xd=D!xd=D!xd=D!xd=D!xd=D!xd:D!xd8!sc2E!tw=E!tw=E!tw=E!tw=E!tw:E!tw5!z[JH!z[&F!z[`G!z[+E!z[?E!z[<E!z[+E!z[6E!z[4E!z[1E!z[=J!z[\G!xG=H!xG=H!xG=H!xG=H!xG:H!xG6!sa2I!tZ=I!tZ=I!tZ=I!tZ:I!tZ3!yyJL!yy&J!yy`K!yy+I!yy?I!yy<I!yy+I!yy6I!yy4I!yy1I!yy=N!yy\K!x&=L!x&=L!x&=L!x&:L!x&4!s_2M!t==M!t==M!t=:M!t=1!y?JP!y?&N!y?`O!y?+M!y??M!y?<M!y?+M!y?6M!y?4M!y?1M!y?=R!y?\O!we=P!we=P!we:P!we2!s]2Q!sx=Q!sx:Q!sx/!x]JT!x]&R!x]`S!x]+Q!x]?Q!x]<Q!x]+Q!x]6Q!x]4Q!x]1Q!x]=V!x]\S!wH=T!wH:T!wH0!s[2U!s[:U!s[,!w{JX!w{&V!w{`W!w{+U!w{?U!w{<U!w{+U!w{6U!w{4U!w{1U!w{=Z!w{\W!w':X!w',g02R;!v/&!%qD$!v[$!%h&$|O1S6m!&nb,2S6n!sC$!&Q$'29!}f$4tQ4xg02SPp+04!+NZ'!t;$p+03oO5g02TdS6o!%1O$4YQ6>Q5!&JB01k!sW$O1O2O5!&Qo%!s:%YO1Q1rQ!sd+[!sd5f0O2O5!v$$5f0!%mG+p+044O6!sb,Z!tH9!uY,p!t{$Ul!t7$!uA/Zp+041O5!tV/!$=9511Q!$>J0qO2S6rQ5T!xj&Z!$am%W!zw$\!t1/[p+042!t1/\!&Q:<6;!$730sO2S6t!t6$!yk$[!t6&XUp+04]!t6/\p+043!t6/]!uA76@!t$%u!s,%vO2S6w!t/$b!sl$!t/&Y!vJ$^!t//!{{$4!t//^!t/8M!u5,xO2S6y!t+$!sd$]!t+&[!vE$_!t+/^p+045!t+/_!t+8W!t+,zO2S6{!t+$!}]$^!t+&\!}W$`!t+/_p+046!t+/`!t+-!$Cs$|O2S6}!su$!sg$_O1O5!$Tq%1!&&^@!%xXE!&&-0!$D{$~O3S7!%xS'SO2S71O3S72g02]oS73!s]4sO2O3!$TYA!|?$9!|x$!&ej&1hf0!tB%74!t7$!s8&s!#45%129f0p,1SO1!$U:$!s+$<!sg,6>!tn&5Q6tO3g02^VS76!tb$t!}~0cf0!zm,bO1!}w+5Q75f0!}m/bQ75!sR,a!w5o!vt+1UO2S77O3S78Q!vo6q!voY74!t$&9!vh&q!vhAS7:!vk0!sc%;Q6rO3Q!vf&r!vf0e!vf&jp+04d!vf-8Q7;!vf1dQ7;!sR,c!sR$+047!+XD$!ss$!{r$!so$4Q1!%ZQ+4fQ6EQ2dQ2~Q1u!%SI%1x!sY$O1!%^J24f!}H21Q!$K}&O2S7<!so2g02_4S7=!st=6K!sY&24!%Tm&6!tJNI!tJ,>!so2g02`ZS7?!stK2!$HT02!#4t,O1S7@!t8,A!u\'MQ5?O1S7B!t@+b@S7C!u6M!s|/D!s|&!st-cdS7E!u6N!$Qt$!&c,-2S7F!%X}&S!s~+eHS7G!s~S!vB+3a!v2'H!t81IQ2d!zC$!xl,fjS7J!t8/!wEJ!#::$!t,1K!#C'&!&k|+!t7,hHS7L!t7-!#B'&O!#VAN!%wG%4!%wG_4!%wG'4h!#EL>!%wG;4!%wG'4!%ss%!#EL/!%wG34!%wG0!s[$!#EL9!%wGX4h!#3%;!%w$54iQ!~f4Q!~a%h!sT8!~a;!sT9!~F4Q!~A%!sT:A!|d2Q!}U%!sT:!}:3Q!}5%!sT:!|h3Q!|c%!sT:!|+3Q!|#%h!|#3iQ!{P>Q!{K%h!{K8!t?/j!wK<!%w$54j!wK<!sT9!wK;!sT:!wK:!sT:!wK:!sT:!wK:!sT:!wK:i!wK3j!wKFi!wK5!#3nI!%wR%4!%wR_4!%wR'4!%wR>4!%wR;4!%wR'4!%wR54!%wR34!%wR04!%wR<5!%wRX4l!zs<!%w=54m!zs<l!sT8!zs;!sT:!zs:!sT:!zs:!sT:!zs:!sT:!zs:l!zs3m!zsFl!zs6!t=/n!vs<m!tk6n!vs<!sT:!vs:!sT:!vs:!sT:!vs:!sT:!vs:m!vs3n!vsFm!vs3!~fI5!%x9%5!%x9_52!~f'5!%x9>5!%x9;5!%x9'5!%x955!%x935!%x905!%x9<5!%x9X50!zC<o!x;551!zC;!uE%!sT5!zC9!sT;!zC9!sT;!zC9!sT;!zC9!sT+!sQ/!zCC!s['!~6/!xL$1O1Q1r!x;&2!s3&!x6$3!s3&bp+054!s3&!xv$5!s3%!#QL$1hf3Q6QQ1!,g1'7MO2S7NQ!#Rm&f0Q1if4!y'$S7OO3!#Q^$!#Y/k!#TY&!tF%PO3S7QQ73g02igS7R!sJ&5pO3S7S!#TxSf0!t#$Q1if0!u9$!#Tt+f5!#X\15|Q7N!&Vl%5!ud$TO2S7Ug02jJS7VQ7NQ7T!uoI!&VFP!%6??pQ4LQ4N!&UD&7W!vuBN!sV$!uv%[O2S7X!sa+YO7S7Z!&V&+!t]V4KQ4LQ7Q!wP+!sS?7QQ5`!&`;,@O3S7[!&V|&!&V~C!u9$!#iR$Yf0O2S7\Q1Xf0!uN&]O2S7^!sH'\!&Vi$!y]%_O2Q1cQ7_Q7T!#4?$!#4S'!xh$!|b%2!xm/O3O6!yM&7UQ1if3!{Y&`!#Za'5|Q7O!sx$Q!|+15!sQ&a!|++7V!sQ%!yD_!wpi!|B'S7b!wsBSQ5`Q!weR!wF0if!#92$S7cO2S7d!wI$c!wI96!#4m$!wI2g02jmS7eQ7OO1S7fg02lCS7g!s6$!wf,fQ7OO3Q5|Q1hQ1if6f3O2Q6QQ1!,{y'7hO2Q4v!wq$g02mT!sQ&7f4O2Q!sD$20!wd&!%;r`KQ!%L@'2!zc$i!%;rB!%6?%0O2!%;z&!s+$!$Tc&!,wS%!,fM$g02n;S7j!w&%g02nVS7kf!,{&,2!ue$lO2S7mO2S7nO2S7o!wB$nQ2:O2S7pg02o3f1Q7m!#4m_!%>rD!t>%q!#4a1r!&r+/!~SFXQ2:!~P%sQ!&p>0f0f3p+04h!yQ1!x8n!#4\'0!vy$O3S7t!x@I!wF%u!xC1S7vO4g02oT!wF%2:Q7v!wL}N!zL-9O2S7w!u2'!&pmH!sf%~!|u$tQ7q!#j\'!w~H!zv$9O2Q1cf1Q1^!ug%!~]6!x2$i!~]25!#i4$7oQ7pO2g030@f9f6O!%<;&!~N&hf9Q6Pg031WS7xQ1e!sI$!%2r'!s2/!~`%!#3-'!ss%!~y+O3g032e!s@$!#4g%yO1!#5#,wQ1rg034IS7zQ7yO3S7{!#9P%{Q1!%6b$QO1S7|O1S7}!}f%35mS7~!-2,$!sp37OS80f4O3S81!so%81!}z$3O1S8!#C`$7~Q1h!y=$kf5!yj$O2S83!su4Q80Q83O3S84!sq&4Q!si%g0391f=f:!vX-g03:KS85g03;bS86Q1iQ1if=!#JU+f:O2O1O1!#;#$!vR$f=Q6PQ!w&%:!w&27T!v_&=9f>f;!t91>SS87Q85Q!t7+>!t7-;!t7&5Y!sn&Q5|Q7k!tB&>!tB,;!tB21f!sW'!tL%!#FC'Q1hf?f;O2S88!#>A$8!#D5+f0!#M$$f@f<O2!#D4'!#FD0!}A7|!#xPW50O3S8:Q7PO3S8;Q73Q!#FE$8:Q5p!#t<I!s+$=!tg&!#x6/f1O2S8<!#FU&Q8<!#FV/!s+$=f0f=fA!#5y1!vr$Q89O2S8=g03?3S8>!s9%!#;Or1eO2!#62H1e!#;L2S8?!&x%'!s%%!u}'rQ2LQ4=g03@GS8@g03A3S8A!|i%A\S8B!s1%BES8C!sU$dO2S8Dg03BnS8EQ1rQ5TO2S8FO3S8GQ!sb$Q!s?%2~O2S8H!s:1!,0}%2S8I!s9'{O2S8JO3S8KO3S8L!{j$CWS8MO2!v_'O3!va,!&yw$!&y},3O2S8Nf2!v|'O4f!w0+O4S8O!&z+p5O6S8P!x%B!&yp$7O2S8QQ4LQ!#9+'S8RO7S8!'0],!#:3U!#L1$8:!#:$3!uVg6O6S8T!tOB0Q4L!#:t%4aQ8QO3S8U!#Fg'!t_q7O6S8V!#NcF!tQ+S8W!tT/!#IcTg03DC!t#$!#@L,3ZO1O3S8XO2S8Y!t?$;!#NuG8;Q5`Q8X!#J$,!s$%!#4bFi2A4__x!#6_$A!s+$:i2B4__p!#[V$Bi2C4__p!sH%C!~D61If3Q1Xf2!$9c%S8!'5V$YQ1hf1f!s8$[O2Q1If6Q1Xf3!']O$f4O2S8\!#8x$If8!sA/!&J0,1Xg03Df!#Gg%6kO2S8]O1S8^!#6a%4f5O2S8_!#9?%`!#<L%`Q8]!#@X/!s+5!'$W0A!s+$:!s+$B!s+$Cf!'j9%fAO!'%T$\f=O2Q6n!'fy,=fAf\p+057p+058p+05:O:!#A_/4!#Ly'8=Q1iQ88!#8R%Q1IQ5CQ5EQ4lQ5>Q5BO2S8ap+02Q!s?&!#EP\g03ECS8b!~_U!'6s%!#>^$=O2S8c!{`+dQ!sxX!sr%AO2S8e!#K408f!saB^!sV$K!sV+g!~b0!t\:8dQ8f!#G+H!'+d%f!ua$!'%&'f0!'%n'!sH'i!sH%!sE%1O2S8hO2S8i!#GR0p,1Sf3!#=b0i2D2_H!tA$Di2E2RS!s2$E!%sI$n211100001012!s/$00Q8a!y3$JQ5K!y3$HQ5IO2S8j!y3&!s?$!#<f&!}B-!#<c%Q8@!#;a&B!s+$C!sD$YO2S8k!#;b%5UO2S8lO3!sP1D!sE'SO2S8mO3S8n!sB-HO3S8oO3S8pO3Q8!}&$q!tC'q!#<A+!#<C:!s+$8Nf4!#<?,!#<K1!sO%!s8%f4!s6;?Q1r!#3J$r!ss/O4S8sO4O4!#=-B!{-X!#Dd$MQ1rQ3aO2S8tQ4^O3S8uQ4LQ!|6-v!#7ZA!{l$8!#Q`&S8w!#:vD!u#W!'8Q$!tf-x!|@<!}>B52!}>0!#<w]!tO;v!s@<wQ!~T&8T!tDF!x/K18O2S8yQ5pO3!#?W+5p!#J1%z!vR+{!tAaK!wI$y!su+|!#4kCx!#4k%!#=_N!#=W$i2F4__x4!s4$F!#=e$!#3#2!'86&f3!'Fi$8}!#5/-3!#5I,57!#8N%~Q4lQ8h!s:$6Q1\!#=5+!ss+5!ss$!#6C15O2S90!#6F%!#Uq$!sS&!#tc$^Q1Yf4O2O2S9!'Hl$\f6O2S92!t#/1^f6!'?T&!t-$90!#=n?!#=t<F!#=z$f0Q5Ep,1SfE!'?_66f3p+02Xp+05:p+05;!#=g0!#7o&G2RP!s2$G!#7o>jQ59Q8af1!':Z$8a!';w$8j!s8+jO1g03E!'|[^!#t8'5U!%zE/!s=,O!%zJ'3O1Q5NO2S93!%zG8!#u+'!sS&!&+Q%!#Ug&S94Q5UQ5N!%zj&!sr$5!&+di!t4,6!#QW+!t1%7O!#QZA93!%zt2!%}J0UQ2zQ5XO1S98!v-%5NQ67O2S99!%}J9!u^$95Q98Q67!ug&67O2!udc97!uT,!sv$!uQC9!%}G3@g03G<!%}:%!wz&g03HI!&5@?9:Q5hO4!%}q&UQ!s7&O2Q59Q!'D@+!'Gb/3tp,1S!}^%;f0!zv%9;!t>$IbQ2Jg03J>S9<f?!#gz$9=Q2V!#3y&IQ1JQ2JQ9<!|6%Q2VO3Q1X!#J;%9>!}j%Q1X!#X~$!sU,2!s5$2V!$$F&S9?Q9>!sF,3f2!sF0g03J[S9@!t6%f0n200!}?&12!s-%0i2H1y!}m$!#Bp$4!tu&9?!~{$H!s+$4f0f@Q2!~\$5O!'R>$>O4!tH&2VQ9=O3g03K;S9Ag03K\S9Bg03LjS9C!#~h%Jg03N6S9Dp+05Lg03O@S9!#W<$LQ1rp,1S!s0%Q65!s9'!'EO%!s4$fG!s-&F!s-&E!sU&!'TO+!s5$!#4p,!sM$D!s>'!$#x$zQ1ifF!#D&$9FO3S9G!sG080!#cG+@!#j3$9HO2S9IO3S9J!tq'!tK&fC!sc'mp+05I!tT+6>!s/'KQ2T!{]$O3O3S9K!-^_2!s$/g03O]S9!#Z5$PjS9M!&Bv$5!&Mr'!s0$1x!s:+6!s0&O4g03R<S9NO4S9OO3S9Pg03SFS9Qg03TTS9RQ2z!s%~!s%598O1S9SO1S9TO1S9UO1S9VO1S9WO1S9XO1S9YO1S9ZO1S9[O1S9\O1S9]O1S9^O1S9_O1S9`O1S9aO1S9bO1S9cO1S9dO1S9eO1S9fO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9oO1S9pO1S9qO1S9rO1S9sO1S9tO1S9uO1S9vO1S9wO1S9xQ1\Q5Xg03UbS9yQ9RQ9oO1!s-$!'N|$9zO4S9{Q2LQ9BQ9QQ9xQ1UQ5T!sJ$!t@$|O4S9}!sH-RQ!tr%~Q6v!sP'qO1S:0O4S:1!sP-~Q6x!sH'lO1S:2O4S:3!sH1z!sH'uO1S:4O4S:!|L$!}5$W0S:6Q2Vg03X>S:7Q9yQ9zQ9|O2S:8Q!u5$:9!sw&!sP'Y0S::g03YbS:;g03[0S:<g03\>S:=Q1\O1Q9zO2S:>Q:<Q:8Q:!#kM+1S:?O2O2S:@Q!sS&O4S:A!t1/Q::Q9z!sE/B!u#+]LS:Cg03^ZS:D!vl$\Q6AO3S:EQ:DQ:8Q1\Q1YO3S:FO2S:G!t#1!uW$:8Q:?O2S:H!uW&I!tL3:;Q!u3&HQ!t~'J!t_/K!sX'B!t-:=Q1_O1S:LO2S:M!t6&N!t6=M!t6+O!t6/P!t6<!vr&!'Y/4!'X9011!sA3!%{O2S:Q!s71!s?,RO1S:Sg03_fS:TQ5YQ!{K&mO1S:UQ:=Q7MO1S:VO2S:WO2S:XO4S:Y!t{'C!wZ$!'Z6'!$\R0!tu/5;!tN7!-~^$:[!u`&:ZO1S:\O1S:]O3S:^Q!xR%_!t=-^Q:EO2S:`!{k,:XQ:[Q2!#C&%9RQ!~4$:aO4S:b!vu4TQ4jQ:;!sN$tO1S:cQ:=!#q\'1S:dO2S:eO2S:fQ9yg03a4S:gQ:a!&5w$:h!wa'!uX+zO1S:i!uK'j!~w$:kO4S:l!vG09yQ:cQ:hO2S:mQ:j!vU,!sd,nO3S:o!uo&p!se-o!uo&q!uo-!sk$2~g03bBS:rQ2~!t2$a!tp&:iO1S:!+@W&:tO4S:u!v//g03cP!sS&6!wC$vO1S:wQ:TQ2S!x{$yQ:2Q!~d$dBS:xQ1eQ:0O2Q:d!s{%y!s0+!{h${!{,U1Q!z_=|O1S:}!wM%ePS:~Q:zQ7lO2S;0Q:=Q!+OM$S;1O4S;2!w30;0!zT@1Q!'bO4S;!xq%;4!u&&!s6'5O3S;6Q:oO2S;7!t5,;6!wo%;8!s:1EO2S;9!wo,;0Q;4!z`0sO1S;:O4S;;!vP:2Q!+Z2%;<O1S;=Q!sU%>!{7?2zQ9wO1S;?O1S;@!wa$S;AO2S;BQ:gQ;:!{&%;CO4S;D!z[3;@Q;CO2S;EQ1\Q1_O3S;F!ul&G!uX-F!ul&H!s:1!ul$I!ul-!sm$2~Q:rQ5SQ;:O2S;JO4S;K!tH1~Q6vQ1MQ7HO1S;LO3S;M!tE&N!t1-M!tE&O!s:1!tE$P!tE,9~Q6|Q5TQ:UO4S;Q!s@-xQ2S!#;t&vO1S;RO4S;SQ2TQ9BO1O3S;TO3S;UO3S;VO3S;WO3S;XO3S;YO3S;ZO3S;[O3S;\O3S;]O3S;^O3S;!vJ$`O3S;aO3S;bO3S;cO3S;dO3S;eO3S;fO3S;gO3S;hO3S;iO3S;jO3S;kO3S;lO3S;mO3S;nO3S;oO3S;pO3S;qO3S;rO3S;sO3S;tO3S;uO3S;vO3S;wO3S;xO3S;yO3S;z!$p{&>Q1rQ2;Q4>!-V[$;{Q;!+JG$JQ1?Q;{O1S;|g03f^S;}!#Hn%LQ1Qf1O1Q5XO4g03gdS;~Q;{f0O2S<0!%&r%rg03hFS<1f0O1Q6pO3O2i2I2bspB012I!$Le%5g03iCS<2!#Is&!%$S%6pQ6pf_!tw'pQ1!#~_&6pf0!$$go8:Q73!#w^,!$$@R8<Q8<!$$#2!#Xn5!$$615|!uM$!$:>$^Q5YQ3@Q5!%+S$2S<3O2Q7VQ6pQ<3!#i#5!#h|8kQ8FO3S<4!s='!#~#'I!sI-JO3S<5O3O3S<6!#h[%Q!$#Z&jSS<7!s\'m!#i7,JO3O3!t@,<5!s/'4Q8p!sB%MO2!#~\-!#iAB3!#~N,<8!#~i;<9!$8:`!$'7$!#pG'<:!#eVZPQ54O7S<;!#h@C!#d$C!#cS,!$F3\!zq+S<<!{ID5`!'zp,7!#dPT!#dB6c!/=a&<=Q1If4!#d&%!+UI%<>!#bh%4!#c<-3O2S<?O2S<@!#c?%5O2S<A!$7]+8!$K]%8_Q4kO!#z%Uf0Q3sfG!}96p+01^p!'sb%5<p+05=O8!}M/O3O6O8Q!%$-%\O2S<Bg03k?S<CQ6>O1S<DO6Q2;Q!#6&-;|Q!#5u'K!&J[$g03k`S<EQ!#Wn$MQ!#WiOH!s-&!#Wq1!#WiB!#X8&!#Wi-G!#Wi$<!~w$!#Wi<A!#Wi$<HO2O3S<IQ!#Wf1!#Xl'mp+05JO1Q!#WH@Q9LO3Q!#W>'J!#W>'J!#W>'J!#W>'JO1O4Q9NO4S<JQ9xO2S<K!#jN$!#9]$Q!#9N+Q!#9I%<EQ<JQ9zO2O3!#9C%IO2eQ!#\6+Q9OQ9{O4eQ9AQ9BQ9PQ9}Q;yQ!#9d,7;Q5TfEfEfU!#9b$f!+:S$J!w<$!#9`6!$Zg[NQ73!#46+!}0AS<L!tU,0!tU%1!s>$Mf0fG!$Z13fE!#9@3TO1S<N!}@%OO2Q7VfEQ<O!#9B2!#9?;mO3S<P!#9?,JO3S<Q!#8~'!$7j:!#yf%!s632Q4zO4O4S<R!$7`Z!+2KBM!uF$1O2S<S!$Kj219O1O3S<T!#5Y'S<U!#uifN!#u^4<S!$@M'S<V!t3DP!#8YC!$:6BN!ud4:O1!tR-WO7S<X!#8@Q!+423cf1!$J-$2S<Y!#8%%!$Wp%<Z!#8+%!sC$[O2S<\!#8+%!s8$]!#8+'!#8N$^Q1cf3!/?H%!#8#E:f0Q4u!#5E+fGfc!#7h,6!#7h5!#7HDQ<KQ1U!#3i$T!#3i>|!#3iA}!#3i/:1Q;x!#3i-6wQ5TfDfDf\!#3i%DQ!~:+E!#3i3<LQ!~C$F!~C5DQ!~$'D!~$+Q!$4RVQ<X!z3+<X!$b?J!/R=&fO2S<_!#zf%[!$Q{%!x9$S<`!$1L0fFp+05A!$az4!whJ!wG%~O2S<aQ6v!wsE:0!wsA:1!ws13Q;w!ws0yQ5TfGfGf[!ws&G!ws,H!ws<I!ws5G!ws+G!#6uKC!sD$_O2S<bQ8mO3Q8K!#6o3S<c!#6r<zO4!#6]~Q1!$oh%2S<d!$G%0<e!$DQ\!#57D!$Eo-<d!#52,f!tD-!#5:$!#58\Xf!%Tg$S<g!{D,X!$ZA$1_f!$~k,<]Q1cf2!#4p8!#4j1S<hf0!$@K0Ifdp+05BO5!{~ZaQ6x!{sF2!{sB3!{s15Q;v!{s0{Q5TfCfCfZ!{s&C!{s,D!{s<E!{s5C!{s+C!{s6!{75!s+%z!#Oz-S<i!#O}-!{L]8R!zg_!$KJ/!z/SQ!xy5E!xy%@!xy_z!xyF4!xyB5!xy19Q;u!#YT/!#9]6!wl'1Q8NO4S<j!#TWb4LQ<d!~9+k!wl,!#R;A4L!#Bm%8:!~|$S<l!#Cn&!#RAM!u`,<]Q1XQ8[Q1hQ8[!#@B$mO!+Ma:Af0!#P|:5=O4S<n!{u01XQ<EQ9O!#ut$<o!s4&:8O2S<p!wa69!wa1AQ;tQ76Q2JQ4VQ2J!''L&rQ6PQ2!#JP$!$3J'1\n!$'P&20000S<q!sJ%Q9<Q1hQ6pfFO2S<!$2`-<s!se<O2!&}?$1i2J1b!vU$J!tZ&2!tZ4!sk'<q!s]+!sX%S<t!yr&!$2&Ag03ljS<u!ycU96Q73!$Am,6!$_G<!t}$!ug,O3g03mNS<v!x]%!$_]0!uW81\!uW+eS<w!vy,EO2S<x!vy/yQ3<Q!$/4$<y!$1G&!vH,r!y{'!s<0x!$1R'<s!$1+,Q9@Q!t+/!}f4!#?J0!#O3/!#?\-DQ8IO3S<zQ<5O3S<{O3S<|!#?^5}!wn+!~IE!#_ME!#MtD<d!#Mt'!$DF+<~!t$C!#3@J96Q4LQ!#32,!#^QP!w0,<=!#L~%!%%D$Q<[O2S=!$Wl&4O2S=1!x@/!$Y8$3!s@%2f5O2S=3!#LxG!#3r=1^p!#M%,S=!+Zd/O4O6!zz8!~k%<y!#38<=5!{D,!{A$\Q6pO2S=6!{2,=6Q4VO3S=7!$i#%!sH%8!zg&=8Q=7!s2%g03mk!sH'!zpE!#ho,!zF+=9!zF,9!zFe!#f+P!#h9D!#em'!yf`=0Q=1!vk&=!#S+HAQ!xb3S=:!xe2!x]%=6!x]>;Q!x`-S=<eQ=<e!sk,!#:L%@O2!s1'!$,~%2S==!y;&!#:^0A!#:^0BQ;s!xg3!xA~!xAD!#9UV!#s:$!#9U,!xZg!wa%!w@%Q!#9u&!xfV!wr-oQ!wZ:BO4eS=>!w]-GQ;!%@=&<xQ1!$Qf+Q6>Q6AO2S=?f0O2S=!#l#$hQ<!$]p%=AQ<BO!%E_&5!#yS/!sk%=?Q<r!$FQ$=A!sk%B!sU+!xy2!#R{5F!#t>,JO3S=C!$^A&=D!#3:34!sS-!s/%o!#c\,IO3S=EO3O3S=FO3S=G!#3d1O3S=H!#KU78r!#KU/=I!#Fv&=J!$^2w_Q4LQ50!#gV'!#;uD50!#S'%<dQ51O3S=KO3S=LQ!$fx-O7S=M!#=2e8Q!#d$5!#TH,=N!t3a!#u9$!%A8&S=O!su+!$ax\!%u#'!{6%PO3S=Q!#J\+!vd+<dO3S=R!$uY$=S!wIN=S!%Gk$=TQ4LQ7!x+'!#8[T!s+$FQ!{}/!$jP&!$Nj$XQ57f0O2O2S=UQ<@Q<A!}i,!%K7$=O2S=V!uc&WQ1hQ8_f6O2S=!,eD%1hQ=X!}{&YQ=V!#eeI!$Zs%!#?q:,1Sf3!#?r,7S=Z!#4N/<BQ<DO6Q1hQ<x!#vd$=[Q<CQ<xO1S=\O6!u@,!#MA%xO2S=]!uA&^!s?$p!s`&_!uB+<p!uB&`!uP$]!sG&aO2!#Ml5G!#:40IQ;q!#ROB!#FtE!#QjU<lQ96O3S=b!#Qjk<m!#J4+!#Qm<Q!#QO5!#QD'H!vS8I!vS1KQ;p!#QA;!#Px1!#Pq/=c!s3/d!#P~D!ud$!#Py,<tQ!#N#'!#Mx/=e!s3/f!#Ey,f!#N,3=c!#N,6=e!#N,'=d!#N,1!t+/!yD3!#M5q!#LUr!yu-!#@9d!#L9/=3!w9/g!#F&Y!#Kf?=f!#F/=h!#Kf,=6Q!#Fr3=;Q!sJ-S=ieQ=i!#FP4JO2!#Ad:K!#F@3oQ!#As/NQ;n!#3D~!#3D?4aO3S=j!#3Do_!#3?[M!#3?7N!v`1PQ;m!#3?N_O2S=k!y}/l!#3:d!s{$!#6$,S=n!#35,n!#354k!#357m!#35+l!#352m!#35~!#35~Q!yf-!#35u!wA$o!#30wn!#30=p!#30E!sJ,S=qeQ=q!#304O!#30<P!#303l!#300YQ;k!#x[<L!#X:3r!#KR+|!#j}`N!%GJ+50!#E|%s!#H,'t!#H|C!#y,X!%>S$!%dL'O7S=u!#YDI!%e9,:R!$qa'!#x1[J!#j8$7cO3S=v!%;E,!0Fm$S=w!s5%:R!#wxB!%9V%YfHO2fH!%Mg%H!%JJ$7TO2S=xfDp+05C!#r40Q!#li':XO2S=y!s4'S!#627Y!yb1_Q;j!#TO8!tO%G!tO/zQ:]O2!#Sq${Q1XQ=A!}2$zQ:[O2S=|!#T^,!#T/4!$7~>!%3k$WO2S=}!%422!sE+VO2S=~O3S>0!sH'l!s/'G!sZ4HO3S>1Q!#TF$!$>=%!$Js+!tS,=}!s/%g03nKS>!%bS$3o4S>3Q1r!'c6,>4Q=~!tk,lQ=CO3S>5!t$-!$K';=I!$9r+?Q1rf5O2S>6!$K4-O4S>7!#UJv!#TY$!%2U'!#>DAe!#Uw/S>8O7S>9!#S|`!#3',!$'w%4O2S>!%SZ0!t0B!#UPD!#T{,!#3tQ!#3q?pQ4LQ>:!v\H>:!#4F1!#V]e!%vd':]O2O3S>;Q4LQ!#V>I!#V0$!so3[O2S><O3S>=!#VI1!#VMVi2K4__x!&L3$KQ!~Q24lQ8~Q8hO2S>>!#6-%1Q7aO3Q91Q9!&]X'Yf8O2S>?Q1Xf8!0V'&!%2V,:]O!&$y$hf6f7O2!sU%@!#TU'>@!#TU$>A!sV&!sh$O!%2y^Kf0fH!#W47Q=xf5!#74$!#W5$!#7>$!%2w/Q=[Q!#Vt0=y!u<$S>BQ!#V^&!#VS%y!wZ&C!#7Y7_!#7Y0`Q;i!#d=2!#75%?Q!#7&>!#6|2l!#d93H!#cR$>DO3S>E!#6/9!s^+>2!s+$4Q8FO3Q=C!#5_@!#EfD!|2]50!%BX$>F!#5A0!#4l$G!#4lk!#y1%!#4aI!#3u\!$--'!sSA!$;4%!#3ui!#3_$!vo+6~O3S>H!tWH!s[%>HQ=PO3S>IQ4LQ!#3b3!#IdV8i!#39+`!%vb%X!%>f%S>JQ1Xf4!#3333!#33&f4!#c5$>K!#3,+KQ6A!sC%3!#3&@!~v2f0fHp,1SQ=xf6!#Bg&6!~O0!#b`&!tW%>BQ=a!~D&^Q!~9:`!~91bQ;hg03oU!,_i'5JQ4;p+03YQ9F!#Bu+F!#Bu+!#3A%LQ9G!~O,!$HKT!&$@D!&#kIq!xe-!$I9D!&#k$!&#V'!%sw7H!w3%2S>M!#Fw0!$`'&9FO2Q1cQ9F!sg&e!#5Q/!#4n1!#4e+IO3Q8J!#~J4>N!#M6M!#LS-!|m@=!&c'+><Q=s!%wEK!|%%!uC&=v!#PE%1hf1!xj$Q1hQ:[Q1if!%p/%!&=00!$ll'fHQ=xfDO!,ew/!ss&>LQ1hg040k!,^l$9FO2O3e!%@r%9GO2O;!$>7C=|O!&:d'!$>48G!$>+0!$N'K:X!{N&!t/C!sT%a!$?=Ab!}+1lQ;g!#<?%1iQ1iQ4!#[[->OQ6EO2S>P!sG$!#op$^Q<G!$]s&_O2S>QO2S>RQ:j!#M6$!#<o-!%dQ/!#<:2o!$Mc7>S!#TON!$MQY!&#U,7}O2S>!$\u&S>U!%T~\!$MLA!#=8$!,i7'O7S>V!#ThI!#FC$!$N-$N!$\H0!&2Y&O3S>WO3S>X!#Fi&jO2S>Y!#yH$!#=Z$!#KN%e!#p-$>Z!#?%,!#ZP$DO2S>[O3S>\!}Y-!#UvOB012B!%j90!$]D%0!w2&]O2!$n\'1hf2!%T+$>^!$nf&>_!z%+f2Q!yu%`!uE$Q1iQ>O!#w3%!tz$aO!$OUC!s+$Bf0Q!-LW%\!$kT/H!%hQ%S>bO2S>!0>l$>bf>p+036!#;+1!{h+9G!tf&d!w,&eQ>PO2eQ5|Q6RQ4kO2S>fg042?S>gQ6!%i6^!$TS>cO7S>h!#:\B!yrAK!#M=/!xl%!&7r&S>j!{:Bi!$tw3!#;?D!$]R$4gO2S>k!#:i+1hf1!xE&lO2S>mQ1cQ>l!$s{2!%h+'!wh%2S>!#j[/O2O6Q1XQ>eQ>fO2eQ!#[j+k!$5y+f!#?y7l!#5s0pQ;f!#[g81hQ6EQ>RO2S>oQ:nO2S>pf0O2S>qQ!#[c'>o!y4&rO!#[cP=~!#Zq0DQ8lO3S>s!#K00!#=r10!s[1C!t&$UO2!#Kj%F!#Kj7S>t!zI+!#Yzx!$0F$!#IMI!#q:%d!#5C%8QQ5!#Ma%!$0@0>u!#KHv!{r%!#[H,!%i4A50Q5`Q!#93,wO7S>x!#N2`!#A\$:!$2'48Q!$2'+>y!t3aK!#Zx/S>z!#ZLf!u0%i!u$'0Q!#:/${O3S>|!#:4&!|:$}O3S>~Q!$2G1<d!uZ$Q>:O3S?!$6gN?!#kF%?1!sz,>|Q>YO3S?2!#NK1!#[,T!s+$!#Z}6!$2]$2!#My&f2Q1^f3!%ez%!$2k%?3!$c#-!&;u$!sU&6!%&g-5!sT%!#;]$\f7O2S?5!#3y/!#O<$D!sX$f5!#9x$?6O2S?7!vv%?8Q!#[]&>AQ1hQ?7!#40$?9O!%'>T!#[P+!#[N7>b!$3_$f>!#[R+O9!#;v/!#[M3!#6|%mO2S?:!u&&;!#[X1?:!u&&<!#7J7p!#7J0qQ;e!#[X2!#7&%?Q!#6w4!#Eg5<7Q8J!#Em,JQ8HO!%5S4S?=!#Eog>wO7S?>!#WU`!|I$!$:k'Q8P!$$5O!#C'>1!#C'$??O2S?@!z=0>lQ>`O2S?A!x$$!#=F%=O2S?BO2f4O2!#BaC!w]%!#</'1^Q>b!{-$O2S?C!xf&DO2Q>c!yv'>!#rQ1!#Vh0?;!#Vh-!yI:q!yI1uQ;dg043PS?E!sN+6EQ1u!%_F,1hQ9GQ:sO2S?F!#>1,dO2!#LX$Q!#CYx!#KF0!#CVd!#6t%!u>$GO3S?!#]lH?H!&@d,uO2!#CfKS?!sf$!#Ci$!#Ia%Q!#Cf,!tX%J!#W[$?J!t'%!yO0S?Kf0Q>bf>O!$zD/S?Lp+058Q?FQ?LO!$+-0!wI4!%DZI?2!#W@,!#:X'1!#M/+?G!#v@%!vT'!|rES?M!|c'!#WT%!#7c%0!#F\$?N!-8F$!#7f$O!yg&Q1hQ!s@$Q2dQ?JO2!&F[2S?P!v6$!%n@$!v8/!#WFE>rO1Q2~!#V87!%7zLQ2~Q1hQ<!|#%O6!#WyZm!uj&!tb=!sO&t!#WtAu!~81{Q;c!#^=HHO!$}a8?Q!$Py7!%5K+<i!%FL0!$+qe!#xf%NO2S?R!y~'!#Cd^!&\w$!sr+S?S!#VeI!#32$vO2!%H0/!#AhJ!{[/f0f1!$7S$2:!#AV$cQ:vf!#T[=f0fB!&X9+I!&Rl+F!&X4?f?p+057!-@q0Q1c!#?Q&w!#OZ+z!#8k7!%?60;2Q;b!$|J%@!uD$XQ1hQ7kf0!%B-$?TQ2:O2Q:|!#??3Q!#8YoR!yQD!#h@-S?UO7S?!#\>PNQ7q!#K&%!xh%|!$23,!x`F!-Oy0cf0!%{:$?WO2S?X!#Fb%1!vN/!xc2!$1o&\Q7kfB!w#&YO2Q?Yf@!#f'1!y1+G!y1,D!y1@S?Zf=!#Uc$!xp%;1!x{,}!x{7;2!x{17Q;a!x{/!#AD'?TQ;5O2S?[Q>!$_-%>p!s?'4O2S?\O!#z&J!#UC'>sQ>D!$0z<!#Uj'G!#yfe!#xgE!zV9<k!yqA<d!#Rq0?]!%'c^!{<%^!#QSf!#AA&;5O2O3S?_!#Q42>\!$`;+>WO3S?`O3S?aQ>Y!#>=,!#QBEaQ>}!|e&!tI24!tI%b!#QG1!#xlZIQ!%BW&!#I&$cO2S?d!#P|-!#rq$!#xm-;5O2Q?!1W|%?8!s;&!,WP%!#P%F!#?j'Q?Yf6f>f@!#dS1!}+&!#OZ1;0O2S?e!|E&fQ?<!tQ&;!|E$e!|E&g!}M87!}M18Q;`!#_~8!&d|&Q1hfH!#3-+E!&jG@!#3~$h!tj$f!tv$iQ!#`S'?h!ti&j!~0-!~r4?[!$jo,Q!~\?!#?|50Q=G!~T=>5!~I?!$ibD!$9xD!|o-!sH:!$98O!}[W!}E%!$7@O!|U4!#ZvT!w\0>>Q!%F~,!|H%S?k!$6i%!|Q+4!|Q%!yz%5f6O2!#ZI$lO!$&F&?l!#Zu%!sS$!|i?!#Yr=!#Yl:?Yf5f@p!%^+9!}3'!#Yo0?f!#YY-!|r:8!|r19Q;_!#YN2!{}&?Q!{rD6>!t=&?!{r=!{P+>E!{a/=D!$D:8|!#:qd!#9?a!zb%!$25I!$2#$!zb2!#GlM8iQ?k!z4,2!z4%=!/Te%=W!s;&!yt9!#G{,!#7P+@!#GJ1!yA&!#YF1f!#YF/!yA9!%:^0;;Q;^!xt/!#On=L!#On%7n!u1%!$$a@!%c[1?!#wO$?m!#Oy-!yo%g044]!$2W7IQ1hQ9H!#7j%nQ9J!#ZV^!#6$-!#Z:a7qQ4NO3S?o!#Z/Ho!&Ff,m!#Z/M!yf$IQ1sQ?W!#Z+0Q2:f1O2S?p!#Z+%p!t$%!#vi1!#H[$!',M1!$3E'I!sb%9I!sb&e!v}I!ua@b!#Z2+8cQ?o!'nIUf0!x`$Q1hQ5=!ub&0O2S?!'nP/Q?Y!'r97?n!$21$61!$21%I!$21/J!$21G1hQ<H!{MG<I!#X20!}O&!#YEK;0O2!t6H!sT%:!#YJ@;;!~<1>Q;]!#RA~!#RAB!{Y%82O2S?r!#Jt'sO7S?!$94I!$]N-;<!#RAb!tX%uO2S?v!%VK$;<!#R9??mO2S?wQ?m!-x02Q!#QP+:!#QP';=!#6r7>!w\1DQ;\!$6v+>OQ6KO2S?x!s7$XQ1^Q<I!#b?%y!$6S?!$6,i?s!#OMD!$4\J>XQ!$3x'!$3j5JO2S?z!#ej,!$3gh?uO2Q!$3A$>`!$3//!t?${O!$3/O?w!#<g$mf<!$2g:^Q9J!wi&|Q?x!$2\&U!$2\$?}Q>gQ6K!#:L^!$28p?zO3S?~!}9'@0!#7lA~!$28U!$2,4JO2S@1O2S@2Q1cQ@1!$2,5Q!$1x8?|Q?}!$1x/;C!|u,B!|u8D!|u1GQ;!%g]%Q1hQ6KQ?|O2S@3Q1!$2'1KQ?yO2S@4!$@b$@5!#[^$>q!}17!z8-!#y{=!s/%mQ8HO!&0[6!#[3M!xk:>vQ8P!$@<\TQ!#Zz/!&kJ:V!#Z<G!#q7&?`O3!#Y51?~Q>{O3S@6!#GrS!s+$A!~V0B!'&[;Q4[f!+B_$f5Q?cO2Q4lf7!xR,1hf2!#qw$@7Q1^f4!}s%@8O2!#{V&!sJ&JO!$+6%!sG%9O2S@:!#3FC!'%n<!yy'1^Q?m!#{u&@;!z%$Q!#{u&1cQ?mQ82O2Q>bQ?mp,1Sf<f>!#P/11hQ@3!%6F$@<Q<CQ@3O1S@!#ZP6EO2S@>!{7&?!#ZP1@!&/t%@@!|V8!%730;HQ;Z!#ZP5@5f0O2S@AQ!#Ye'@4!s~&!%EW4!},/@5!#Yf$!%EM?1rQ!$:<O!$8c[!$86H!#@M+@CO7S@D!#;wC!$7KC!$6vg@6!%-0$@EQ4LQ!$66I!$6$$!}J2!$5rl!$5K0!'IY%?4Q!$5$7JO2Q?6O2S@F!{z%!$4s,@FO!#YtU!s+$!$4h;!|k&3f<p!$4h:@<Q@!#Z#4@?!#Z#-!|I:H!|I1IQ;Y!#Z#2!|?&?Q!|4E6>O2Q=@!#D0=!$4Fi!{:%G!zN`!z@%!$4Fy82O2S@HO2S@I!y[0@1Q>`O2!#6M%!$49P@;O2Q?w!#6n'!$3s1!xu'!#Y[0@?!#Y[-!xu:!%Bx0;KQ;X!xP0!#Y\A!,qs$!$'wA!0ua'!s0$!$'w$K!$'w'KO1Q5SQ?m!$'o0!y_&!$5R-KQ24!&mh+Q9JQ@3fI!$57x!#K00!sM<!#PhK24!$4LN@!#V^$!#YF$uO!&/Y/!-AZ$!yO/S@Kf0!#O_$!$490@Lp+057!vH$!$49j@6!#Y,+?~!$49+50!$4-R@!$4-5f0!#HZ%NQ?O!#@{$@!$3t%f1O!$3s4@O!up$!$3sW@4!$3sg5SQ<I!$3k2!}H'!#YTLEO2Q!&EP%!$3s?;J!#YOA!%EK0;NQ;W!#75y>vQ4}O7S@P!#>]e!#z]+LO2S@QO3S@RQ4LQ!$M/'!#7NhQ4[f2O2S@S!#im+1!tC&TQ1hQ?A!$8C$!#7FK1hQ?C!#Hj$6w!#c-$>bQ7}O2!$DK:!#G%19~O2S@U!tS&V!#G%2UQ6vO2S@W!#7g7!%GH0;OQ;V!#zS7p,1S!t0&X!#G5$YQ!#G5$6wO!#y=>!%c],!#xTD!%aYD!#x2~!#4O$RQ!%0La6vO2O3S@Z!#EL1!#xF_!%_S3f3!wU$Q!%_;&=Y!#[O%vO!$%\K!#Du$Q!%^f1!#D<1V!#D</!y\9O!y\1PQ;U!#D<3!yF%?!yF:!#<k=!x4]7!#JDH!%ec$!wv-!#[ID!wL+0!wL%74O!#|G&74!%#g'0!wT/!+_N:!#BT1V!#BT/!w59!%Ie0;QQ;T!&;G/}Q5TfFfFf!#Hb%f!yb%JQ1rfG!&;G;H!&;G4F!&;G'F!&I1a!%#d,!&I1H7^Q!&He0Q!$~[0!&9bP|!&9bEU!#;`AQ!w<1!&ph'!&Z7/!+c[+!$Sg$!s0'fW!#`0&!sB,!#@I'!&]3&!wa;!sH&KO1!+4D4!sv,!wq&!s80!#F\x!#F5F!$wd-oO!&U-,@[!&?q1!#xhJ!&O,$qO2S@\O2!y42!vC/p+05;O!&N{ZKQ2S!yDE;R!yDBSO4eg047C!yF%O2O6!s$qg047dS@]!tD/!&x\%{Q;zO3O4S@^eQ@^g0491!s?$!tq'KQ<JO!'6%&;S!s/'!&yE&!&yh'!&z,'!&zJ'!&z}'!&{S'!&{p'!&|5'!&|k'!&}g'!&~G'!&~w'!'#<'!'#Y'!'$q+!'&F'!''V'!'+F&!'+c+!',S'!'/''!'/[&!'/x+!'1@'!'3F'!'3X'N!sA4!&}M'!'5f'G!sJ4!'7O'!'8c'!'9C%Q!'9n'!':A+!':t'{!#3/&O3!s$qS@_f0O4Q!xr+KQ<JQ@_O4S@`eQ@`Q7j!zz$!+~h%5NQ62O2S@a!-&X<5NQ63O2S@bQ66O3S@c!sG68O2S@d!,lG1S@e!sQ6YO2S@fQ6]O3S@g!sG6_O2S@hQ6aO3S@i!sG6dO2S@jQ6eO3S@k!sG6gO2S@lQ6hO3S@m!sG6jO2S@nQ6lO3S@o!sG51VO2S@pQ1QfH!u@%q!sl6:O2S@rQ6?O3S@s!sG6BO2S@tQ6FO3S@u!sG6HO2S@vQ6LO3S@w!sG6OO2S@xQ6SO3S@y!sG6TO2S@zQ6VO3S@{Q4<O2S@|O2S@}O2S@~O2SA0O2SA1O2SA2O2SA3O2SA4O2SA5O2SA6O2SA7O2SA8O2p+01SQ7jQ@cQA8p+01O!s4$eQA7p+01K!s4$gQA6fr!s1$iQA5fn!s1$kQA4fj!s1$mQA3ff!s1$oQA2fe!s1$qQA1p+05D!s4$sQA0p+01G!s4$uQ@~p+01C!s4$wQ@}f~!s1$yQ@|fz!s1${Q4<fvQ1OO4!s$=!vB,!{;$Q<!&th&N!&thP!&s?%!&tp2!&thB!&u7&>b!s/&?mQ!&t01!&u3'!#:<&!&t0P!#^;C!&t0&A9Q9~O2!~11@b!v3&A9Q9RQ9jO1SA:!sL4d!sL1kO1SA;!sL4f!sL,:=Q6\O1SA<!sL4h!sL1`O1SA=!sL4j!sL01YO1SA>!sL4l!sL1eO1SA?!sL4n!t@1!u4$@!sL4p!sL-U!sD4r!ux-x!sD4t!sb-c!sD4v!sD,;!tF5x!sb-e!sD4z!sb-A!sD&4<!#JR$!s$9SAAeQAAeg04:EQA9!{S%2LQ5dQ1rg04;SSABO2SACQ!-hn$ABQ5YQ9~O4Q2LQ!s=/1_QA:!s=567QA;!s=6XQA<!s=6^QA=!s=6cQA>!s=6fQA?!s=6iQA@!to6UQ:U!sT6!wl$!s=5AQ:c!s=6GQ;!t&66NQ:e!tA6pQ;AO4Q2TQACO!#=J?SADO3SAEeQAEQ7jQ1IQ3`Q1!%;d$1!+|37!s%~!s%C~O1O1SAFO1!s$=SAG!sE?!s$ESAHO1SAIO2SAJ!#hG$1!$/Q&65O2SAKQ1cQ65Q!sJ%LO2SAM!sM&5M!v[$!#7?%5wO2SANO2SAO!sn/fJO2SAPQ1cfJ!w+$1Q1}!tJ%QO2SARO2SAS!sX0!t9$TQ1cfI!sX'!'Mt$AUO2SAVO2SAW!sX0HO2SAXQ1cfHQ1MQAFO1SAYO2SAZO2SA[!sS&3sQ1!2Xx,!uJ%\O2SA]!uq0!,?7-A^Q!040/20O2SA_O2SA`!tR0GO2SAaQ1cfG!tR$GO1SAbO2SAcO2SAd!t01!%C4,I!%C4&AeO2SAfQ1cQAe!$^}$AgO2SAh!sb6!'/}-C!+E1%O3SAiO2SAj!sj$i!#tM$AkO2SAl!sj06EO2SAm!xK$E!v#&nO2SAo!uJ0FO2SApQ1cfFQ!wu%qO2SAr!t^1mp+05L!vL%!w$$!s8+Q!wK%tO2SAu!tO1>O2SAv!tO$>!tO&!yX$x!sM1KO2SAy!sM$K!sM&zO2SA!#B+%A|O2SA!vH$~O2SB0O2SB1O2SB2O2SB3O2SB4O2SB5O2SB6O2SB7O2SB8O2SB9O2SB:O2Q7jQ3`QA!$ND&!0:f'fp!%Bp%9O3SB;!#Tz/!$ETa!0@qJ!#s[,!ut$B<!#TG&B=!$D[O4h!#sW$AIO!$DG8!0@4$!ud+>!#T>/4Q7jQAMQB:!s/$KQAL!uxc!$>;V!#Yv$!#7Q07|O1SB!3Mm'SB@O!+$\$!'4s+!&qB/!t/@K!$Cl+!#gG+!$j@$BA!#bO&!$HrPQ1XQB@f0O2!&Gy&!+_F&6!zX$B!wV;^!'rB$+03=!$Hq2O!$Lh~!$Lh<!%U@0!vqIBAQ5`Q!zu+!$LOUXf0!%SL%Q1cQBB!{%=!w0$!vT$O2!v[;!{1&OQB9Q7jQ5MQAN!~V25O!'|}'+02[!wC~!wCR!'{k'!{6LNQ5`Q5y!wCa5N!wC&f1Q5w!wB:5M!vS>!w;&SQB8!s/$PQAR!w;21XfLQ1aO2fLp+05E!w<:!$E}9AQ!%/p+3Q1r!+[_$!%/x,!$FC4FQ8mO!$FC?!'>jC!s603!&ZF$BC!+9VF!$F>:PQ!'-`G!xb@!'?H$2O2SBDQ73!%Q\,!s}C!$G{;!'/#/!#:OLQ!$/+'SBE!#vTW!#}l7!zZ$3Q!'/f$JQ1rf3f!+GW$!+Jb$!%KC$_f!,nZ'cf3!t[$!#vcK!#~0%SBF!+I\'L!+IR$!0,+,5NO1O2SBG!'&G,Lfgp+03U!{%%8!{j6WQB7!s/$TQAV!#3Sx7W!#;91P!#:QR7\f1O2Q!0]56!}a%KQ1[O2fKp+05F!#5w~!#5w,7Y!zCXU!$_C]7]!#5N&AU!#9j<1YfK!v':!xc&[QB6!s/$XQAZp+05>!vD01!$|m41!%=`6!ve+!'KeD!'JVD<V!vkVY!~0-HO!&A[Y<YQ<\!$Gk$AYO!$]WA!'G{2Jffp+05?!'491!w-%]QB5Q7jQ3sQA\!#ID2u!&zf-2i!zt>!wY8!'$h+oQ<{O3!wd=!%BC-<8!&=j-!#9;33!'Q#%!#8~\!x&A!$-i'!%bX$y!%bX-!#CP6!#9fV!t2$<S!%`j5y!&0%L!#HdD<S!sr3B=!#9JY!#9A31!$+K%56!17s'!s:&!,;l%<?O2!%4G'!#EV/!#9AC!0]Y1fJ!zE1!{3$p+05@O7!{86`QB!s/%^QA_!#N1~!#N19!&TV$!#Mb:P!#LzU!%|x%!#M#'!#9[94w!vR-f!#HR~!#HRM5`Q!'Z;,!#6>N!,+x'!#HRUcf0!'Wz%!$IJ%0!#:&9!#6#/f!#:$7dQB3!s/$aQAc!#HQ2cfIQ1fO2fIp+05D!w;~!w;/<W!#=nWb!#=n]!'Uo$cf1!sm$!vj8AT!u|8!ve&hQB2!s/$fQAg!ve4!#`m/K!#`m&BI!$Cm$BIfA!vy~!vy/!%__/>U!vGU>]O2Q??!#A0;\QBI!uI8!vF&lQB1!s/$jQAk!vF;!#cQ-E!#cQ+BJ!$g`$BJf?!vNp!$}:,?s!v2P?vQ@H!v'?J!t~8!v'&oQB0!s/$mQAn!xbc!%XM+>j!#a?PZQ>m!u:5Q!#cf~!#cf;!&&I$!#[dX4hQ!&&&$!#[V8Q!#cI7rQA~!s/$pQAq!zO3XfH!#W%$!&?H%!#W%E!'Ul<!#C}@!#U}H!+}Ca!#UV$!'-]'!srD!#UV;8WO7SBK!#BX+!#T|_QBFf0QAXQ6nQ!#SD/H!#SD,C!#SD7uQA}!s/$sQAt!#3V5m!#TF%Q1qO2!s5,p+05>!#6r~!#6r,!$A#/BH!#6rT@\!#:;'Y!#Q'=\!uU,!uaB!vZ&xQA|!s/$vQAw!#4,l!#I1E!'3h+!v'HSBL!#4Z+!ua%?!#jD7SBM!#4e~!#4e<70!#4eb?B!#4eO{Q4<!s/$yQAz!x&m@0!#91R@2!#91~!#91N!%1B$!wJ_@1!wJL!$:5@O!$:9&!#zU%g04<aSBN!$:;%O!$:;P!+_<%!$:C2!$:;B!$:b&Ae!s/'iQ!$:;1!$:^&!#}6+!$:;O!2fj'!s0$!$:;$L!$:;'L!$:;+BOQ9iO2SBP!#qj%P!w/$!$,71BNQBOQ9jO2SBQ!sO&Q!sO>kO2SBR!sO&RQ5w!sO;lO2SBS!sO&S!#hU$!sO8mO2SBT!sO&T!#aa$!sO8nO2SB!+p4%BU!#^E$!sO8oO2SBV!sO&V!uC>pO2SBW!sO&W!,U7%!sO7qO2SB!/l{%BX!#Le$!sO8rO2SBY!sO&Y!&6R'!sO5sO2SB!4>%%BZ!%$V&!sO6tO2SB[!sO&[!uC>uO2SB!#:T$QB\!w7>vO2SB!#e&$QB]!vf>wO2SB^!sO&^!tI=;?O2SB!+<:%B_!sO'!$<B@O2O2SB`eQB`eg04=kQBOQ!$<A$5\Q1!vg$aQ5g!+rQ%9iQAIO4SBbQ2LQ!s@0j!s@&c!s@4kQ5wO4SBd!s@4lQAQO4SBe!s@4mQAUO4SBf!s@4nQAYO4SBg!s@4o!tP&h!s@4pQ20O4SBi!s@4qQAbO4SBj!s@4rQ7}O4SBk!s@4sQ82O4SBl!s@4t!tP&m!s@4u!u`&n!s@4v!uF&o!s@4w!st&p!s@3;?!s@&qQ2TQBaO1SBr!#4k>O3O3SB!{S$teQBtQ7!/s`$!yW'!#5,'N!#5,'N!#5,'N!#5,'!s0${f0O6SBu!y~&u!%dx&BvpB112!#8K$!t&Z!%R;$!t/%!$ro%Bw!~o&SB!4$o%SBy!t2_~!t,%z!t,&z!t,+{!t,'|!t,^5S!t,%}!t,&}!t,+~!t,&C0!$6m$C1O2SC!~%$rg04?:!t2,f0O2QBvepB0124Q7jQByQC!sO&@XSC3!tT,!sR%x!sR/|QC1Q1rQC3!tq,!sM%{!sM-!tV$!sM&!u6+!sM%~!sM'!#>%+!v12g04B6SC4!#=l%Q!#=lPL!s-&KQ!#=|/!#=lB!+Ey&B!s/+!+vs3!#>^&!#Lk+!#=lO!xND!#=l&C5!{o%3SC6!xX%C6!&kg+!{l6C4QC5!{G-3SC!4`p%C!4`p,!s_=~!sZ%!,&l%C8!sZF!zI$3SC!,bV$QC9!sZ1!#8f+SC:eQC:eg04CA!x@&P!x@Q!x82!wq+!x@B!wu+!#aZ,J!#aZ%!sA0!#^U-D!#^U'!xl3G!xl0M!xlS!0Do'!s0$!xl%M!xl+M!xl+Q!#7512{Q2:!s=6!+fV%20!sB6~!s=85S!s=%!#7t,2SC;eQC;Q7jg04DPSC<!$cy%O!xS$gg04E^SC=Q2JQ:EQ2VO4SC>O4SC?Q1IQ!sU3Q!sP%;M!sP&@O4SCA!sP>:F!sP&BO4SCC!sP?^!sP&DO4SCE!sP?o!sP&FO4SCG!tv?6!sP&HO4SCI!sP?!tv'JO4SCK!tL?!+y7$UQ2SO3SCLQ4!s^$MO4SCN!s^A!+y^%!&og%3SCO!sc&PO4SCQ!scE!'Fh&_O3SCR!sc&SO4SCT!scE_Q1YO3SCU!s^&!s'$W!w-A!sP%XO4SCY!v\A!sP%ZO4SC[!v\B~Q6zQ6|O3SC\!s^&]O4SC^!s^E|Q;LO3SC_!s^&`O4SCa!#;Y%bO2SCcO2SCdO2SCeO2SCfO2SCgO2SChO2SCiO2SCjO2SCkO2SClO2SCmO2SCnO2!%&W/1!$v8$XQ=?!%_X$CoO!%Gp'jQAvQCo!#^t%BLQBM!$Kk/;O3SCp!#Tx~!#Tx9!'iT%e!#TxZ!%5k$B!%&f$!1dtA!u_+q!#U81!'fm'!#9G&!%6/$C5!'fU$C!1n^$O!%'}&Cr!t=,O2eg04FjSCsQC5Q:EO2eQ2Jp-0Q5j!xx&C>O3g04H5SCt!yA0b!sG-SCuO4Q!sl%CuO2!'P$,101eQC?eQ7jQCAQCnQ!,~F&!%8U%XQ@X!xb&v!#`k~!#`k3!%/o+!#\9Q!w,'f1!%/^%!#Z#5!zN~!zN=!%2l$!zN+SCw!zQV@T!wT&x!uM7!z<3!z46~O2SCy!v9&!z4'y!%3F$!t$%zO2e!yD&;M!z27@O3Q!z,;@O3SC{!z,,{!z,6A!z,%CQCm!%gW,pfJO2SC|!#3w/!%`^%pfKO2SC}!$/\$!%iL&!#4-&!#C0%|O2SC~!uI'|!sR,SD!-0U&1!#pn'!'\o~!'\o^!$3[%!+6U&SD1O!'\rh\Q!+5|ML!+5|9cp+05Ap+05BO6SD!%Ng0D3!#tz81!',e4m!$?,?!+GB,!$L:3!,^eG!#sx<!1nG0!sdQ!%kdA!,_5$!$:]M!yK/!$:hEl!$:h+!#3I'D4!%b#]!$L3:rQ1If4Q!1p,$!$L&$!%as$3d!$9}+!+t0%!'cX$Y!#;g2!yt>!s+$!,Wz%!s+$!%xT%3sp,1S!z8;2kp!13G%5A!%au0O4!~M'\O2SD5Q<CQC|O1SD6!#<e7:8O2SD7!sU&!s3$9!uA&D7!#3:-:!#5]+:F!#5]6B!#5]=BO3SD;!#5]'D;!#5]5C!#5]$EQCl!#4t+!'Aq'K!']h,D<!'D2%!tw'<!'Di$4kO2!#:[/1rQ!&_<-!'>SO!#z/P!zo?!'J;$!&}q+D=Q4}!$6KK!&{u$!'Hd'!$ICY=!5$^'Yf2O2!%t\$!#>X&!'=;%2!zh@!$Pa%M!$Pa$M!w]&M!w]/>!$72$H!'cp2!wX1!'i=O!wXE!'giJ!'M>%e!vge=!2XI%f2!z5,!vYFQ1YfM!vY$!vG:!#@/7:XO2SD?!{W2?!tH,!}M-^!}M7D!}M>DO3SD@!}M,@!}M6E!}M%GQCk!}M0!&vE'BI!%yN&D!%Y\$SDBO2SDC!t{'!&wZ%!#3M$D!x}3!&2dO!%]+,!#@'E!|fE!%\v'SDE!y$[@SQ!,-<$1O2SDF!v@0@7Q@9O2SDG!v8&H!yAG!$@$0M!$@$&D!$@$%DIp,1SfCp+01f!yY1SDJ!#?[5!w%P!&~^,!#>OQ!'=k%DK!}GJ~!#=S1LO!&6Lb?@Q!'B|&4!2ec'DM!zG'G!zG,!wKA!#<w-!x=%DI!w?13;O6SDN!}uEmO2SDO!xl&P!}x,O!tZ,O2SDQ!}{+o!}{7F!}{>FO3SDR!}{,R!}{6G!}{%IQCj!}{0!&]K-L!&]K+I!&iS@DS!&]N$D!&h@$!uK,!&hi$!#<v$!,mo%!-I?&L!s{$!-I?'SDUO!$g=&EQDUO3SDVeQDV!,nh&j!u`$!$63$!sL$K!s:-3SDWeQDW!sS'gp+05P!sS-J!s:-3SDXeQDX!sS'bp+05Q!sS-L!s:-3SDYeQD!0uj']p+05R!sS-P!s:-3SDZeQDZ!sS'Wp+05S!sS1!s:+3SD[eQD[g04I?SD\!2vP15TO1O1O2SD]O!#Kh&3@QD!4jx$D\Q3FO1SD^!sA'GO2SD_g04IdSD`!x4,T!x4,Q!x4Ba!x4$!{G'a!s1+!xJ%b!s4'!y9-V!t',S!&c^D!|t1g04JUSDc!0f<1DdQ!2oz%\!s7&e!s4&61!sg1SDfQDc!0j+1DgQ!2nH%\!s7&h!s4'~!se3iQDc!-LP/W!'V-+fTO2O1O1SDj!-ae%!v4%j!v4,TO2SD!ty'5|!sp0Y!sp-V!sp%!-_'2000QD!%9|$!tw%lQ3`Q!t},}!t}3mg04KFSDnQ1_Q3\O2SDo!#9`$!vG&p!xz'!$+B%1\Q3]!sl3qQDeQ4<g04KnSDr!sr%f1O3pB0000i2L2HapB012LSDs!sS%!s~'!ss/!sF$tQ!t\%!u7%uQDp!u7$c!v>'!tI1v!st&!tD%5Y!tD,!t>'w!sH'k!t61x!t6&1eO2SDyQ!ua+1e!ua+1f!t>3z!t>01e!t>5{!uV01fO2SD|!tI1}QDc!{T&_!{T,\!{T1SD~!+#H,E!$[>$!s|&E0!s1+!|u$E1!yI,!s~%a!s~,^!s~2E!|W3!yW3`fY!}l-fYO2Q!}`-f[!}s%E3!z74Q!-U41a!zp-^!zp&!xE$E4!{g/E4O2Q!{\0!sm1!+HJ,f`!sm-!{d9!#8Z%bf_!#8Z%SE5!vZ05O2Q!vO3ifdfa!#92-!s}7fb!-D&$E6!u406!u421hfd!sO&7!tq8!z5$2SO2SE8!z5,!/Mw$c!xB'!z50E9!z502S!z54E:!sH&E!19|-LSE;!t>&7lO2SE<!t>,!s7%=Q7u!t91>!t907l!t95?!sH'b!t91@!|`'pO2SEA!|`-p!|`,q!uQ3B!|`1p!t>5C!|`1q!#381EDQDc!-[o+j!{`,g!{`3E!-[r+SEF!x40F!x42!sv+l!sv,i!sv3G!sv/H!zN<fk!sj,h!sj3!$e>$!tU'IO2QD|!yc0m!sc,j!sc3J!#3g$EKO2SEL!tH3EG!uY0G!zg5n!t&,k!t&3M!uF8`QEK!s|%EL!st,!vL+o!sw,l!sw3N!vL/O!vG5!0}T0EPQ3oQ!#=@+!-721SEQ!&LU'!#_56!s%4!#d>2!+8G$XO2!%2Q04Q=}O3SER!&QO-SES!sf&ES!#dk+O!,[6>!#dt0:!s6'?Q1rf8O2SETf:!+7H-!sI,!sY,!sS$7O2SEU!sI$2!t&83!s626!s_&9O2SEV!t&'!t8-1!tw@>6!sW1!tg,!uH9!t}2:O2O4SEW!s_-8r!tO1!#guGB!#^BT!&Zo%!,=N&7|!z7$!$^/I!$WaE!-{J&SEX!#UVN!t_%B?!+D@0!t^C!uvc2!/f2$2SEY!uynt!sr4P!uDH!t%?EYQ73Q!'CaLG!v8a3x!-;L,!-`:8<O6O7SEZ!tY~!tY$2\!tYD=!tY%[!tY~!tY$6b!tYD>!tY%\!tY}!-Q^'!tQ;?!tQ%]!tQC?S!tsZD=!tI;@!tI%^!#a0O!+cI0!s$/!#sDWKi2M4__x6!s4$Mi2N4__x!3Gv$Ni2O4__x!sh%Oi2P4__x!sp%Pi2Q5__x1!#B1$Q!s+$!&ah/i2R4__p!-O6$Ri2S4__p!+BU$S!#<UP1XQ1\!#9r$_!#>^'f:!#=S2!#^2%f8!#J{$<^!#>K/!#X$$9f4!%jQ$E_f=O2!s0&?!s0+A!s0+C!#@s$2:!tG%a!#nF+9O2fF!#A9'1hf9!#\=%!t>/!s+P!#vZ<K!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!&d-/!s+$R!s+$S!#o`$oQ1[O2Q3fQ3mQ3qQ3z!#B6%p!#B6+m!#B62b!#D3%cQ7kQE!/5p$SEd!#LJ%Eb!#Z32Ee!#X/+!#BR'!#Y$&p,1Sfifo!sr$eQ7mO2f2fKffp!1k1&Q!$qO&3]p+05^p+05jO!2jQ$;i2T9__sat590!#g\$Ti2U!s9+!{R%Ui2V!s9+!{_%Vi2W!s9+!$rM$Wi2X!s9+!#yv$Xi2Y!s9'1!,@6$Yi2Z!s9+!&5:$Zi2[!s9+!$%f$[i2\!s9+!$ox$\i2]!s9+!'2Y$]i2^!s9+!u4%^i2_!s9+!u4%_i2`!s9+!u4%`i2a!s9+!u4%ai2b!s9+!u4%bi2c!s9'2!u4%ci2d!s9+!u4%di2e!s9+!u4%ei2f!s9+!u4%fi2g!s9+!u4%gi2h!s9+!u4%hi2i!s9+!u4%ii2j!s9+!u4%ji2k!s9+!u4%ki2l!s9+!u4%li2m!s9'3!u4%mi2n!s9+!u4%ni2o5cstr!sH%oi2p4cstr!s4$pi2q6heq_pl!s6$qi2r7heq_!sG'ri2s!sG%m!s6$si2t!s6$lk!s6$ti2u!s6$s!&uh$ui2v5heq_D!s5$v!&@C%!,o9$XQ?[!#kN%!&aQ/Q!$9$W!'V:J!'MO%!$@PW!'Uk,!#iZ'!#3~3!$xC+7kfG!#Z&%fO2QEff!%X92DSfBO6!#mK7;0O2SEg!#j{0Eg!tG,!$9H,6!#mE6H!#mE=HO3SEh!#mE'Eh!#mE5I!#mE$KQCi!&yy/1^QBJ!#x<&Ei!s?$!$9Q1!sK$!$Rx4F!%2O+Ej!sh+k!&d#$!#ok%El!x|&!#n`'EiO2SEm!ux'i!sU,SEn!#y?~!#y?S!&nL'SEo!#y?]!#y5'@:!#;M3!#xw=!w0+Ef!w%%p!%6R$Epp,1SfA!#xx6Eq!#xxb@!'F4C!#xYJ!&kC$!#xY+Er!#xYc@IQ!#xG'@:!yO,!vsA!#>@$!#xG-Ep!vf13;!'/v0SEs!$61$Ei!$5Z$EtQ<CQEiO1SEu!$617;EO2SEv!sU&w!~@,v!{u1x!~C+!$6-7J!~C>JO3SEy!~C,y!~C6K!~C%NQCh!}$$!tv'7;!t`%75!tX&!sA'U!#dG%zQ!3;m%4LRSE{!tP+1QQ7;O1SE|!&H4$4VO3SE}O!&h2,!#8&T!'2gg78!yp+~!sVA72!#8q0!#8sCQ!'2Y3Q?B!02+$F0O2SF!39$%Q?B!#gm$4!+=i=;O2SF!/=Y1jQEzQE}!vb&!v_4!#ZY$!vd,!uS@7!v'$1!#O0'!uO9QEz!,\W0g04MRSF3!xX+!03d%!$QujE~!$QKRF1!#<j4!$Q<~!$Q<<!'M$%8!,Fc$F4Q!$XrdF0Q2d!#?I;!$QL1!y-&5Qg04NgSF!$l8'Q5!#h,&!,$b&dO2SF6!-oK+F5Q3@Q1Xg04OASF7!s`+!sX'94Q!1s/$5t!-oRc6Q4LQ5!z9DF6!-oJ2SF8Q1!1m4&7;!1m--1hQ7;Q<NO2SF!+84$+04Sf1g04OcSF:!s[-kQ1<f1O2SF!|r$<Q1cQF;QF9O2SF!#Qw%!s<+!s~%!+:h$O2SF>g04PJSF?QF<QF=!sO31rf!#Tk$4Q2dO1SF@O2SFAO2g04Q3SFBQF<O1Q5[!#:9%1c!sY/!s4$!wU$BQ1c!-nt$!,36%!-n[%SFC!tz$;!$,>%!u9%DQF9QFAg04QQSFEQ!#UE5h!t60!s19h!sS&!t%$g04R7!s7%g04RZQ1h!t_&4O2i2w1m!s]$wi2x1n!s1$xSFFQ7;Q7!tk'7;O2Q<NQF@g04S>SFG!z+&!s%%3@!z2$!tZ85\!sj&3@f0O1!#J;%4SFH!zE-SFIOBO<O6f0O4QF!$d~$!~?6!'+}[!#6??8Q!,RfL!'68$F4!#9A'!#:g`N!tI0SFJ!tLG4_!tL+SFK!#B1H!ws'!|J%9!&-M$c!/yr$79!{}+Q1IQ9>!%lN$4!2-U$FL!#B64f0!}3&3O2p,1Sf1O3SF!&fs%i2y3Hx!~O%y!x^&!1w|%O8!%<]2Q!$fN$!#<I$N!#Al'Cr!#<F-Q1IQ!#@/&Q!#@&0FNO1g04ScSFOQ1iQ2S!-61%!#@9%!#Mm%!#B0/CLO4!#BX4M!#BX=MO3SFP!#BX'FP!#BX5N!#BX$QQC!+b_&!$`5+!#Me,C}!+bn,FQ!#Bl1\!sC/R!uh3PQ1Qf0O1Q!ub%!$r;'\O2O1SFS!uj-!w6$!#N3$IQ!$a#/!t-,T!tK-!t;5!v}$C!+g,04VO3SFUO!$SW3!#x=4<4Q!,rA'SFV!$]t5!-C1'SFW!#x2-SFX!$bVp!-RmC!$bxP!#i?9!#;rA=b!#L|0FYO!'@1Z:!w>0<=Q<>!&yh%!y\+!,Yv1!xb,Z!#F%2!#eFH!%op$!$cy?2kp!$c~+8SF[!#@_/7jQFRQFU!#Fpf!#Iu$96!#?]CR!,|I1!#Fk,C|!#AO'D!-]U6!$W6,!zBF!yxOFYO!%uNg55O2SF\Q=!'NR,1hf2f3O2SF]f4O2SF^!xj/_!#S2D!x\G!xW&O6SF`!xR0!#F3&Q!#F-,!#3B&!#F3/!tb-a!#F84Q!#F38!s95!#F=h!y^Fa!#F=4b!#F=+C}!#F=1C}Q3@!up+1SFc!#<K$p+04Of1!$Ls2NfK!$Ls/FdO!$JI&GQFdO3SFeeSFfQFe!$Lv/!$Kt-M!s:-3SFgeSFhQFg!$Ly/!$Kw-L!s:-3SFieSFjQFi!$L|/!$Kz-N!s:-3SFkeSFlQFk!$M#/T!sV-R!s:-3SFmeSFnQFm!$M&/U!sV1!s:+3SFoeSFpQFoQ!#Ie'!$u7$RO2SFq!#?b%7O2SFrO2SFsQ1cQFrQ1hQFqQFcO2SFtO2SF!'AG%!sG2!z=-!-P<$FwQF?QFsQFu!sR4!#FS,!s]&1SFxO2SFyO2QFBQFs!#I}?FCQFrQF!#HZ%Q!u#%zQFtQFyQ!#IX^FF!uc$q!t#'qO2QFcQFxQ!#HlMFH!|f8SF{!#H^%6O4QFwQDoQDqQDsQDt!$C8+WfT!$C8&F|!zz&}!#9w%F|!$C;7YfV!sY+~!$C>5SG0QE8QE9QE:QE;!v60!#?$$FW!s/'V!#>s/G!~c,!'9sD!#HzW!'aO,4NQ<dO3!,qu$G2!#J^S!sl%G2!+zV$G3!#Jl5!u/9!,FxP!u\9!#K'I!u_'=K!'o?+7O8O8SG4!$&,T!x80!~1+1h!3w8$f3O2SG5!#K\/G5!}_-G6O!$vO%!#@t&!-4K%G7Q1cf4Q!-51$^f5!#L9'!yo38!#;9?Ff0fY!#;6,!#3i$>O2!#;@'!04Y$Np+05OO7SG!$v_%i2z6__sat!#8i$zi2{!s6%!#k_${i2|!s6%!vE%|i2}!s6%!vO%}i2~!s6%!#xV$~!s+$y!s+$!#[Y$!#wO$s!s+$!2X<$u!s+$v!#Mq7D5Q!$wz'IQ!$w\/!vk,:!#IoDD8O1Q!#Jp/!#M\3O!#M\6P!#M\=PO3SG!$x>+G!$x>6Q!#M\$TQCf!#i6/F!#^6&!#L3$_O2SG<!#MS1!#?D&!sC$=!#P=8T!#L>4G>!#L>7!#KL~!#KL{!#G^E!,q]'SG?!#KyAj!#jU3!#KvzFZ!#Kv/!x0$@!#KqYQ!#KA4G=QG>!#KAf!&;Y%!2ReCG=!#Da&SGA!s/$!#KD/FT!#<e+!#pT&!v<&!%62~!%62AG?O!%5]k!,wKJD!0=U5!#NG~!#NG,!#>+E=bQ96!%2n1!{gd!#Nr-F_!#7>+!#N\KQ!#N61!#KS-FQ!#KS1FQQ!#KF2!#Ji$!#J?$!#Im$!#IC$!#Hq$!#HG1Fv!#F2$GB!#G>,v!#H3$GCO2SGD!#7$$!sG2!uM+O2O2SGEQF?QGBQGD!sO3FxO2SGF!#Gs$GB!#GsHFzQGCQGF!#GhcvQFv!#Gh&v!#Gh+!#F}-GE!#F}/F}Q!#E{=!#E]~!zW$G3!#EDZ3!{2$!#EA4!#CUiG6!#CE06!xq1Q!#B_BQG!%9i-z!s+${!s+$|!s+$}!s+$!#AVb1!#hI,G:!#9k'D7!#9k%G!#?:,!#?&9G:!#eX+!}u-!#hA@R!#Ac6S!#Ac=SO3SGH!#Ac+H!#Ac5T!#Ac$WQ!%;+$!uO,<O2QD0!#AP+_!,d>$GI!uG9<!#AK5J!#AK~!#AK~!#AKX!-#s&SGKQD4!#@y~G!'~J%=Y!#@nmIQGJ!#e1gaQ4LQ5p!#@nCI!#e1<G<!#@k~!#@k[K!#@klo!#@k~!#@k~!#@k0j!#@k~!#h_$F^!$:\$!#@sp!#vE%_O2SGL!#@~1GL!#@~`!#a,%!t&$M!#A1%N!#@?+GM!#A1%OO2SGP!#8w%!sG1!#A11QQF?QGNQGP!sO3!#A1$R!#A1%N!#A1LOQGR!#A1bGMQGM!#A1%GM!#A19Q!#A1~!#A1R!#^t'4aO3SGS!#A?ZS!#A?~!yX$G5!yX&T!#AJ0T!#AJ~!#AJhGO2QD:!{>&!#>n9G!#A7+Y!u_$!#A2@U!#A26V!#A2=VO3SGU!#A2+U!#A25W!#A2$YQCd!#A2%DCQDD!#A&':j!,Gu$GV!#]v8BO!+%u%!#@}$W!#@}4!$$@2n!%_6-!sB2GQ!/Dg5O3SGX!$4'M!,S/D!/U1[4}!%Gm$GY!#AcBDEQDLO!'zfR!#8S-IQ4[Q??O2QDFQ>_!yr,!#8a$>aQ@8O2SGZ!+%t%!|B'Z!%F;-!#<NE!%rw$!%L#0!$NJ5Q7jQGVQGW!#AVf>YQ4LQ>}!#AVCV!#AV<DBQ2~Q!%Mj~!%Mj&!$SpJ!+6b%!#6W$!#>N\!%MS9!%MA+H!$SxPQ!%Ly0!$#F8~O2QG=!$#+L~Q1_Q5^O<QGA!#}e'G[!#?C/!%W+'!%S8-L!%S8&G\!$]A%!%N>$G]!#?h2]Q3@!3H9$G^!#?p+S!#?pU!tW8S!tW+_!tW1`!#@=%a!#?K,`QG^O2SGbO2SGc!#7}%!sG11_!#@8&dQF?QGaQGc!sJ4!#>|,_O1SGeO2SGfO2g04TCSGg!s]$aQ4Up-0QGaO2Q1J!s1%QGaO3eO3!#@jJbQGf!#@jc`QG`!#@j&`O!$#L%!s=%O3eQG^QGe!#{nR!yP+SGh!#AZ-d!#{d0!%;X$_O2SGiQDpQDe!ug$!yK%!{]/SGj!%;P0_!%;P3Gk!%;P/!sh0!sF$lQDcQ!#|8%!sK&F~!#|h7[fX!%@}=!#CZ7!#;'2!-8%'o!/jK'MO2SGm!%t%6!s/$<z!sP/!%6G7!0i^\!#}CJ!,Q}'8QQ>W!tK$>YO3SGn!#DoZnQ4aO!#}KL!u7:=O!tAA8QQ!,>x-!t6-FK!#R$Z!#3`-?N!+P5$!#3C$o!#F$0o!~u+Q!,<0$1X!$8i$!'/,$>^!#=;5!#FA1f0!#4e/\!#\r%pO3SG!$1:&@!$Iv%8fR!$hX&i30!#{W$2pB2130i31!s6%3!s6$!$td$!#G1}DQQ1IQ!#De:P!#Fy':n!,Ta%!#Fy=:o!#Fy6X!#Fy=XO3SGr!#Fy+r!#Fy5Y!#Fy$[QCc!$JH%!$q+'El!u9$e!$IpB_!$Ik&GsO!$Ik9EmQEn!#9#$!sv5!v'$Ei!#Gj0t!#Gj4!#F~O!+awD!#F~D!#F_DEoQEr!#F_d@H!#F_7?{!#F\%u!#FW+u!$l0-!#FWL!$q^/!#FW9DeQGt!$G:l!#zwDDe!#FW<EiQ2~QEqQEsQ!#B0-Ek!#AX1EkQ!#APb!$yI:M!$yI+Gv!$yI&Gw!#AP%x!#@c,w!#AP%yO2SGz!#AP%!sG1!#AP+{QF?QGxQGz!sJ3!#A@$|O2QGg!sH$x!#A;&x!#A;+xQGx!#A;OyQG|!#A;cwQG!3U,&Gw!#A;+wQGw!#A;+!#@Z0{!#@Z/GiQGjQGkQGlQD`fR!%[k-R!%[k1T!%et5!$>%+ZfW!$=N&G}!#@<-G}!#@<7!%\s$!#@<;<QE>QE?QE@!$>+A!#@&5l!#T~,!#@&A!%L_%!&5:+8r!-_L0!#@I|!+^/'>:!#@C%SG~!#@>Z~!#@>g>z!#RzA:Q!+rs-!%KFa!,f2$!'\n4FK!#qOW!#`79@N!%|9$H0!#A5/H0!#A5+1I!/E~$f!1;]&Q!%?_$!3x#%!$?#&8}!#8+I!$>n'!#4l5Y!#4l+H1fY!#A[%C!#A[%;fSp+05N!'Ic/~i32!#AV$9pB2132i337!s6$!%;v$33i34!s7&1!s7$4i35!s7&!#BA$5i36!s7&!#BB$6i37!s7&4!s7$7i38!s7&5!s7$8i39!s7&!wD$39i3:!s7&!tl$3!-]V$!#Bh\EtQ!%%`&Ex!#?k>wO1Q!#@T/!#Bc2;F!#Bc6Z!#Bc=ZO3SH2!#Bc'H2!#Bc5[!#Bc$^QCb!#|j/6{!y8%6}!$?D0!&V?$2SH3!u=86{O1SH4!%%Z,H5O!%%Z~!%%ZH!$I<'!'t}%zO2SH6O3SH!'me&SH8!#NIG!si+!u{$9O3SH:Q!%&4bf1!ta&;O2SH!-D~%f1!t3&=!#BQ2129Q!%&$4H3QH5!#AzfH6Q4LQH9!#AzBH3!#Az<!2?O%O!%%{iH!#6$H!%%{,H<!#4f3!%%{~!%%{CH7!%%{$H>Q!%%{dH;!%%{N!%#J-6{!#FB16{!%#J$H?!#FE/:!sV,F!zS$@Q1cQF;QH?O2SH!%Qx%!s<+!so%!%#;'HBQF?QH@QHA!sJ3F@O2SHC!#xz$H@!#xzC;!s%$DQH?QHC!#Dyb6{Q6{!#Dy%6{!$}b&Q!$|d/HB!s}&!$|d~!$|d+H7!#ADSH>O!#YA7!#?1FQ!#>w0f0!#4#%D!#>v0D!${P+!${>6QF!+bw-!$z{Hy!t8&!6Oq%!s9&|O2SHF!#9Y,!#9N9HE!#UK'6|!/vG%!#;r=C\!#;r6]!#;r=]O3SHG!#;r+G!#;r5^!#;r$aQ!'?o$!#;r+}O2QCv!#;j+|!+s>$HH!#;j8}O1SHI!#;j-J!#;j~!#;jIH!-Il'HKQCw!#:fTH=O2SHLQCx!#:JDHQH!$7OgH9Q4LQ@Q!#:JCH!#:J=}!#:JpK!#:JSL!#:J~!#:JU:!#:J%M!#:Jf=!#:J[!$sW26}!#:J%N!#:J8}!#:J%O!#:J&!sS$!$4K%!s<+!so%!#:J+QQF?QHOQHP!sJ3!#:J$!$4F%HO!#:JLNQH!$4Fc6}Q6}!#:J&}!#:J9QQ!#:J~!#:J3:!#:JTM!#:Jo|O2SHS!#:J0S!#:JpHFO2QC!#_/%!#7h9HF!#:+';L!+vi%!#:+>_!#:+6`!#:+=`O3SHT!#:++T!#:+5ae!'NQCg04Ti!t0/!'Ch$!t3$O2SHUQC>Q2LQHUQC@!s/'B!s/'D!s/'F!s/'H!s/'J!s/'M!s/'P!s/'S!s/'V!s/'X!s/'Z!s/']!s/'`Q2TQHUO!+m?ASHVO4SHWeQHWg04V8p,2fxQ2=g04WJSHXQ2z!s%~!s%~!s%F;?O1SHYO1!s$~!s$VSH!x=$!02o%!s/~!s/FTQ2J!yZE[Q2LQ1?QABO1Q;~QABQ9z!$:c$!s<2|!s<7:0!s<82!s<84!s<8a!s<8t!s<7;:!s<8J!sh8U!sR8R!#g5$!s<&!v>;SH\QADQBsQHVp+05R!sp$!'>:EM!s-&!'C\1!'>:B!'CB&G\!s/&Ej!t6'!'=f&!'?+&!'=f$O!'=fCSH]Q9L!'=g+OO!'=g&O!'=g'!s:$6!s0&O4Q9NQ2!3Kd%5PQ2Bg04X^Q:=Q2CO1SH^Q2L!xy$R!$6^%!s4+!%4=&!s9&A:!sB,5S!sP/5T!s40U!s40V!s40W!s4,~!s~';!s8'!1&Q$?!xQ%!s7%9|QA>O2SH_!s:&;R!s/&!1&q$!1'0+4O2Q:VO2!sd+:W!s/'!s8+U!s/'=Q6QQ:\!uT-;A!tC'x!sK'c!s/'e!tx'<!s/'=!s/'@!s/'>!s/'?!sw'!sA'9RQ9e!u{/9f!s40g!s40hO1Q2T!{-%3!s$aSH`Q2Lg04YmSHag04[9SHb!0~e+9yQ!14Y%!2\$$4Q2LQHaQ!sJ&z!sJ'xQ1eg04\EQ:4!+pn$!wl%!sW/!1%%'!sW%2S!}w%!sM3!11/&!sM,!~r$!sM48Q1_!z?'Q:W!ti0!1>f&H_!sY3!$>3%!s^+~Q:TQ1eQ:yO2Q5Y!uY2!1?V'!y|$:L!tQ5\!sq,y!sa?!u4&TQHa!w|9SHcQHYQ!'G2$!'\H'!'\7'!'[~'!'[m'!'[\'!'[K'!'[:'!'[%'!'Zp'!'Z_'!'ZN'!'Z='!'Z+'!'Ys'!'Yb'Bq!s/&!'I\-1MQ12QAH!#;=$d!'Ii<!sB8~!s=85S!s=9T!s=9U!s=9V!s=9W!s=9X!s=898!s=9!to99!to99!to99!to99!to99!to:Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=%!'a{D!s$cQ2LQC=Q:E!s/&;M!s8'F!s/'^!s/'o!sJ'6!s/'!sJ'CL!s/'O!s/'R!s/'U!se4!s\+\!s/'_Q2TQC=!#4<4SHe!t~5!#M?$C=O2SHfQ!'L>$!u1%:E!vj%!s=3F!s=9o!s=6F!sk9F!sk9F!sk96!sk96!sk96!sk8!1D7$!s=8!sk6!1GV$!s=8!sT7E!s=&TQHf!#=P@QHe!w:&!s%%ABQ1rO2SHgQ5\O2SHhQABO2SHiQ5gQ!s4$!s/$!{1$5g!sV%!1=$$O!#yt%;R!t`&!sYA~Q6|!sY'!,&X&!sYA;EQ1\O4!$>1$;J!sYH0Q;4O!%T''O4Q;:!s^G:mQ:j!t9':t!sYHXQ:[!t90:a!v#Kz!v#+4!sYKx!sY+2!sYKv!sY+0!sYHxQ1U!sY'9|!sYK\O4!1,$$9z!zA&i!zA<9SHjQ@_Q4UQ5dg04]SSHkQ4>!,EZ$2SHl!t3$!s9+Q!sU$O4SH!0#:%Hlg04^bQ2=QHXQHZQ4VQH[QH\g04_iQ2@!#My%!&z5$H]O2QHVO5Q!,Fe&8QHmO3dQ4Wg04a;SHnQ16!-LZ$6f1O!2F&$JQ16f2O1f1f!,My+5k!1e{%!s/$1!$0B$o!$8o%!sI+!+P5$!s/$0O2!sc&6f3O1!sA$!1f|&HpQHo!sB&4O1!+g:$!sB%g04aY!4vS%3!1fw93;2b2pB013;i3<2b1!s2$!1r,$xSHqQ!uM4HppB113;!s+$<pB1!sO$rf0Q1<Q2AQ1QQ2@O1SHs!#d8%2@O!$=W&5k!sK%!uO$Q1<QHsO2O3d!$]d%>f4f3!u#&LQ!2m{'1Ig04b=SHt!'ih%S!'ihPNQ!#R\7!#RTB!#R{&D!#R:&EpQ!#RT1!#Rw&!#RT$P!'i<R!5&='!s0$!#RS$!s:$6!s0&!'o&&Hug04cHQHjO1SHv!yb%IQ2!$oK&!9J0$4dRg04e`QADg04fnO2QH!'T5$2VO3SHw!wL$=Q1K!ys%SHx!,HC%!5,E5!w<%h7SHy!#bl%QQHuQHjO4!2rH4!50^%5!50^&!s@%f0Q!,>6$!u5$iA!u5&zO2O1g04jISH{QHu!s_$g04kV!sG&|O!72_$!#ep$!#f|%!3Wx/1IQ!x{+T!x{QO!y'9!x{C!yJ'!$Um-N!'oeBH!'oe;K!yO0Q!yOSQ!yO+Q!yO+Q!yO+Q!yO-}Q!yE0!xr+!xi+V!xi8Q!xd+RQH}!xd:!3\%%5R!xd:}Q!xZ%QH{QH}!ss&!xK9Q!2yHH!7o>%5!7o>$SH~!2yKZ!7oA'5!7oA8fQ!%'~,!2SA$QfMO!2y3'fP!$[Y$I0Q1hfO!s=&m!sw'!2x~9X!}+$I1!w51!u~%!v$&!{U-f0!{Q3V!{QQQ!s-&P!{a1!{QCN!{Q3I0!{J>J!{J<M!{J0S!{JSS!{J+S!{J+S!{J+S!{J,I2!{J=!w23!{A0TQI2!{A/H~!{&4I2!{&-I2!s\%!{&4!wk0W!wkQR!ws9!wkCO!wk31ifQ!#4>BK!wr<N!wr0T!wrS!7ru'!s0$!wr%T!wr+T!wr-3QHv!/2m$!wr1!|2+Y!#4>AUQI3!#4>9W!~|&U!#4>01!x:'3!x:/3!sP%!x:2!#46I!7tu%5!7tu$SI4!#46Z!7tx'5!7tx8fU!#463UfQ!#46,T!#46%5Q1h!$v]%!x3&!7tS<5!'Mq$I6!#46K!{C+Y!{CQT!s-&S!{S1!{CC!{r&QG_!s/'v!zo3P!zo0V!zoSV!zo+V!zo+V!zo+V!zo+QHvf3!zl51Kf!%OY$!vb3!zi0X!vS&Z!vSQU!v[9!vSC!vz'!#7]+5!~i>N!~i<Q!vx0W!vxSW!vx+W!vx+W!vx+W!~i-7!}}/I4!}f+4!}f'7!}f/7!vp%!}f3!w_57!$,A$!{O$]!#3SAY!wh&[!whQV!wp9!whCS!wh31ifU!#7ZBO!wo<R!wo0X!woS!7|A'!s0$!wo%X!wo+X!wo-8!#6n9[!#5\%Y!#6n05!x-'8!x-/8!sP%!x-0!#6lI!7}S%5!7}S$SI9!#6lZ!7}V'5!7}V8!'K=-!#6l%YfU!#6l,!0kV%I:Q1hfW!#6l-!7}1<5!7}1Mf0!{439!{4-_!{4B\!{4&^!{4QY!s-&X!s-&W!{4IV!{43I:!{,>R!{,<U!{,0[!{,S[!{,+[!{,+[!{,+[!{,-;!#3v/9!zn+8!zn';!zn/;!vp%!zn1!w4/]!w4&_!w4QZ!w<9!w4CW!w43!'S'$!#3B@S!w;<V!w;0\!w;S!8&G'!s0$!w;%\!w;+\!w;-<!#3B9_!~2&]!#3B09!wR'<!wR/<!sP%!wR-!#3@I!8'W%5!8'W$SI=!#3@Z!8'Z'5!8'Z8f]!&#K,I>!#3C%]fY!#3C&GpQ1hf[!#39-!8'-<5d!#39O!zQ+_!zQ&a!zQQ!$1L%f[!za1!zQCY!zQ6[!zQCU!zQ<X!zQ0^!zQS^!zQ+^!zQ+^!zQ+^!#CX,!~c-!yC+f<!z7&!v_%b!v_Q]!vg9!v_C!w-'Gq!vM<V!vM<Y!vM0_!vMS!80Q'!s0$!vM%_!vM+_!}x-?!}@/?p!|\$!}@/!$~q$!}14c!}1&a!}1&@!w1+=Q1Q!$6q$IAg04l_SIBQ!s%=!sk%E|g04mgSICQ5TQ1hf\!%VN/3Q!-:6$!&@z$\O2SID!-U@&IC!$'s'1hf^!'3c+[!'3c1IE!sp$E|Q!t4/_!t/0ID!%o]-!t&/!'O}$I!'S},!st7Y!st4_!ts6]Q7M!uN4!%G43]!|{&SIF!%G4-!st&~Q1hQ7xQ2S!xd,`!xd+`!xd+`!xd+!s0$!s]$IF!/fT&2!w,<!%-D9W!$xV+IG!te'!wP-!teY5SQIG!t]6H4!v|+!xC%!%'8$!,Ea%!sQ1I!wO,]Q7h!|e'!{+$SIHO!%-q&IH!~}'!zr2!~}+c!~}Q^!#3,8!~}C!#3L&I!+tn&IG!~c3Z!~c0`!~cS!w>D!~c+IQH^!~c+I!}I%Hc!#AQ+3g04nd!~g8d!~g&!9X#$SIJ!vs+>!vs0d!vsQ_!v{9!vsC!wB'!|V/^!|V+K!sD0!{=/X!{=-L!wM3[!wM0a!wMSa!wM+a!wM+a!wM+a!wM-M!wM/M!vt%!wM-p-0f0i3=1PpB013=f1!{0'!w;/IAQ!#6oCb!#4f+I>!#6^3]O2SIN!#6^5D~!#5J3]!#6@3N!#6@@D~!#6@=]!#6@3N!#6@8^!#6@;IK!#6'I!w]D!#6'&K!#6'IIL!#5fI!tHE5SQIL!#5fJ[f^!#5fA^!#5f4Of0O6QIO!4E%&!xj'^O2SIP!u8$!|}$!~M3f!~M&d!~M&Q!z8+@!z8Hd!x^0_!u'1SIR!%ID&!x]-E2O2SIS!yA2!%W0$O2SIT!z}2_O2SI!#e/,O1SIV!zG5E!3GT,O2SIW!t/5!zJ$SIX!zM,U!zM&SIY!zP2`!zP&SIZ!#=m@`!#4='[!zh1SI\!yI<c!yI+c!yI+c!yI+c!zk,[!zk8SI]!#=sFZ!#5\,^!%E9&I!%Mh$SI`!{9>!tnE5SQI^!tf5a!{<;]f`!{<3SIb!{?2`!{?&SI!#5|,B0!4L]$IPQ<CQI!6/m%!{/3e!{/&c!#QX0?!{+Hc!y@0^!~v5IP!#4a3`!#Ep+]!#Ep2d!#5`3^!#6V3P!#EpAd!#6V=^!#6V3P!#6V8_!#EpG_!{%+e!#6kI!8SJ'!s0$!y6%b!y6+b!z~,e!#6kIH1!#6kI!tHE5SQH1!#6kJ\f_O!#6k@_!#6k2!#6a%I`!#6O7g!zF&e!zF1A!zFHe!xT0`!vQ86pf`O2SIf!x[4b!zP,_!zP3g!yZ4`!zP4f!zPBg!zP>`!zP4f!zP9a!zPHa!zP+h!zPJ!7>J'!s0$!y-%d!y-+d!zP,h!zP=!#:H'!t/Y5S!#7&2E3O2O3!zJK^fa!zJBa!zJ3!#5s+_Q<CQI_!#5s,!#=bNRQ1QQIUO1Q!#=/'TO3QIVQ!#<6'XO3QIYQIZO3QI\Q!#9x&I_O1Q!#8E'!#7w&!#7e+QHqQ!$>m'DQIA!$>e&CO!$>e1D!$>e'IAO!$>e-!#j}&L!sM$CQ1Og04oC!s4%O2dO3QIA!3^Z%=QIAQ1=!}N5!8\O%5!8\O$SIi!v;+Cf0!v:@!}P$g!{T0b!}P;bO2SIj!{[4d!}P,a!}P3k!|Z4b!}P4j!}PBk!}P>b!}P4j!}P9c!}P+SIl!}S?c!}S+m!#A$2n!|M<f!|M+f!|M+f!|M+f!}V,m!0DW$IoO6SIp!#9-9!#A$:]!#A$,q!tk&O1SIr!tf^5SQIq!#@x4s!}};`fc!}}3SIt!~$2c!#@x'u!~'1Jf1Q2Df0!#@r6h!{&&f!#9R0B!|g$!{$Cf!y+0a!{$;aO2SIv!y36!{$+`!{$3w!z24a!{$4v!{$Bw!{$>a!{$4v!{$6E6O!#9KAb!zv+x!#9KI!7Kv'!s0$!y3%e!y3+e!zs,x!#@u@!zm;\!zm-y!zm+!t]^5SQIy!#9fJ_fbO!#9f@b!#A2:p!#A27j!z^&h!#6b%z!za+D!zaHh!xe0c!za;cO2SI{!za4e!za,b!za3|!yk4c!za4{!zaB|!za>c!za4{!za77!xY%}!zd?d!zd+~!#6\1J0!y02f0!#3m1J1!z1D^!z1,J2!#5x+J3!z4<g!z4+g!z4+g!z4+g!z4%J2O6SJ4!z7Iafd!z73SJ5!z:2d!#5x&J6!#@}3g04ofSJ7!#7V,IoO2SJ8g051>!#8%KIoO5!#Af+!#>Q,!zm4lQ!#:z4J8!ue4IrQ!#8g'!#8A&u!|L3J4!|L8!4_V%5i!#8+0E!|IHi!zM0d!|I;dO2SJ9!|I4f!|I,c!|I2J:!{S4d!|I3J9!|IAJ:!|I>d!|I3J9!#@-8e!#JXGe!|M'J;!#83@!yT+h!t,$QJ;!#7j$2!#7jQ_!#xB+!#7g'!}>$!{a8bfeO!#6r@e!#IZ;J7!}&-J!wc$<g052R!}_LJ2!{V/!#7E>}Q!#3t3!vP,!t,$hQI~!vP;!#3T4J<!~y7!~S'!~A/+05g!$'vRj!{i$!x;%<g053fSJ=!3Ub]!}E$!t#,!w]%!u4+SJ>Q7;f0Q7:OC!tySk!}g&j!{k,J>O2O3g055ASJ?!t@%!s:$<g056dSJ@!uAbl!tB&k!}/0!#UE,SJA!|B%BQ!tO%jQJAO2SJC!#3>%fO2SJD!}'$!#qX&!s:%EQ1hfh!#3E+e!#3E2F!+X>/h!tB,!{o$1O1SJGf!,5g3!%L\2!&aj-!%KY><lQ!4zr-=R!/Y5O!s+$A!tT,!#QU$1hQ8<f!uC$HQ1hf0Q8[O!/Y'1!s+$Af0f!v?-!#u2'O!,}%5!u^'!%~1&<|!%}s1SJI!%ORN!%UID!1h7%Q4!-ER,4N!/?i+JJ!%{LB>v!%\rB!3$KI!1:+&5!u^$!3j-,8!%PEPXQ!2nl'!,_q$JLQ!2n_,QF!,kK%F]Q56O!%{;4!x,+!x#1p+05!+8N$!0An0fZOG!~MSlQIBQJBQ1QQJD!#:q0JF!~U&89SJMQJCg059_SJNQ1rg05;7SJOQJCO1QJEQ7eQJGO1O4O2O<Q!#53cm!#>x+l!~s0g!~s/P!#;E-pfg!#='5i!~Y,f!~Y1!#3W$QQJM!#3Z%kQJPO2SJRQ!uY$QJOQJR!#9@$!#3[+gO2Q7e!#3:/i!#3:,f!#3:$!v#%SJS!u%&_O2SJT!#7;\!v,$JQ!#79,!4;t$J?QJS!s3%<Q!#7,cn!#C8/m!w>0!#5o,SJU!w>1hO2SJV!#Ji1!$4k4h!u~&W!w@%X!u4$!wC'lQJUO2SJY!wC-Y!wC3!t7$Z!wF3!#\k,!xq%O1SJ[!wI%QJWO2SJ\Q1hQJV!u:/]!s9$Z!s9/^QEFQ87QJ[!+jI$J_!#8Gl=b!#8G/!&rV%R!&iv$!#8RgJH!uB,!#8U$1hQ8[!#@c0!#8b7j!#8bP!#8GO!#7\f!&&<K8:!'NE$J`!%aVGJ`Q5`Q!#8-\!#7t11hQF!$HF-Ja!#8+$Ja!#8+Dj!#8+0_p+05`!#8+1[!#8+T!~0$JXQ1QQJ]!}W2F!#3H$MQJ\!}&-\O1QJ^Q7eQJ_!#7ulo!#Ou2n!~x0!#6@,SJb!#3c0iO2SJc!u22I!#3c3!+>z$SJd!sd-J!#Z@-!#O]5!+ln&!#O]&SJe!#4?$!#4E+mQJbO2SJf!vA-f!#4E2!tq$g!#4E2!1Vl,fh!#4E&h!#4E&dO2SJi!s|-i!#OL%!#;#,!sx$7QJh!%M:$!#9J%j!ue&YO2SJk!#9J\!wZ$J!#wx,Jk!#9J'j!s3%!#9Jd6!#ny2!tH%!x$/!#7e,SJl!xk1jO2SJm!xk2G!xk4!#mG$SJn!xk/m!xk;EH!sg7!vm$o!xu%p!xr+!xx,nQJlO2SJq!wz-q!xx3!t~$r!xx3l!xx-i!xx's!xx'nO2SJt!s|-t!xx&r!xx5s!xx-QJoO2SJu!uc'!ux$v!s`'!s4$wQ1hfk!+{W$JxQ7e!zV&!ub$yO1SJz!#;$mj!#;$84a!#;$n_!#:{1_!#:v=l!#:v~!#:v~!#:v54aO3SJ{!#:vH{!#:vv!yh$|!#:q%|!#:qDl!#:q0ap+05b!0fg1!&^r$5|QJy!+^y$J}!x`,5|f0!+{5$!+~L&!{/%~!#7W$!/k;&!sj/2:O2SK0!sj+f0!s?$~!-%W$!sX'!'ql'Jx!0y}&5|QK!1+R$g05<\QJy!4n\,5|QJ}!tX+Jx!tN&eQJzQ7g!sR&!#=3S!#5q$JpQ1QQJ!#u#1Jx!#=3'u!~x-uO1QJwQ7eQJz!#=3&g05>0SK1!#7Na1!#7N1!#7Q$60!#5}/!1j_-K!#bZ/pfkO2SK3!#6h1J!#6h3!+Ui$SK4!sd-K3!#=>=!,%%%!so7YO2SK5!so2!#ep3J~O2O3SK6!#7x-!#7~+oQK2O2SK7!w-,K7!#7~2!uS$8!#7~2!#9X,f!&hN$1SK9!#7D%K4O2SK:!s|-:!s|%K8!#7~3K9!#7~-K5O2SK;!s`-;!s`,_!s[%!#7q$!0wt$SK<!#Q$'K=Q!#hG7K<O3SK>!#h@-SK?g05?ESK@!t'$>!$$f$KAQ!#e#4oO1QKA!#dw0SKB!t:$!t1$!sM03SKC!sN/D!#9['?MQ?P!&nL1n!u;&EO3SKFp!07<3!};&K!1Ms%p,1Sg05@eSKGQK!7ff%^Q2d!to&O3!0lV&?IQ?Kf0QKFfdO!0m;9KA!#5#$KAg05B=SKH!sz&O2e!#3`+!,bD$KC!/O]$KI!x/-!s8%J!#4d-!v4260!yd&!uj-m!uj&KO3SKL!w?&MO!2X'-KN!t&$!/yT+SKO!t`,KD!tH&PQKO!#5#%KPO2QKJg05CVSKQQ!wK/O6!tg&!xG%KI!x8/!sq$g05DkSKRQ!uU/!#5Y-KD!&ad$5|QKB!&aB$3eOH!#5LR1QIBQK6Q1QQK?!#o\'KBO!#\Z$FBSKSQK=QK@Q!#\X&GdSKT!s:%O2QKAQ85QKD!{X$3O<Q!#5Rc2!#5R4!#5U%1!#3y/!#CN,SK!#XR1lO2SK!#XR2M!#4d3l!#5U%W!#4d-V!#5U=5|QEM!#tL=!~a'X!sw2!#tO6m!#tO;KL!#t:H!{2$KMO!#p`3SKYQKS!#6`760QKUO2SKZ!#5$,Z!#6`2!v^$[!#6`2n!#6`,k!#6`&\!#5~&WO2SK]!s|-]!#5~%[!#6`4\!#6`/XO2SK^!s`-^!s`,!#6`+KK!#6V+_!zO+QKTQ!s5$O2QKM!zJ$N!zJ%SK`Q!#w/=g!$$h+Ka!$Qd&Kbg05IBSKcQKa!w7026!w7+!$Am1SKd!#3W+!sM0!#3G/e!#6u'@MQ@O!&cm7i!tb-f!#6z<bQ!#6z'QKGQKc!#6u-a!#6u0@JQ@Kf0QKffc!#6u;!#Xi%KaQKH!su&!#6p5!uX3!vr76!1,>$3O3SKg!#5k%h!#7G3!&}+$!#7G3!t%%1!t%8h!t%-!sv2!#7;-j!u'0Kg!tI4kQKj!#7H&kO2QKiQKQ!sO0!#7C2h!#7C3QKRQ!uL/!#7>/e!#7>+d!#7>\2QIBQKYQ1QQKb!#7>+!#YF$KSQK`QKc!{h-`QKcO2QKa!{h$e!#74&g05Jb!#76a3!#767!#79%2!#5U/!2e%-K!#V;1mO2SK!#V;2N!#6@3!#SA%K!#V;-K!#V;<O!sg7YO2SKo!sg2!#7%6n!#7%<F!#7%I1!#4Y%!$uj$SKpO!$+@Rh!~S-q!$=+;!#41'1O1QKq!#8B6r!y/$!#8E91QKlO2SKs!#6e,s!#8E2!wj$t!#8E2o!#8E,l!#8E&u!#7c&nO2SKv!s|-v!v0&t!#8E4u!#8E/oO2SKw!s`-w!s`,!#8E,E!#8E+x!#8E0x!#8E%pQ85Q!#Cm1!vE$p!#32-!#8d&y!|H1y!|H&q!sk0!w20!sk6zQ!$0u-kfn!#8b2{Q6{!#Zl-!&Si>!&`]A73QH7!#ZPGQ!#6U'HDQHD!#Z#&!0Fr6!#c$S!~f%Kr!$3o+K{O!#DT$L>SK|QKz!s8%<g05M!#3{b4!#3{:!#3~%!~R1!#@#,SK}!#3~0!z^$~!#3=1b!#3=3n!#3~$L0!#3=-~!#3~;d!sg7YO2SL1!sg2!#3~6o!$9RGo!sx&2O3SL3!#4>I2!|R%L3!#4>$L4!#4>AKf!#3yD2O1QKf!so6!$9j7lfo!{s2L!1XX$L6QK|!#4R>2QK}O2SL!#US,L!#US3nO2SL!#US3p!#4R,m!#4R%L!#US&L0O2SL!#US,L!#US%L!#US4L!#US/L!u5$!#US,L;!s`,!#4R+L2!#4R'L<!#4R/!s5$O2QL4!#4R52O1QL4!#3e5L=!#4R/!s5$O2QKf!#4R5!wc&!sk4QL5O2SL>!z-&hO2SL?Q6}!#4Cg:Q73!&f^+!#4CKSQHS!#4Cp4QIBQL6!$@a+L?!#4C%O@SL@QL>!s8%<g05PfSLA!%C_E6!7$O%6!7$O_6!7$O'6!7$O8fs!z;-!%CY$sfoO!%Ov+!7q[%1hfq!s0&m!st'!%C`86!7$#KfPQLA!ux>!8Z#%65!$J;0QQ!<FH'!v1X!8Z8'6!8Z8'!<FF6Q!&_$$2HfQQ1hfr!vF4rfn!vF-!v<%SLBQ1hf!3=_%LC!vL&!8Z'41KfS!%RV+6!8Z1C!#:$=!#:'%4!#8W/!#Ae,SLD!#:'0oO2SLE!#8^3q!$5,+n!$@`1LF!#9`3!'PQ$SLG!t&-LE!#:I:!#W\$LF!#W\=!#9_&H!sw2!#:Y6p!#:YG!wL'IO3SLJ!#:YI!3+T%LJ!#:Y%KO!#GqRj!#Gq+LL!#:vD3O1QLLO!#:vImf!#IR1SL!#\@$!$Me-p!#6h%N!tS%OQ7j!|l56!|l&4!|l1PQ2DQLO!|m]5!sd$F!uQ&O<SLP!|q;PO4SLQ!|t&P!#3j%!|t2qfm!|t'LIQLH!|`&3O1O6SLR!|c3R!|c-8!|c5SLSO2SLTO2SLUO2f;Q7jQLPQLUg05Q@!u_UL@!#?5A3QLDO2SLV!#=U,V!#?52!}H$W!#?52!v'-fn!#?5&X!#>S&GO2SL!$:y,L!$:y%LW!#?54X!#?5/HO2SL!#_`,LZ!s`,!#?5,I!#?5+[!#?50[!#?5%K!#?55!{5$K!#?56\!#?50\!#?5$LL!#?55!{z&!#?55MO2QLNO2SL]!y{,f0Q3YQ1Dg05RTSL^!}~+D!y/$D!wlE4!#7\%!}7,SL_!v@-_!wx3pO2SL`!wx3!#8s,fo!wx'a!w>&!t0%_!t'%b!t'-b!wE&`!x#5a!x#0CO2SLc!s`-c!s`,!x#-B!x#,d!x#1d!x#%1!#n8,LBO!#Ht&e!x=64O1QLe!x=7f!x=1f!x=%!#5e4k!#5e,g!xZ6!t0$g!xZ6!#5M-nf!#Vk3!#35$!$d^%Lhf0O3i3>1dpB013>!,Q:&!$'s'!#D-%DQLh!x}%g05SmSLig05UTSLj!y/=!+pL$6!8qa/O2!wM+!sB+hf0!sQ,O2SLkQ7eg05W;SLl!s='!w_&m!s~2_!sy0QLm!xH&k!y&5!sq'!$7h-Ln!sv2YO2SLo!sy0n!sy,!#y$-!+pj$!s\-pO1SLq!z2&!se%!xz,!yQ0q!yQ+r!yQ;r!xG4!sz'!xl+g05XOSLsQ28!vC+SLt!yA;t!sx61!6-J$g!wm4!uS,O2SLuO2!ug2!$2I'0125g05YlSLvQ1!4@0$!#3>&LiQ!y5;3!w=,!+zY/O2SLw!y803!#3H1!s\,O2SLx!#3P1!+uw$!sz1!+vc$6!un'1SLyO1SLzO4SL{O2SL|!t[2_O2SL}O2SL~!tY&L{!xp$!3Vo-M0!yn'y!yg&SM1O4SM!|q%!sv/YO2SM3!x/+M2!ss'_O2SM4!yh3!sZ,5O1SM6O1SM7!zl$M8!yn03!yn2M5O3SM9!yq%M:!#9[9M:!xw1SM;O4SM<O2SM=!yz0!t-$!#4F2!#lb&!w10!w#,!']4+SM>Q7mO2SM?O2O3SM@!#:O9M@!t_3AO4SMBO2SMCQ!#CK/!v@,O2SMDO2SM!#Ga,SMFO2!z7,!vLC6!}<'MG!vI;G!|B3SMHO2SMI!vF4!3Qp'M>!$5P$MJ!vZ,M>O3!vh387QM>!-94$MKO2O3!3K{/1SM!#=v:M!#=v3SMMO2SMN!~,03!~,6!vD&!1=/%!z+,7hO2SMP!zA2!z\$QQ!~6/K|QMCQMNQMFQMO!sA&3=!~Q$iQM=QMIQMBQMM!sA1!wR$M8QM<QMHQ4UQ1DQM8O!/'0&M5!t,$JQ3=!#66@p!wx+R!#669MR!v;3!sx?f0!sw+S!sw;S!#<P4!$:Y+3=QM<O2QM6fkO6O:Q!45&-!uG/!#7-+!|_D4!|_+4!|_3T!#>Q+MU!#869MU!y55V!tT4!48>'!za+T!za9T!za$!z^7W!tO;W!vP:J!x]'?!x],!ti6!tS+?qO3SMX!t5;X!w_CBO2QMKg05ZJ!|y%!'DPf!$D9%!~L$!v8$!'DXAE=!'DX0O3O6QMJ!3\_+MJ!3\_'2:QM!-NX'!s7'>O2!sP&9<QM!2J5%!3\]0!#3y%!#aPH!$GG8!6+s,7r!'HxF7s!to%f!-UP-!1+u$!{625!{6+5!{61p+05a!$$d0O4!|T'1rQM!4X>+!#DR%!#4}'Lu!$Do1!#5J'O!,4j&m!s:-3SMYeQMYQ!-Zi3!|r$1O2SMZO!-Zi,M!:'~$D^QD_QDdQDfQDgQDiQDlQDm!+4H0yQDzQD{QD}QDuQDvQDwQDx!'s+/!'qD-!'q\-!-Qu&!vH&EO1!#\9'!vQ&!7@{$!#\A,!s2,SM[!'s9-M[!'s95!t$'G!t$5G!t$=!'sc7AQEBQECQ!-JE$!#95'HO!6=l%M!-VU$!t\'\!-GK3!sW&J!sW&!#]c%!t30!-[:0!u2&!7=G1b!s:&!#CR%M]!tE0]!-Ra2!su4K!su6K!su'!tc8`!{83J!{8+J!{81SM!%5H$!t\'^!'x\0!sn3L!sn+L!sn1!#85%!wG1PQEQ!-N`-!sk-!xI2L!xI4!-JO+M_!vN0_!-Nm9!t'&N!t'5N!t'3SM`!t-,!xD:!sw+M!sw5M!sw5a!sw%!tr&a!-O23!ss&O!ss5O!uq8SMbO2SMc!te3M`!v'0`!zr6!t7$P!t75P!t74!yQ9Mb!t1%Mc!-OL4!t+&Q!t+5Q!x0=!|A67!{M6P!{M6P!{M+5YO2SMd!ut0dO!-\+>!s}&R!s}6R!s}0!xp>i!ug-!u^/!#EU$e!#4|/e!+%76!sf&S!sf+SO!}62!-bG1!-R9_ER!3EQ+SMg!sE&Mg!%&V+!-Qp@!-OH1EWf:QETO!-Q8<4QEU!-PtQ!-P;$6O2!-P{13!s\@EV!-QR9>6!-Pq~!-Pq82]!-PlK!-P?V11Q6b!z`$!'\e&!-M~a!2jl$!0`QK!-LmD!-K\D!-JKD!-IBf!-HcK]Q1!3C''!6<@%Mh!+o\$!3gl+!sK$<d!s=%50!26E/!s$/!$hTL!s+$!-I8%!s+$!=;u$N!s+$O!s+$!5lN$!-Hg5!s+$!=<@$!-HWQE`!#E#%1!&ZL&E_!6@8$!s0$>!s0+@!s0+BO2Q!-Gc$>?fEO!%bY&1hQ1if8f9O!$E%-1iQ1hf:!s8,f9!#q3/!s+M!$k;1!s+$!-Gxj!#CC%SO1!-H$9!#7A,!#:j1S!#=%9iQ7kQMi!#9z$!-Go@QMf!#ID%!tO$!tY'p+01Nf3fOp+03jp+042p+046p+04>p+06?p+06KOG!#K%,T!s+$U!s+$V!s+$W!s+$!z@%Y!s+$!1_t$!+~M$\!s+$]!s+$^!s+$_!s+$!+vE$a!s+$b!s+$c!s+$d!s+$e!s+$!:EG$g!s+$!:Cp$i!s+$j!s+$!-Bi$!-CH$!-C,$ni3?!-D6'!+3K$?!s?$o!s+$!'l0$tQMEQ!6DH$MDQ!6BlB!+=8,B!}G$b!3BE$8L!/KJ<!+V:D!0A;a!4#s'!+{o'N!#6KI!0A#,!tG;!+kF9=Q8V!,xea!6=<$Mh!$rVGMhQ!6=<\!#5F,!29GB!6<k%if!#3Z,!#}a$!0q1'!6<c'Q>Jf!:oS%1XQ8^Q1i!6<=%MjO2Q1cQMj!6<5l!}\$5!#37&1XQ1\foO!6<=0!sL,!:EN$Op+05hp!%L{&m!6<H4O:!#UH%MQO2O:!#zF/!#n-7!#me,QLwO1QLxQLz!#xf$}O2SMk!sF,MkO1QM0QM!#p+$M3O2SMl!sF-lO1QM4Q!#kU&m!#b;'QMmO1QM:QM;!sA%n!#]n'QMnO1QM@QMA!s|%FO2QMPO2!u+9!#n2'JOQL|!t^/SMoQ!#m],JOQMo!t^/QMHO2QMMO2QMOO2!v@$SMpO3e!#}d5Mm!#{$/!s5$O2!u8+3SMq!#zF/!s5$O2!u>+3!u>-!t20]!wSJp!#h5%!#qy$!#wC$3!#x6'Mr!wd$!ua-r!v%%!#wr-3!#wr0Ms!v=3s!v=5!#bL-!tM$!#v=&!tJ$SMt!#k<:!#v=6!w,+!uv$k!sR&p+05N!$[\%!v/%!$&7&O3e!$&[+g05[3!s?'6O?Q7jQLQQLTg05\O!$1k3p+066fPQ2Up+061fHQ4WO9!s[$RQLSQ7!1\X+fPQ1PO2SMu!$7L&]p!#m$2O1SMvO3SM!1XU/fPQ2!s`$x!s`$i!sc0fmO2SMyQ1!w9%3SMz!sb3RO2SM{Q1QQM5!sI%|!sI3NO2SM}!sI$3O1SM~O3SN0!u20VO2SN1!tP$!$3z'1SN2O3SN3O2SN4O2SN5O2g05]hSN6Q1=Q!uc%!&Ii&66!&IiO!v@-!s6&W!s62j!s61!&J%@!#A0%!sU,M9!s/'@Q!&IW1!1WV&!ua+!&IWO!t2%i!xM+!#ti'!zx+!&IW&N7g05^FSN8QH`!y6$O2O1QMvfLQ1PO!,uV$=QMvO2O6QMw!&$p%!yW/4!yW2N9!sH$JQ1=f0!sP0!8G~/!%1_$012J!t2&N9!#G:%=QN9QN9!|L$KfQ!td$f0O6i3@1ApB213@Q7jQMzQN5Q!xU&!1T}&N7Q!uA%2!uA'1Q!#EN&hQMy!$@8&1SN:fLQ2!uY,N:!$f3'!sv$N:!&'V'!si/!um/fnO2SN;!&BE&N<O1SN=!ut3i!uw0!$ID'!uv,g05_!3nb$!vw%QQN<Q1iQN;!#~/$N>!#iE&=!#Y0%1QO!4Ix3!3uR,!2TCE!#R%D!#Bm$=R!4%o-SN?!#Ab'N?!#@DN!tv,1!#sj&iQ8!&f;'!#Mb%Q1iQF!&\S&!#?A:f0fp!vn&6O1!w`66!$8_$!w]&fd!%4@0!9+u%=QN!w4$N>!#7#$!z$$2!z$&!y{-|QN4!y{'{!y{4R!y{,1!#|%/M!yz%@fLQ2R!yz,@!yz/{QN@!yz/!sh+4!sh-A!ye6!#Az+Y!|V61QQLpO1SNB!|^,AQNB!u\,R!u\3N0QN3!u\'}!u\4N!~t'~fLQ2N!~t,~!uE$N0!u:,LoO1SNCQ!~`5j!u'@NC!t{,CQNC!t{,N!t{0!tr%N1!tr31V!tr&N2fLQ1V!w9,2!tr%!w-/!$Ok'1SND!ty3!$SV'!tq4D!tq,DQND!#4N+V!tq/!#^_'LRe!$G5$fJf1g05_mf1Q2UQ2UQ4Wf0O5O2i3A2HrpB013!#IN$1!+0#-i3B4HDI!+\H$Bi3C4HDI!+\E$C!s:%!s2Si3D3Hms!s3$D!s+32>!s8/i3E4__rc!s4$Ei3F5__rcE!s5$F!u$$Di3G4Hinv!s4$!6F|=!uP$>i3H3Hf!uc%H!sSEI2HR!sR$I!sRC!s+$3!sL'0!sL-124000i3J1e!u-$Ji3K4Hsok!s4$Ki3L3Hfb!s3$Li3M3Hv!s3%Mi3N5Hpin!vH%Ni3O4Hsc!wA%Oi3P4Hsc!w]%P!vX%!&xlI!;6W%5!;6W_5!;6W'5!;6W8fH!#\73HfD!#9m%Q<FQ1h!6>I%!&av%!;6$<5!;6$Mei3Q3A!+c:%Q!s+%i3R3RP!#W[$Ri3S3RS!s3%S!s9%!s2%i3T3Emi!s3$Ti3U3Eb!w2%Ui3V3Eb!w1%Vi3W4HdcF!s4$Wi3X4HdcN!s4$Xi3Y5Hcod!xW%Yi3Z2E!{0%Zi3[3HD7!s3$[i3\2H!s?%\i3]1!s1%]i3^4Elen!s4$^i3_3Hl!{a%_i3`2!-uw$3`i3a2!-v;$3ai3b2!-v#$3bi3c2!-vt$3ci3d3!-vp%3di3e3_H!zg$3ei3f3Cf!$G8$f!zn7!{<4D!sLCi3g3Cfc!sy$g!sS?2!sS$h5C59!s5%3h!s;'i!s;$!+hJ$i!s;'j4C18!s:%ji3k4C18!s]%ki3l4C17!x5%li3m4C16!sP%m!sj,3hi3n5C5888!s5$!vG%ni3o4Wlb!|f%oi3p3Ww!s3%pi3q3P24!uA$qi3r3P26!s3$r!uN+0!u{;s3P25!sS$s!vPEt3P23!sS$t!#45Du3P2!'bL$u!sSEv3P18!sS$v!sSEw3P2!'cB$w!sSEx3P27!sS$x!sSEy3P2!z1%y!sSEz3P19!sS$z!sSE{2P!sR%{!w,E|2P!vW%|!sRE}2P!vV%}!{&E~2UW!yH$~i403UPVpB2140i413U!~8%41i422UI!s2$2i434UPV!zn$43i444UH!,`z$44i452UO!s2$5i464UPB1!s4$6i474UST!z{$47i484UST!sB%8i493US!s3%9i4:3US!sN%:i4;3MZ!{m$4;i4<1T!s1$<i4=3MH!s>%=!s9'>3MP!s9%>!s9'?3MW!s9%?!s9'@3_H!w:$4@i4A3HGR!s3$Ai4B3_H!vT$4B!w$D4C3_H!yW$4C!sSED3_H!}2$4!#4/D4E3_H!}2$4E!sSC!~#D4F3_H!~a$4F!sSEG3_H!~#$4G!sSEH3_H!zN$4H!sSEI3_H!}R$4I!uJCpB013e!sLG!#7t@!{C$4J3Hfl!xi$Ji4K4RODP!s4$Ki4L4RODS!s4$L!s:%!s2%i4M3HIN!t|$Mi4N4HOUT!s4$N!u_EO5Hstrm!sU$O!xZEP3HPB!sS$P!sSEQ3HHD!sS$Q!sSER3HPV!sS$R!sSES2HW!sR$S!sRET2HS!sR$T!sREU3Hsp!sS$U!sS=i4V2RF!wB$Vi4W2Ch!s2$Wi4X2!+^M$4Xi4Y2Cw!s2$Yi4Z3Hol!s}$Zi4[3Hao!s3$[!weE\4Eout!sT$\!sTE]3Ein!sS$]!ubE^2Lh!sR$^!sRE_2L!v5%_!sRE`2Lw!sR$`!{TEa4HGO!#5y$ai4b3HR!s3%bi4c2HC!sm$c!s+$Gi4d2MF!s2$d!|{G!~D-!sL?!~=Di4e3HR!tY%!~DD!wiCp!#320!sL>!#32,!x]<f2Zs!tf$f!sxG4W!v/HX!sLHY!xJC!v{%i4g2MP!s2$g!w/Eh2M!}`%h!tRG!#6rDi4i3Hpb!sy$i!syG!#H=E4j3Har!sy$j!sSEk3Hs!z~%k!sS'1!{s<l4El!6D}$4li4m3Eh!s3%m!xxEn3Ew!sS%n!sS=i4o3HS!#;v$oi4p3HRZ!s3$p!t/Eq2H!#8E$q!u>+0!u>;r4Hf!vA&ri4s4HDl!#4p$si4t3H!#Ln$4ti4u3H!#L$$4ui4v3Hse!s3$vi4w4Hsn!tx%wi4x4Hsn!tY$4xi4y4Hpl!#=2$yi4z4Hsl!sP%zi4{3Hlk!s3${i4|3Hp!#:w$|i4}4Hst!tc%}i4~3Hp!#77$~i503Q12pB0150i513Q!/T5$51!v4D523HRG!sS$2i533HDI!s3$3i541X!s1$!/T`$wi552m!u&$55i564reg!wu$56o").
Qed.

(* [comment removed for export] *)
Lemma dist_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> PLR regs X ->
  3 <= ds_prev_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_prev_match X < 2 ^ 32 ->
  0 <= ds_lookahead X <= 2 * ws -> 3 <= ds_strstart X + ds_lookahead X -> ds_prev_length X - 1 <= ds_lookahead X ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  sdist_D X < 32768 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0x23c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_slow + 0x3c4)) : word) M s6u_rom)
    /\ DI m1 M (DeflSlow6_5_free.dist_st X)
    /\ HREGS R
    /\ ILS R (ds_strstart X + 1) (ds_strstart X + ds_lookahead X - 3) (ds_prev_length X - 3) (ds_sym_next X + 3) (ds_sym_end X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG HPL Hpl Hstr Hpm Hlk Hsl3 Hpl1 Hsn0 Hsn3 Hse Hfc Hfd HDlt.
  destruct (Z_lt_le_dec (DeflSlow6_5_free.sdist_D X) 256) as [Hn|Hf].
  - exact (dist_blk_near regs m1 m X HDI HRG HPL Hpl Hstr Hpm Hlk Hsl3 Hpl1 Hsn0 Hsn3 Hse Hfc Hfd HDlt Hn).
  - exact (dist_blk_far regs m1 m X HDI HRG HPL Hpl Hstr Hpm Hlk Hsl3 Hpl1 Hsn0 Hsn3 Hse Hfc Hfd HDlt Hf).
Qed.

End Walk.
End FXG.
