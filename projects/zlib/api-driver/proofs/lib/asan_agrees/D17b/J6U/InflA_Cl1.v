(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_Dist3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_Match2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_Len3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_Len7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflMem2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_Cl1 () := KReplay.lz_vm "#%ibI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState5iregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00!vtV4D17b3J6U8InflCtx64LMEM00K!whr2iw01C=!to]9InflA_Cl1?!s0&odelens13FXG6CodeL13CJSC!u0e:!u0&Inv4RINVC!vwg5cv_NI!sqmOC56Stdlib6ZArith6BinInt1Z2lt!{C>Z01C!xKr7ir_have!t`<3add!tCwbits!ua@2!tDs9code!tF$!{3~!{3%5cent!wryold!zG_!u5$Need65pull1!#4I15Logic3and00!{VdDec65LFIXc!t482eq00C8!vBUPropExec4getrK!#6}C!#8:,!tL-4True01C9!tNT2E1:SymEx2Expr2zw!~wlP0!yIs6ir_put!zHus!#3<$!s~vnlen!s~s8is_ndis!v#t:is_lenbits!xtlI0!#73<mul!sC=pow!sC<4ones!~0ictab6!vgzcod!ykvr_next!vW=oppI!#:%>!wW>sub!#=c=e!#5O9x00I!#5OT6CatSim6msteps!#7G]D6U6Segs6u8s6u_segs!#7-_mkstC!#7-?7Z_to_bv!u%f7s6u_rom!|~lsp!sqh4cv_S!tclZP!sqlR0!sqh6ic_ret!y?V5Hoare6ret_ok!y>A4BvWf!upiic!xHk8IMG6_TO!wYi9INF_FRAME!suh;INF_SCRATCH!#48;6modulo!vwl!z\j4ic!|Akic_I0!sqlP!sqmWB!~#l!sqoN!#:88or0!uqi8ic_flush!sticv!stn7ic_TOT!u_i7cv!ssm8ic_hook!#D{lfa!sqm!#7?h6cv_opq!srh9ic_nofastI!#OJ<!#;Elo_Z!srioffimg!tfnS!srnI!srnP!srnW!~[ld_fZ!#UOX6SymAux3sep!t\oS!ssoI!ssoP!sso!x0oZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbelo!#cNh6lm_rod!srdRod6:rod6_clear!tjh5lm_sc!sq_3IS6;is6_scalarsK!#9<T3J6S8ISLayout7is_ptrs!#r7t9iset_hea!#qts3w_!#Evlhd!{xilm_lens!#=lYMemRel5cellsK!#}C:3nat!#~R-!sE7!x5g6ZIface7arr_ge!#l&w!vI$!w>kwork!tsw!s~Z!ts58lm_cod!#ivW!#mmC!t#[!#688winC!#w87not!#3$u_wind!#8Gi5lm_i!#qpuc_in!#tqu3w_c!w}lo!tnxr!x`uc_outbuf!x`lz!{bi4izs6!tclf!#>mh7iframe6!#6$koutc!#:@_4cell!y+s6ir!{#Z!#6i8leftc!tss7ir!t#$!ttlmap_f!wS`6mapped!t`pZ!stpS!stpP!stpW!y8s5ir_in!#oi;=pow_lt_mono_r!#CL;4list01I4!sm&9micromega:ZM!s1';!t&%!u'$!$B|=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!$:-:1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!v^I3!|@<>pow_pos_nonneg!sN<:pow!sJ&!|eB2K!|eM2!u5D5Psatz06!sOK!tLO1!}k@3!sD@2!}kF8!{fE!#Px<!$O\&2!skE7!tZF5!#70e!$MM-C!$MMX!#Re>!$=iu:ic_next!#Kzu;ic_avail!t&z!u,$!#K9u<!u-+!t'v;ic_tota!v3w<!t&+!u/v8ic_adler!u+wdata_type!}:q;tab_ok_root!$Zmr8codetype!#^'g!u'-3cat!sxq7root_o!#\4dDec6;ctab6_rang!wtr4cext!trocell!$H{h<ones!uj%15!#9eD3!#?ZH1!tj_;InflArmLib6:!u`$_bm!#n/`!sy/4!sso:bmod!v]%!#<wE3!w#E4C!#n/X7InflMem?!$]Z'!{/&!sua>!su$val!{}l!#3q4_val!{2h9clo!tv\!su53clo!#C%+5Lists7ListDef6Forall02I!$,<[Ex28sidecond00C!snac_denot!slY9!sl%Tac3mkEC!#of;app!xof;!xo&Arms5BITSv!u+c6NoVa!#5f`!#3#/famA!vhdF0'K!y2i1K!$uP?5Instr;branch_!sX$2K!$c;b4e!#Kh$!sni!u8U6!tHj3!wJj5!t^j>!snj9!snj!w-k@!xPG5aluop!wZ[!tB48!snj=!#ZQA!{lk;!snj:!snj7!#\M59SatDivModCZ_mod!#[=%!#[D'!#@qC7!$H675False!#;+Z!$p[-ed!#|,78eq_ind_r!$c,^3rdn!#Z2C1!%,^:?!s<26BvBase=bytes_le_to_Z!#nN_!sq&read_atC3!$^f$7tactics<f_equal_help!#`Z;7add_0_r!$lv<land!wnd4zalu!#>ke?!#>k%GarbBase;BITSv_b!#ez$!#`|K!#HGE5!#EYhidx1_exec!#?tj8bmod_ge!$n\<4lxo!x>=3lt!$n?<8ltb_spec!#iL;8BoolSpec00!}/89!~8$_in!}N96eq_sym!sB<i!z&X!#Kh-=ctab!{z%!#Jfj>!sy,lo16!szh4cen!$sg=div!#Lqient!%-A$!y#=or!t:h:!t:$reasm!#M=B1!#LM_9scs!#LNh=!t^%_of_rev!#rC73and01!#<Qi4!u#c7pins_ok!#s|<prod00I!t~i!#tl=!t6$1!#qAJ5!sOK7!#>Qdv!#POc8vb_goals!w,<3nat!$a^`!#[|/h!#[|'!sylw!sy,!vpc3vf1!vqdf!vq&!{hdrg!so$!#Y__6region00K!slg!#4|`7fla!${-$!z&;s!#B_Z!tv'sok!t/@fs!#6Hc8!w]&!xNd;symex!$&T$C<!{s]!%Am@4ilC!{:d4RVal!yX`9sym_stat!%P/?1Z!#S&k<!|Easentry!#9UZ!uk5!#cm`3run!z,d!uH$!t]%!|/<6length!~Earegs_ok!~$b_reg!|rd6reg_i!vZd7changed!sndsr_pi!$Z&[!sn%5sr_i!#5~ainv!whc4s_pc!sh`9mem!#F\^!v-+_log!%?L=N00!%5q@;bv_unsigned!sPA5bv_eq!$;&9x01!#ZA;tra!xeb6s!$^2$!#5ub6szwrap!#^ABdiv!#^A0!tGV!#vN/zalu_sll_small!#D+j<pull_hold_lt!wD85proj1!$F{Ae!$F{%!wh]Aux>!vx%32!uY%!#YpD!$=6K4!sr>3Pol01!$/1r!%gb%!$kBs6ir_ret".

Module InflArmLib6e.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Lemma le2_eqm : forall a b, a mod 2 ^ 16 = b mod 2 ^ 16 -> Z_to_le_bytes 2 a = Z_to_le_bytes 2 b.
Proof.
  intros a b H. rewrite <- (SymExec.Z_to_le_bytes_mod 2 a), <- (SymExec.Z_to_le_bytes_mod 2 b). change (8 * Z.of_nat 2) with 16. rewrite H. reflexivity.
Qed.
Lemma le2_wrap16 : forall a, Z_to_le_bytes 2 a = Z_to_le_bytes 2 (wrap16 a).
Proof. intros a. apply le2_eqm. rewrite wrap16_mod. rewrite Z.mod_mod by lia. reflexivity. Qed.

Section S.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Lemma LMEM_store_lens : forall s c r M i val b,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    0 <= i < 320 -> arr_len (is_lens s) = 320 -> Z_to_le_bytes 2 val = Z_to_le_bytes 2 (wrap16 b) ->
    LMEM v (mkW (iset_lens s (arr_set (is_lens s) i (wrap16 b))) c r) (wbytes M (zw (cv_S v + 168 + 2 * i)) (Z_to_le_bytes 2 val)).
  Proof.
    intros s c r M i val b HM Hput Hi Hlen Hvb.
    open_ictx C. open_lmem HM. rewrite Hvb.
    constructor; cbn [w_s w_c w_r].
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6_TOP in CoS. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx CoS Hi CS. cbn. lia.
    - replace (is6_scalars _ _ _ (iset_head (iset_lens s _) (cv_hd v))) with (is6_scalars (wbytes M (zw (cv_S v + 168 + 2 * i)) (Z_to_le_bytes 2 (wrap16 b))) (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s (cv_hd v)))
        by (destruct s; reflexivity).
      apply (is6_scalars_lens_cell M (cv_S v) _ (iset_head s (cv_hd v)) i (wrap16 b) Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia | exact Hi].
    - replace (is_lens (iset_lens s _)) with (arr_set (is_lens s) i (wrap16 b)) by (destruct s; reflexivity).
      intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite Hlen.
      replace ((0 <=? i) && (i <? 320)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite Bool.andb_true_r.
      pose proof (cells_write_cell s6u_segs M (cv_S v + 168) 2 2%nat 320 (arr_get (is_lens s)) i (wrap16 b) Mlens ltac:(cbn; lia) Hi ltac:(clear - CS; lia) ltac:(clear - CS; lia) j Hj) as X.
      cbv beta in X. rewrite Z.eqb_sym. destruct (j =? i); exact X.
    - replace (is_work (iset_lens s _)) with (is_work s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | cbn; lia].
    - replace (is_codes (iset_lens s _)) with (is_codes s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | cbn; lia].
    - replace (is_window (iset_lens s _)) with (is_window s) by (destruct s; reflexivity).
      intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CSW. cbn. clear - CSW Hi CS CWB Hwn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. specialize (CSI ltac:(lia)). unfold sep in CSI. cbn. clear - CSI Hi CS CI0. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. specialize (CSP ltac:(lia)). unfold sep in CSP. cbn. clear - CSP Hi CS CP0 Hput. lia.
    - apply (izs6_other v C); [exact Mzs | lia | cbn; lia | unfold sep in CZS; cbn; clear - CZS Hi CS CZP; lia].
    - apply (iframe6_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6_ok, INF_FRAME; unfold sep in CfS; cbn; clear - CfS Hi CS Csp; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfS; cbn; clear - CfS Hi CS Csp; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Mleftc |- *; apply (cell_write_other _ _ _ _ _ _ _ Mleftc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfS; cbn; clear - CfS Hi CS Csp; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.
End S.
End FXG.
End InflArmLib6e.
Export InflArmLib6e.

Module InflNeed6b.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


Section NeedLoopS.
  Variable v : icv.
  (* [comment removed for export] *)
  Variable s : inflate_state.
  Variables (n pcH pcE : Z).
  Variables (JS JE : icall -> iregs -> bvmap 5 word -> Prop).
  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).

  Hypothesis C : ictx v.
  Hypothesis Hn : 0 < n <= 56.
  (* [comment removed for export] *)
  Hypothesis STEP_H : forall c r R M,
    LMEM v (mkW s c r) M -> JS c r R -> RINV NI NO r -> CINV NI NO c ->
    ir_bits r + 8 < n -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 pcH) M s6u_rom) (mkst R1 (Z_to_bv 64 pcH) M s6u_rom)
               /\ JS c (pull1 c r) R1.
  (* [comment removed for export] *)
  Hypothesis STEP_E : forall c r R M,
    LMEM v (mkW s c r) M -> JS c r R -> RINV NI NO r -> CINV NI NO c ->
    ir_bits r < n -> n <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 pcH) M s6u_rom) (mkst R1 (Z_to_bv 64 pcE) M s6u_rom)
               /\ JE c (pull1 c r) R1.
  (* [comment removed for export] *)
  Hypothesis DRY : forall c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> JS c r R -> RINV NI NO r -> CINV NI NO c ->
    ir_bits r < n -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 pcH) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.

  Lemma need_loop_s : forall k c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> JS c r R -> RINV NI NO r -> CINV NI NO c ->
    ir_bits r < n -> n <= ir_bits r + 8 * Z.of_nat k ->
    match NEEDBITS_k k n (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 pcH) M s6u_rom) (mkst R1 (Z_to_bv 64 pcE) M s6u_rom)
        /\ JE c r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ n <= ir_bits r1 < n + 8
        /\ LMEM v (mkW s c r1) M /\ RETC v (mkW s c r1) M
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 pcH) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV NI NO r1 /\ same5 r r1 /\ ir_have r1 = 0 /\ ir_bits r1 < n
        /\ LMEM v (mkW s c r1) M /\ RETC v (mkW s c r1) M
    | ARet _ _ => False
    end.
  Proof.
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    induction k as [|k IH]; intros c r R M HM HRC HJ HR HC Hb Hk.
    { exfalso. cbn in Hk. lia. }
    rewrite NEEDBITS_k_S. replace (ir_bits r <? n) with true by (symmetry; apply Z.ltb_lt; exact Hb).
    pose proof HR as (R1' & R2' & R3' & R4' & R5' & R6' & R7' & R8' & R9' & R10' & R11').
    destruct (Z.eqb_spec (ir_have r) 0) as [Hz|Hz].
    - destruct (DRY c r R M HM HRC HJ HR HC Hb Hz) as (R1 & Hms & HL).
      exists r, R1. split; [reflexivity|]. split; [exact Hms|]. split; [exact HL|]. split; [exact HR|].
      split; [apply same5_refl|]. split; [exact Hz|]. split; [exact Hb|]. split; [exact HM | exact HRC].
    - destruct (pull1_RINV NI NO s c r ltac:(lia) ltac:(lia) HR HC ltac:(lia) ltac:(lia)) as [Ep HR1].
      rewrite Ep.
      assert (HM1 : LMEM v (mkW s c (pull1 c r)) M) by (apply (LMEM_regs v s c r c (pull1 c r) M HM); reflexivity).
      assert (HRC1 : RETC v (mkW s c (pull1 c r)) M) by (eapply RETC_regs; [exact HRC | reflexivity]).
      assert (S5 : same5 r (pull1 c r)) by (repeat split; reflexivity).
      destruct (Z_lt_le_dec (ir_bits r + 8) n) as [LT|GE].
      + destruct (STEP_H c r R M HM HJ HR HC LT ltac:(lia)) as (R1 & Hms1 & HJ1).
        specialize (IH c (pull1 c r) R1 M HM1 HRC1 HJ1 HR1 HC ltac:(cbn; lia) ltac:(cbn; cbn in Hk; lia)).
        destruct (NEEDBITS_k k n (mkW s c (pull1 c r))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (r2 & R2 & -> & Hms2 & HJ2 & HR2 & S2 & B2 & HM2 & HRC2). exists r2, R2.
          split; [reflexivity|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJ2|]. split; [exact HR2|].
          split; [exact (same5_trans _ _ _ S5 S2)|]. split; [exact B2|]. split; [exact HM2 | exact HRC2].
        * destruct IH as (r2 & R2 & -> & Hms2 & HL2 & HR2 & S2 & Z2 & B2 & HM2 & HRC2). exists r2, R2.
          split; [reflexivity|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL2|]. split; [exact HR2|].
          split; [exact (same5_trans _ _ _ S5 S2)|]. split; [exact Z2|]. split; [exact B2|]. split; [exact HM2 | exact HRC2].
      + destruct (STEP_E c r R M HM HJ HR HC Hb GE ltac:(lia)) as (R1 & Hms1 & HJ1).
        rewrite NEEDBITS_k_done by (cbn; lia).
        exists (pull1 c r), R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJ1|]. split; [exact HR1|].
        split; [exact S5|]. split; [cbn; lia|]. split; [exact HM1 | exact HRC1].
  Qed.
End NeedLoopS.
End FXG.
End InflNeed6b.
Export InflNeed6b.


Module InflA_Codelens1.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvTab.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflDec6.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

(* [comment removed for export] *)

Definition ilC1 : cfg := ilSx [(addr! (AddrU.f_inflate + 0xa88)); (addr! (AddrU.f_inflate + 0xaf4))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section CodeL1.
  Variable v : icv.
  Variables (s : inflate_state) (c : icall).
  Hypothesis C : ictx v.
  (* [comment removed for export] *)
  Variables (b0 h0 n0 : Z).
  Hypothesis Hb0 : 0 <= b0.
  Hypothesis Hn0 : 0 <= n0.
  (* [comment removed for export] *)
  Variable ext : Z.
  Hypothesis TD : tab_ok CODES (cat (is_codes s) (is_lencode s)) (is_lenbits s) ext = true.
  Hypothesis Hext : ext <= cext (is_lencode s).
  Hypothesis Hofs : cofs_ok (is_lencode s).
  Hypothesis CI : CINV (cv_NI v) (cv_NO v) c.
  Hypothesis Hhv : 0 <= is_have s < 2 ^ 32.
  Hypothesis Hnd : 0 <= is_nlen s < 2 ^ 31 /\ 0 <= is_ndist s < 2 ^ 31.

  Local Abbreviation db := (is_lenbits s).
  Local Abbreviation A := (ctab6 v (is_lencode s)).
  (* [comment removed for export] *)
  Definition cent1 (h : Z) : Z := cat (is_codes s) (is_lencode s) (BITSv h db).

  (* [comment removed for export] *)
  Definition CK (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 16 = zw (is_have s) /\ getr R 11 = zw (is_nlen s + is_ndist s) /\ getr R 12 = zw (is_nlen s) /\ getr R 13 = zw db
    /\ getr R 19 = zw b0 /\ getr R 31 = zw h0 /\ getr R 17 = zw (cv_I0 v + n0) /\ getr R 22 = zw (h0 * 2 ^ 32)
    /\ getr R 15 = zw (Z.ones db) /\ getr R 14 = zw A /\ getr R 21 = zw 1.
  (* [comment removed for export] *)
  Definition CJS (r : iregs) (R : bvmap 5 word) : Prop :=
    CK r R /\ getr R 25 = zw (ir_hold r) /\ getr R 23 = zw (ir_have r) /\ getr R 6 = zw (ir_have r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 28 = zw (cv_I0 v + ir_next r)
    /\ getr R 5 = zw (ir_bits r) /\ getr R 7 = zw (ir_bits r) /\ getr R 20 = zw (- ir_bits r)
    /\ b0 + 8 * (h0 - ir_have r) = ir_bits r /\ n0 + (h0 - ir_have r) = ir_next r /\ 0 <= h0 - ir_have r.
  (* [comment removed for export] *)
  Definition CJE (r : iregs) (R : bvmap 5 word) : Prop :=
    CK r R /\ getr R 25 = zw (ir_hold r) /\ getr R 23 = zw (ir_have r) /\ getr R 6 = zw (ir_have r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 28 = zw (cv_I0 v + ir_next r)
    /\ getr R 5 = zw (ir_bits r) /\ getr R 7 = zw (ir_bits r) /\ getr R 20 = zw (- ir_bits r)
    /\ getr R 24 = zw (cent (cent1 (ir_hold r))) /\ getr R 29 = zw (cent (cent1 (ir_hold r)) / 2 ^ 8) /\ getr R 30 = zw (code_bits (cent1 (ir_hold r))).

  Ltac open_djs HJ :=
    let X := fresh in pose proof HJ as X; unfold CJS, CK in X;
    destruct X as ((HF & G9 & G16 & G11 & G12 & G13 & G18 & G31 & G17 & G21 & G15 & G14 & G20) & G22 & G24 & G6 & G25 & G28 & G5 & G7 & G19 & Ib & In & Ih); open_fixc HF.

  Definition cpins1 : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (16, EVar 51%nat); (11, EVar 52%nat); (12, EVar 53%nat); (13, EVar 54%nat);
     (19, EVar 47%nat); (31, EVar 48%nat); (17, EAdd (EVar 43%nat) (EVar 49%nat)); (22, EShl (EVar 48%nat) 32);
     (15, EVar 45%nat); (14, EVar 46%nat); (21, ELit 1);
     (25, EVar 40%nat); (23, EVar 36%nat); (6, EVar 36%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat)); (28, EAdd (EVar 43%nat) (EVar 44%nat));
     (5, EVar 41%nat); (7, EVar 41%nat); (20, ESub (ELit 0) (EVar 41%nat))].
  Definition cvb1 : list (nat * Z) :=
    [(45%nat, 2 ^ 15); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31); (49%nat, 2 ^ 31); (50%nat, 65536);
     (51%nat, 2 ^ 32); (52%nat, 2 ^ 32); (53%nat, 2 ^ 31); (54%nat, 16); (55%nat, 65536)].

  (* [comment removed for export] *)
  Ltac c1_side Hby Rbits Rhold Hb64 Rt1 Rt2 TAB HA0 HA1 Hext :=
    cbn [famA]; rewrite ?bmod_get by exact Hby;
    rewrite ?idx1_exec by (first [exact Rhold | exact Hby | clear - Rbits Hb64 Rt1; lia]);
    rewrite ?cent_reasm, ?cent_bits;
    lazymatch goal with
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => match goal with |- context [BITSv ?h ?n] => tab_read2 TAB (BITSv h n); pose proof (BITSv_bound h n ltac:(lia)); lia end
    | |- 0 <= _ /\ _ <= 2 ^ 64 => match goal with |- context [BITSv ?h ?n] => generalize (BITSv_bound h n ltac:(lia)); clear - HA0 HA1 Hext Rt2; intro; lia end
    | |- context [if _ <? _ then 1 else 0] => match goal with |- context [BITSv ?h ?n] => pose proof (BITSv_bound h n ltac:(lia)); ub_ptr_side end
    | |- exists _, _ => idtac
    | |- _ => first [ assumption | match goal with |- context [BITSv ?h ?n] => pose proof (BITSv_bound h n ltac:(lia)); lia end | idtac ]
    end.

  Ltac cj_close HR Hfr r Hby Rbits Rhold Hb64 Hh Rnh Rnx0 CI0 :=
    let Q22 := fresh in let Q24 := fresh in let Q6 := fresh in let Q25 := fresh in let Q28 := fresh in
    let Q5 := fresh in let Q7 := fresh in let Q19 := fresh in let Q23 := fresh in let Q29 := fresh in let Q30 := fresh in
    symex_reg HR (25%bv : reg) as Q22; symex_reg HR (23%bv : reg) as Q24; symex_reg HR (6%bv : reg) as Q6; symex_reg HR (26%bv : reg) as Q25;
    symex_reg HR (28%bv : reg) as Q28; symex_reg HR (5%bv : reg) as Q5; symex_reg HR (7%bv : reg) as Q7; symex_reg HR (20%bv : reg) as Q19;
    symex_reg HR (24%bv : reg) as Q23; symex_reg HR (29%bv : reg) as Q29; symex_reg HR (30%bv : reg) as Q30;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite ?cent_reasm in Q23; rewrite ?cent_reasm in Q29; rewrite ?cent_reasm, ?cent_bits in Q30;
    unfold CJS, CJE, CK, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ assumption
          | lazymatch goal with |- LFIXc _ _ => lfixc_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q22; rewrite zalu_sll_small; [f_equal; lia | clear - Hby; lia | clear - Rbits Hb64; lia
              | clear - Hby Rbits Hb64 Rhold; pose proof (pull_hold_lt _ _ _ Rhold (proj1 Rbits) Hby); assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia]
          | rewrite Q24; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q6; f_equal; lia
          | rewrite Q25; f_equal; lia
          | rewrite Q28; f_equal; lia
          | rewrite Q5; f_equal; lia
          | rewrite Q7; f_equal; lia
          | rewrite Q19; f_equal; lia
          | rewrite Q23; f_equal; f_equal; f_equal; lia
          | rewrite Q29; f_equal; f_equal; f_equal; f_equal; lia
          | rewrite Q30; f_equal; f_equal; f_equal; lia
          | lia
          | match goal with |- ?G => idtac "CJ LEFT" G end ].

  Ltac c1_prep C TD Hofs HM Rt1 Rt2 Rt3 HA0 HA1 TAB Hones :=
    pose proof (tab_ok_root _ _ _ _ TD) as (Rt1 & Rt2 & Rt3);
    pose proof (ctab6_range v (is_lencode s) C Hofs) as [HA0 HA1];
    pose proof (ctab6_cells v s c _ _ (is_lencode s) C HM Hofs) as TAB;
    pose proof (ones_range15 db Rt1) as Hones.

  Lemma cl_step_H : forall r R M,
    LMEM v (mkW s c r) M -> CJS r R -> RINV (cv_NI v) (cv_NO v) r -> 0 < ir_have r -> ir_bits r + 8 < 64 ->
    ir_bits r + 8 < code_bits (cent1 (ir_hold (pull1 c r))) ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xa88))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xa88))) M s6u_rom)
               /\ CJS (pull1 c r) R1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Cl1 ()) [] "#::6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g001Hg0024S10g002RS11g0037S12g003\S13O1O1S14O1S15g004AS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g004dS1?Q!sv&8!sd%@O1pB1!tl%5Fp,1vg006RS1Ap,1sp,1cf2O3f0O3g007gS1Bf3f2O2g009LS1Cg00:_S1Dp,1vO1g00;jS1E!s4%f4!s\$=5S1Fg00=QS1Gg00=oS1Hf5O1O2Q!s?$?GS1Ig00?dS1Jf6!sm$A<S1K!tt$S1LO2Q1KQ!uL%M!s\$Q1IQ1Jf7O1Q1L!t\$AZS1Ng00C4S1Og00D[S1Pg00F3S1Q!u>$7O2O1!s$$2f4Q1Bf8f7!sa$G?S1RQ1Rg00GZS1Sp,1vf8O2!s9%HeS1T!v_%I?S1Uf8g00J@S1VQ15!tf$1Q!wK%WO1S1Xg00JcS1YO3S1Z!t-$K?S1[Q!uY$LCS1\!vJ+MNS1]f9O1!th$3Q1RQ!t9$Q1Uf8Q!t/,!xG$^Q!sz%_O2Q1[g00NeS1`p,1s!x8%a!sg>1Q!yi%bO1S1c!so&d!so$!tf%P=S1e!sr%g00QUS1f!t$&2S1gO1S1h!t,>!zN%1!zQ+iO1S1jO1S1k!t:&l!t:&e!t~,m!t~A!sj$nO1S1o!sj&p!uo'RnS1q!so,r!soA!w\$sO1S1t!so&u!so$p,2b0!w=@1!s%-!uP&vO1S1wO1S1xO1S1y!sx&z!sx'h!sxD!{8${O1S1|!sc&}!wN-TIS1~!y6%p,2n0O2O1S20!wBAbO1S21O1S22!sy%23!vI'UTS24!tf$g00V1S2!s[+!uG%26!s6$:O1S27O2S28!t@%9!t@>wO1S2:!t8&;!t8'VNQ!w[-2<O1S2=!u-AvO1S2>O1S2?!st&@!st+l!#49%X7S2A!zI+2BO1S2CO3!v}<2!{P%2DO1S2EO1S2F!t&&G!w,&K!ur+HO3O2!s$9!x0?jO1S2IO1S2J!t%&K!t%&P!~&$!xoB!wt$LO1S2M!se&N!se&H!se%S2O!sh>iO1S2P!s`&QO2Q!sT@2Q!|R$2RO1S2S!s\&T!z/'Q!z&'g00YRS2U!#4:&S2V!s{@!w|%WO1S2X!s{&YO2Q!s\@!w]$Z!sT&[!tQ&J!ui'\!s`>!y>$]!s`&^O2Q!sT@2Q!xk%_O1S2`!s\&a!yo'ZjS2b!tF+!wr,g00[GS2cQ1I!~w$Q24Q1Lg00[eS2d!|P$!wg'2S2e!y:%!sl%!tY'!sc'n0Q2eO2Q!vm&3g00\BS2fQ1G!s?$!s$7g00\^S2gQ1>!s%$Rg00]8S2hg00^;S2ig00_GS2jp,2fxf:g00`HQ1<!xS'2!#4Y,2!s/-2!sD-{!uh&!s$8S2kO2S2lf9g00`nS2mO5Q!t='0Q2lf9Q2mO5O3Q1BQ!#<@%;O2f0O2O2i202R1pB0120O2f0!v0$!#<6$:!|[2:Q1Z!z>,!#;R%Q1]f;!#;M7:Q!#;7$a!s>5dO2Q!#:53:Q!#9b$m!s>5pO2Q!#8{3:Q!#8]?:Q!#8&?:Q1}O2Q!#7G3:Q23O2Q!#6E3:Q2;O2Q!#5o3:Q2@O2Q!#500:Q2GO2Q!#4UC!w-%;!w-2;!w-;<!w-8;!w-:;!w-:;!w-:;!w-:;!w-A;!w-A;!w-:;!w-:;!w-:;!w-7;!w-C!si0<Q!#8=,=O!#8=4<Q!#7w,!sG$S2n!sJ5QO2Q!s>7!#7C4Q2U!sn$2O1S2o!sX5YO2Q!s>7!#6b+!tT&p!sJ5^O2Q!s>7!#6-$Q!#6%$!u\%!#5?4!#5|&Q!#5w,!tw$S2q!vV%!sb%!s^3n0Q2q!#5w$!sE%!#5r%q!wE:!#5m,Q2hQ2i!#4G'>Q2lf=Q!#4[4=!#4[4?!#4[&!#4U&!#Lf$f0!|P'=!xX2>!|P;?!|P8>!|P:>!|P:>!|P:>!|P:>!|PA>!|PA>!|P:>!|P:>!|P:>!|P7>!|PP?!vv;@!vv8?!vv:?!vv:?!vv:?!vv:?!vvA?!vvA?!vv:?!vv:?!vv:?!vv7?!vvA!sg0@!#4F-A!#4F5@!#4F-!sG$S2r!sJ5QO2Q!s>7!#4F8A!#4F&s!sX5YO2Q!s>7!#4F+!tT&t!sJ5^O2Q!s>7!#4F/A!#4FM!tw$S2u!vV%!sb%!s^3n0Q2u!#4F$A!#4F-u!wC7!#4F?BQ2lfA!#4F5A!#4F4C!#4F<!uo'A!|@;B!|@8B!|@:B!|@:B!|@:B!|@:B!|@AB!|@AB!|@:B!|@:B!|@:B!|@7B!|@NC!vE:C!vE:C!vE:C!vE:C!vEAC!vEAC!vE:C!vE:C!vE:C!vE7C!vE?!se0D!#3]-E!#3]5D!#3]-!sG$S2v!sJ5QO2Q!s>7!#3]8E!#3]&w!sX5YO2Q!s>7!#3]+!tT&x!sJ5^O2Q!s>7!#3]/E!#3]M!tw$S2y!vV%!sb%!s^3n0Q2y!#3]$E!#3]-y!wA5O!#3]@FQ2lfE!#3]5E!#3]4G!#3]DE!{g:F!{g:F!{g:F!{g:F!{gAF!{gAF!{g:F!{g:F!{g:F!{g7F!{gLG!v':G!v':G!v':G!v'AG!v'AG!v':G!v':G!v':G!v'7G!v'=!sc0H!~j/I!~j6H!~j/!sG$S2z!sJ5!~j$!s>6!~j9I!~j'{!sX5!~j$!s>6!~j,!tT&|!sJ5!~j$!s>6!~j0I!~jN!tw$S2}!vV%!sb%!s^3n0Q2!x7$!uN%!~j+}!zD5O!~jAJQ2lfI!~j6I!~j5K!~jEI!{M:J!{M:J!{M:J!{MAJ!{MAJ!{M:J!{M:J!{M:J!{M7J!{MJK!ui:K!ui:K!uiAK!uiAK!ui:K!ui:K!ui:K!ui7K!ui;!sa0L!~6$S2~!~9&M!~96L!~9/!sG$S30!sJ5QO2Q!s>7!~99M!~9&3!t<6YO2Q!s>7!~9,!tT&2!sJ5^O2Q!s>7!~90M!~9N!tw$S3!vc$!sb'!s^3n0Q3!wx$!uN%!~9'3!#Rq:!~9=NQ2lfM!~96M!~95O!~9EM!{6:N!{6:N!{6AN!{6AN!{6:N!{6:N!{6:N!{67N!{6HO!uO:O!uOAO!uOAO!uO:O!uO:O!uO:O!uO7O!uO9!s_0P!}]%34!}]&Q!}]6P!}]$S35!}`&!sJ$S36!sM5QO2S37Q!sA7TO2S38!}f6Q!}f'9!s[5YO2S3:Q!sA7[O2S3;!}l&!t`&<!sM5^O2S3=Q!sA7aO2S3>!}r,Q!}rN!u'$S3?!vn%!sb%!s^3n0Q3?!}r%Q!}r/?O2!s$7!}r>RQ2lfQ!}r6Q!}r5S!}rEQ!{1:R!{1AR!{1AR!{1:R!{1:R!{1:R!{17R!{1FS!u5AS!u5AS!u5:S!u5:S!u5:S!u57S!u57!s]0T!#G,-U!};6T!#;r-!sG$S3@!sJ5QO2Q!s>7!#;r8U!}2'A!sX5YO2Q!s>7!#;r+!tT&B!sJ5^O2Q!s>7!#;r/U!|~N!tw$S3C!vV%!sb%!s^3n0Q3C!|~%U!|~/CO!|~SVQ2lfU!|~6U!|~5W!|~EU!zWAV!zWAV!zW:V!zW:V!zW:V!zW7V!zWDW!tlAW!tl:W!tl:W!tl:W!tl7W!tl5!s[0X!|C/Y!|C6X!|C/!sG$S3D!sJ5!|C$!s>6!|C9Y!|C'E!sX5!|C$!s>6!|C,!tT&F!sJ5!|C$!s>6!|C0Y!|CN!tw$S3G!vV%!sb%!s^3n0Q3!w&$!uN%!|C+GO!|CSZQ2lfY!|C6Y!|C5[!|CEY!z6AZ!z6:Z!z6:Z!z6:Z!z67Z!z6B[!tK:[!tK:[!tK:[!tK7[!tK3!sY0\!{Y/]!{Y6\!{Y/!sG$S3H!sJ5!{Y$!s>6!{Y9]!{Y'I!sX5!{Y$!s>6!{Y,!tT&J!sJ5!{Y$!s>6!{Y0]!{YN!tw$S3K!vV%!sb%!{Y7K!{Y%]!{Y/KO!{YS^Q2lf]!{Y6]!{Y5_!{YE]!ym:^!ym:^!ym:^!ym7^!ym@_!t1:_!t1:_!t17_!t11!sW0`!zv/a!zv6`!zv/!sG$S3L!sJ5!zv$!s>6!zv9a!zv'M!sX5!zv$!s>6!zv,!tT&N!sJ5!zv$!s>6!zv0a!zvN!tw$S3O!zv'a!zv:O!zv%a!zv/O!zvTbQ2lfa!zv6a!zv5c!zvEa!yS:b!yS:b!yS7b!yS>c!so:c!so7c!so/!sU0d!zB/e!zB6d!zB/!sG$S3P!sJ5!zB$!s>6!zB9e!zB'Q!sX5!zB$!s>6!zB,!tT&R!sJ5!zB$!s>6!zB0e!zBN!tw$S3S!zB'e!zB:S!zB%e!zB/S!zBTfQ2lfe!zB6e!zB5g!zBEe!y9:f!y97f!y9<g!sU7g!sU,!sS0h!yf/i!yf6h!yf/!sG$S3T!sJ5!yf$!s>6!yf9i!yf'U!sX5!yf$!s>6!yf,!tT&V!sJ5!yf$!s>6!yf0i!yfN!tw$S3W!yf'i!yf:W!yf%i!yf/W!yfTjQ2lfi!yf6i!yf5k!yfEi!xw7j!xw:k!xw/l!xw6k!xw/!sG$S3X!sJ5!xw$!s>6!xw9l!xw'Y!sX5!xw$!s>6!xw,!tT&Z!sJ5!xw$!s>6!xw0l!xwN!tw$S3[!xw'l!xw:[!xw%l!xw/[!xw:!tj/l!wE/m!wE6l!wE/!sG$S3\!sJ5!wE$!s>6!wE9m!wE']!sX5!wE$!s>6!wE,!tT&^!sJ5!wE$!s>6!wE0m!wEN!tw$S3_!wE'm!wE:_!wE%m!wE/_!wC8!}<=nQ2lfm!}<6m!}<5o!}<3!}6/n!xB/o!xB6o!xB/p!vl%`!sJ5!xB$!s>6!xB9p!xB'a!sX5!xB$!s>6!xB,!tT&b!sJ5!xB$!s>6!xB0p!xBN!tw$S3c!xB'p!xB:c!xB%p!xB/cO!|_Cp!vz/q!uL%d!u42p!vz&!s>6!vz9q!vz'e!sX5!vz$!s>6!vz,!tT&f!sJ5!vz$!s>6!vz0q!vzN!tw$S3g!vz'q!vz:g!vz%q!vz/gO!|<OrQ2lfq!|<6q!|<5s!|<?r!ww/s!|<6s!wt%!sG%t!sG9!w}9t!w}'h!sX5!w}$!s>6!w},!t9$S3i!sJ5!w}$!s>6!w}0t!w}N!tw$S3j!w}'t!w}:j!w}%t!w}/jO!{wAt!v]/u!v]6t!v];u!v]'k!sX5!v]$!s>6!v],!t9$S3l!sJ5!v]$!s>6!v]0u!v]N!tw$S3m!v]'u!v]:m!v]%u!v]/mO!{ZMvQ2lfu!{Z6u!{Z5w!{Z?v!wZ/w!wZ6w!wZ;x!wZ'n!sX5!wZ$!s>6!wZ,x!wZ%o!sJ5!wZ$!s>6!wZ0x!wZN!tw$S3p!wZ'x!wZ:p!wZ%x!wZ/pO!{7?x!v:;y!v:'q!u>2x!v:&!s>6!v:,y!v:%r!sJ5!v:$!s>6!v:0y!v:N!tw$S3s!v:'y!v::s!v:%y!v:/s!zlLzQ2lfy!zl6y!zl5{!zl?z!w7;{!w7%!v82{!w4%!sU5|!sU;!wK,|!wK%t!sJ5!wK$!s>6!wK0|!wKN!t\$S3!$Wg'|!wK:!$Wg%|!wK/u!z]>|!uu;}!uu8|!uu/}!uu%v!sJ5!uu$!s>6!uu0}!uuN!t\$S3w!uu'}!uu:w!uu%}!uu/w!z@J~Q2lf}!z@6}!z@4p+01@!zC?~!vu:!s_%!vx6!s?$!v{-p+01!$^^$3x!sP8!w%$!sA9!w+/!sn+!w/I!sU'2S3!$R3&!s9'!w57!$R6$!sH,!w8&y!z,;!sP$!u\2B!u\%z!uA5A!u\&!sA9!u\3B!u\QB!u\%{!u\-B!u\:{!u\+B!u\/{!ylGp+01CQ2l!sd$!yr5!s=,!yu3D!yu>!s{&!ve0DO1!yj7!$XD%!sM+E!sM<!vn3E!vnQ!$XY$3|!vn-!$X\93|!vn+!$X_-!sa%!yJ9E!u<2F!u<9E!u<5F!u<QF!u<%}!u<-F!u<:}!u<+F!u</}!y&IG!xk&F!y&9F!y&8H!y&BG!vE2H!vE9H!vE5I!vEQ!$RJ$3~!vE-!$RM93~!vE+!$RP-!sa%!xY7I!tk5J!tkQJ!tk$40!tk-J!tk940!tk+J!tk-!sa%!x0CK!wq&J!x09J!x08L!x0BK!ut5L!utQ!$Kr$41!ut-!$Ku941!ut+!$Kx-!sa%!w_+!t=BN!t=%2!t=-N!t=:2!t=+N!t=/!w1FO!vr&N!w19N!w18P!w19!uFBPO!uu+J!s6'!uC6!s[1!$E:$43!uW+!$Dt-43!vl6!si4R!si%4!si+R!si/4!v@CS!v%&R!v@9R!v@8T!v@A!tr4T!v:%!to&T!to-!sN1!$@:$2p+01G!%&<%!s=%!~K4V!%<g%26!%<W$45!{c&dg00b9S46!#Ap%!%:F+;O1O1S47O1S48O2S49O1S4:!#5<4!t&'1L!t&&;!t&$g00cDS4<!t#%O1S4=!sb>!tE%WO1S4>O1S4!%E@%4@!sr'dNS4A!sr,B!srA3O1!sg&C!#7N%K!%<Y01!s+1xO1S4!#=p$!s$0S4EO1S4F!t<A!%K>&!tA&GO2Q1Ug00eYS4H!vw&4GO2S4IO3!sl<!w0$!%F%%4K!sj$Q!se,KO2S4L!$6|,!ze@X!zN&W!ze9W!ze8Y!#62AXQ!yM$!xr7YQ!xd$!xQ7YQ!x3$!wx7YQ!we$!v}7Y!vO$Q!vO4Y!v$$Q!v$0!sa2Z!tZ=Z!tZ=Z!tZ=Z!tZ:Z!tZ3!wZA\!wC&[!wZ9[!wZ8]!wZB\!uc=]!uc=]!uc=]!uc:]!uc4!s_2^!t==^!t==^!t=:^!t=1!vxA`!va&_!vx9_!vx8a!vxB`!uF=a!uF=a!uF:a!uF2!s]2b!sx=b!sx:b!sx/!v>Ad!v#&c!v>9c!v>8e!v>Bd!u%=e!u%:e!u%0!s[2f!s[:f!s[,!u\Ah!uE&g!u\9g!u\8i!u\Bh!td:i!td,g00fdp,1vp,1CO2g00h0!#7b/!#:52g00i0S4M!s<-O2d!y/$1g00iS!ss,!u_$fQ1I!%\e$j^g00klS4N!t6$m;S4OO2Q!#=T&!vs&F!s7+Q2!#>1$KQ4DO1S4PO2S4QO2Q1TQ2cg00nLS4R!sU,1^O2S4SQ1GO3S4TO2S4U!t8$nl!tb11FQ1GQ!#=#'2S4V!s='I!s=+!#?3+2W!#<;$WO1S4XO2Q!tS,Q4R!sW-LO2S4Y!tN&ZO2S4[O2g0107!tN8<!tN,\!tN-<!tN3!#>&+2Q4!tZ&]!#=|-!un$_!te3<!v50`!te&aO2S4b!te$1A!te7!#\u&O2S4c!te,!#]4'!%kL&!u~&S4d!xU&4J!sB-S4e!s_$D!x91yO2S4fO2S4gO2S4hO2S4i!t[$2L!t[8\!sw,j!t[-!%:<'E!t[2k!z2'G!sB-S4l!s_$!s7&Q!tP%mO2O2S4n!tM$3Wp!zu4Gg014bS4o!sn,p!wn-!s=&g015mS4q!tW0g0178!#3&%2cQ!sD'!wJ&r!s='o!s=-!um&!y4+!sw,2f!sg,!vf%2MO2S4s!#72'!sX%!tv+!xs-!t0+!xs$t!t8&!s$%S4u!tx%R!ur98`S4v!ur,w!tW$!s7&Q2!}D$x!sg$9n!sg9;;S4y!tc,FQ!s4'!x}'!u=$zO2!sl$<H!sl1!so-=VS4{!so0!s4&Q!sd%!sU2>aS4|!sU0|!sU4!sR'?lS4}!sR0}!sR0!tk&A8!tk,g01BGS4~g01Bc!s=0CoS50!~o,4X!s<$E;!uO-50!}P,4^!sF$FG!uo/!{^%!|W,51Q50!}57!%vP&1GS!sf5!{b,5!tB$!|@6!sf+H_!tn2!yK'!zB,g01Ik!ua0K8S53Q2dQ2d!#7$+4NO2S54Q4OO2S55!|5$N!s4&6!v604g01L9!tF/3Q55Q56!v<04g01MF!sL/1!sO,!v154!uI+N!v1/5!t+-!u~5!s[,O`!t^8!v+44g01Pm!sR1!uR-!u84R:!sR=!u;6g01SG!sX>!u85g01TT!t^>!u88Uap!vv3!u/-!v|@V!~N/!v|%!sa0!w&>X;!tv2!s^-!tv9YH!sX1!tg4!v0:ZUp!uV3!sa5!tA6!ty+[bp!u\3!t84!sg@\o!sg-2f!#@f511Q2LO1S57O1S58O2S59!|l$^<!sa2_Q55!s@$_Kp,1vQ!&%p+p+02LO3p+02Jp+02I!ut$`W!s7$O1g01ag!sY6MO3S5:p+02K!sP%4g01c2!s7$!w\+g01d>!yb-!#9X'g01eHg01fbS5;Q5:!sQ$h!#CO'!ss$iA!tE6NO3S5<!u&$!t9$!sP$jNS5=Q2i!s=$!#A:;2!#n%&1O2Q26g01kQS5>Q5>g01l0S5?O1O1S5@!#Ap02Q2_!#Ac+g01lOS5AQ2cg01maS5BQ5;Q5<!s~%O7g01o9!u/6OO3S5C!vX$!w8%4Q!u&+M!#C>A2IO!#Z6-2Q26Q!tu54>!sJ,Q!tp&20F!tm$C!tm,21^!tm6PO3S5D!w$$!xL%!tm-N!#E,B1!vz/!tr'4JQ!v{$Q5@O1S5EO1S5F!sd-!#\~'1Q2!sb1!u4,2lS5G!u7$D!u7-4E!u76Q!{%%O!y;%4g025QS5HQ4rO1S5I!uD,P!#@c,!#K[%5>Q5?!}:-!tN+5jQ5;!t72RO3S5J!t]'!}c'27!~q$Q5!|R$P!x`%!vb-P!#3C,!tD2!#3S'!tD'8OS5Kg029hS5LQ!t:,g02;<!uq6SO3S5!yl$Q!x9%!tF-Q!#3z,!tF3]g02<HS5NQ5M!w=0=\S5OQ5L!s>&!tJ&?6!tJ6TO3S5!ue$R!wL%4g02@!}p$!s;$!sl$PO1O3g02A!#4&6U!x#%S!vz%4g02BV!se'SO2g02Cc!s]6VO3S5!uf$T!sP%4g02E0S5R!up&TQ1IQ54!#NE,!zZ,!zW&!s%%FO1S5SO1S5TO1S5UO1S5Vg02F2S5WQ5NQ5!%2#$5g02GI!tY6WO3S5X!uB$!v1%4Q!tT+U!tT&4XO2Q!s}$HWS5Y!s}$X!s}+Io!s}6X!v7%V!vC%4g02K=S5Z!s:$!#?B$!vs$L!#5}6Y!sb%W!vH%4Q!s]%W!#Ay/3g02MO!sc6Z!sc%!uH$W!sc+!#?~03g02N]!sc6[!sc%Y!u8%!sc'Y!#<S53g02Ok!si6\!si%!s_%O4Q5I!sl&[!#;u53!}8%!tp%1C!#=l,!t6&p+02!$T$%!#m\%!wl$^O1!#I?,!#mi$!s;,!#n^&!sS,!sH1!#@b&!s}-1]!s}65Y!s}9!sS+!sH1E!s}/!#WL%2Q9S5[!tT+!tH0!t6%!si+Q5W!ss,2f!s5,!#I+,!tl+2d!sF-!tT0!u?1!uW,J!s>-F!s5,Q1M!#M'/Q1P!sO1!s5'!#@F&!sn,!s$9!#^#?2_!#]h$2^!#^#7!s=&!#^#12`!#^#5!x|/`!x|7a!x|:a!x|+a!x|Ba!x|7a!x|:a!wN+a!x|;Q!xw%a!xw@a!xw+a!xw1a!xwB!tO4!u:1!xw2a!xw1a!xw<a!xw1a!xw2a!xw>!wW2b!wW:b!wW+b!wWBb!wW7b!wW:b!v-+b!wWBb!wW@b!wW+b!wW1b!wWB!tO4!u:1!wW2b!wW1b!wW<b!wW1b!wW2b!wW;!}NAc!}7&b!}N9b!}N8d!}N<!x>%d!x`:e!x`+e!x`Be!x`7e!x`:e!w7+e!x`Be!x`@e!x`+e!x`1e!x`B!tO4!u:1!x`2e!x`1e!x`<e!x`1e!x`2e!x`<!w@5f!w@+f!w@Bf!w@7f!w@:f!uo+f!w@Bf!w@@f!w@+f!w@1f!w@B!tO4!u:1!w@2f!w@1f!w@<f!w@1f!w@2f!w@9!|xAg!|a&f!|x9f!|x8h!$0T=!xI&h!xI+h!xIBi!xI7i!xI:i!vx+i!xIBi!xI@i!xI+i!xI1i!xIB!tO4!u:1!xI2i!xI1i!xI<i!xI1i!xI2i!xI:!vi2j!vi7j!vi:j!u@+j!viBj!vi@j!vi+j!vi1j!viB!tO4!u:1!vi2j!vi1j!vi<j!vi1j!vi2j!vi7!|2Ak!{s&j!|29j!|28l!#:+<!u^$l!wr7m!wr:m!vI+m!wrBm!wr@m!wr+m!wr1m!wrB!tO4]!t}1!wr1m!wr1m!wr<m!wr1m!wr2m!wr8!vR2n!vR:n!u%+n!vRBn!vR@n!vR+n!vR1n!vRB!tO4]!t}1!vR1n!vR1n!vR<n!vR1n!vR2n!vR5!{DAo!{,&n!{D9n!{D730!{D<!uh$30!w[931!v2'31!w[A!sP$!w[<!sn%W!sn,!w['!s]%!w[=!tO5]!s2-!w[3!s>'F!s5,!w[9!sO-!s5'!w[/!sE%O!{,4!v;22!tj+2!v;B2!v;@2!v;+2!v;12!v;B!tO4]!s2-!v;42!v;12!v;<2!v;12!v;22!v;3!zn@33!zW%32!zn8!s=&!zn34!#@@>!u]%4!us+4!wDB5!wD@5!wD+5!wD15!wDB5!tO+5!wD-5!wD:5!wD15!wD<5!wD15!wD25!wD4!ud26!ud@6!ud+6!ud16!udB6!ud+6!ud-6!ud:6!ud16!ud<6!ud16!ud26!ud1!z$A7!yi&6!z$96!z$88!z$<!vm%8!vm@9!vm+9!vm19!vmB9!vm+9!vm-9!vm:9!vm19!vm<9!vm19!vm29!vm2!uD2:!uD+:!uD1:!uDB:!uD+:!uD-:!uD::!uD1:!uD<:!uD1:!uD2:!uD/!y1A;!xr&:!y19:!y18<!y17!vM-<!vM+<!vM1<!vMB=!vM+=!vM-=!vM:=!vM1=!vM<=!vM1=!vM2=!vM0!ta2>!ta+>!ta->!ta:>!ta1>!ta<>!ta1>!ta2>!ta,!x-A?!wo&>!x-9>!x-8@!#A'8!uj+@!uj+@!uj-@!uj:A!uj1A!uj<A!uj1A!uj2A!uj-!t45B!t41B!t4<B!t41B!t42B!t4'!vvA!$rV%3!$rV83!$rV73D!{~<!u=+D!u=1D!u=<E!u=1E!u=2E!u='g02RO!s>,F!sw$g02S6S5\g02SVS5]O1g02TBS5^Q!s3'bS5_Q2c!s3$U@S5`!s3+^S5ag02VBS5b!s;'VmS5cg02WLS5dQ5dg02WlS5eg02XLS5f!#qK$Y7S5gQ2c!$KI+S5hg02YZS5iQ!sA%26O2S5jO4g02ZAS5kO7g02ZaQ!t;&Q5eO2S5lg02[Cf0f2g02\5S5mg02\OS5ng02\oS5oO2S5pQ1TQ!s9$]Of0f2O2Q5oO3dg02^;!tW$Gf1O3O4S5qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wA$!#~[%26O2f0i247__arith!sI$4Q5\!vm$Q!vu&Q!vp&Q!vk&Q5!uL-cQ!vW$Q5eQ!vM$!v,&1GO2S5rg02^ZS5s!s<'MO2S5tO4Q5kO7Q5lQ5q!u-%!tz%!tq&!yF&!sS$uf0!td%O5!yu,!x|%!y^%!yT/G!ys$4z!$?V+2_AS5v!sH31FQ1G!wy&w!{-0H!sF/!t$-!&I%$!s}&!s+%!s^&!sl%xQ4~g02_iS5y!s\,JO1f1O3pB0000i252Ha!|Q$5Q!sW$!sh'5!sX0!t60!sR$!u6%!v,$zQ5wQ5u!tp&!u`,!s+%S5{!t$&!tT&M!tM,!tG%S5|!tJ0!sh0!sF$}!{4$c!{`%`MS5~Q5]g02`mS60g02aYS61!sD%bBS62!xb$SO2S63Q!s?$Q!s:&EO2S64!s4'?O2S65O3S6!$$X$bkS67O2!z&'O3Q!}{,cWS68!t1%d5S69Q2cf2O2S6:f1Q!s5%3O2S6;O4S6<Q!~B,dSS6=!zZ8!s=:!{0?g02e7S6>!zw$!'2}%2S6?Q5iQ!{&+S6@g02eZS6AQ5d!|&C!ss&1!ss+BQ5ig02f<S6C!vE$jQ1<O3S6D!t-&O8Q!t$'!u99g02f_S6E!uUTQ5rQ5s!ta'!vn$F!uK+G!u>BFQ5iQ6B!ts'7!tsBQ!tn^?!tc+HQ6@!t9/!sz9!u2J!w#'S6IO7O8O8O8!#4>:i264__x!'+;$6i274__x!#;R$7i284__x3!s4$8!|I+Q1Ff!#4Q$S6JQ1Ff3!|x$S6K!#3B%!#;\&f!xu$L!sV$f3!#;w/!{J%M!sd%!#<;+6MQ6K!~U1!}w-6!s+$7!s+$8f0!#3b/L!#52$!s2'!#<p%LO1f5f6f7O6!#6g$i296__sat!#6w$9i2:!s6%!v3%:i2;!s6%!v=%;i2<!s6%3!s6$<i2=1H!s1$=!#>;2F!#>;0FO!$RW&p,2CIg02g!$1J6,1c!#U:,g02hVS6N!y9$K!sC$!s{$!#Nq'S6O!sS+Q!sN&O!sN,!#V4'S6P!tn+g02ihS6Q!sM'S6R!sB/kCS6S!sB,T!t-,1IQ!s\'Q!sI,!t\0U!sp/l_S6V!sp,W!sB/n;S6X!sB,Y!t41!s\&Q!sI,!uB0Z!sp$c!yT,0O2S6[Q1Ff0!t],2O2S6\!w],5A!ve/f!sp$]!wi%6]Q48!#:&+i2>1i!ym$>S6^!t;,!t1+!#Lm4!t-,O!t-/_!t-&_!t-0!t%'`Q1!wA0oXS6a!uh,FQ!s4'!yP&S6b!sX1314S6c!sX0c!sX2d!sX22QS6e!sX0e!sX2f!sU&2bQ4fO1g033jS6g!sZ0!s4&Q4f!sZ%hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6t!#I<@I!#H}%H!#I<8H!#I<7J!#I<56OQ6t!x5$PQ6s!tCAM!t+&L!tC9L!tC8N!tC7!t:$1RQ6RQ6r!tCAQ!t+&P!tC9P!tC8R!tC7!t:$1RQ6TQ6q!tCAU!t+&T!tC9T!tC8V!tC7!t:$1RQ6UQ6p!tCAY!t+&X!tC9X!tC8Z!tC7!t:$1RQ6WQ6o!tCA]!t+&\!tC9\!tC8^!tC7!t:$1RQ6YQ6n!tCAa!t+&`!tC9`!tC8b!tC7!t:$1RQ6ZQ6m!tCAe!t+&d!tC9d!tC8f!tC7!t:$1RQ6^Q6l!tCAi!t+&h!tC9h!tC8j!tC7!t:$1RQ6`Q6k!tCAm!t+&l!tC9l!tC8n!tC7!t:$1RQ6bQ6j!tC@41!t+%40!tC8!s=&!tC242!tC7!t:$1RQ6dQ6i!tCA5!t+&4!tC94!tC86!tC7!t:$1RQ6fQ6h!tCA9!t+&8!tC98!tC8:!tC7fQ6hg035Gg036aS6ug038<S6vQ5Gp,1sO1Q!'U?,6w!'VL'p,3extp,2TDO5Q!#:j+!${}&q!s[,x!s?$!s7&Q2:O2S6yO2S6z!s[&!#DO%!sY-{!t,%O2S6|!#={16!%Pi%!#WC$39NQ6uQ!tg4Q!u87f1O3O5Q5o!$NC'!#>/%}O2S6~!#FZ%zQ6~!wEA>!w-&=!wE9=!wE8?!wE7!t:$1RQ6|Q6}!tCAB!t+&A!tC9A!tC8C!tC7|Q6}g03:dp,1v!v;+p,1Cp,4HofsO4!x?$!#W#$BO2S70!s4$IQ2BQ24Q4Jg03<5!y0,1S7!#BS$4QO2S7!#B]%70Q7!#aA@4!%Nm%4!%Nm84!%Nm74!%Nm6!t:$g03=!$j[&!$TK&4J!sY$!u]1+04G!ub'9!$\j'4HQ2BQ4JQ5FQ71Q6wO7g03>Y!yq+!'O4&!#E-$2<O2S73Q1FQ2<!{&&!{C$74O2S75O2fQ!$:G$4LO1!#NU+5~Q5]Q60!#WP&4!#WY0!$^'$O2S76Q65O3S77O3S78Q!#WQ8Q!#V{+!#V_X3?kS79!tO$FQ6BO3g03@NS7:!#RU+!#S`CG!sHC!#SkC!#Tx,S7;!#Sfi!u6'O7S7<!#Sf@!ya$6!s+$7!s+$!#SN-!#Ln%!#d4$f1O3Q6L!|,%f!xY$=!}y$!#S+$f4!zX%!#RxG1Hp+04M!#x<,!yG&MO1p+0!%4&$]!zm$!#Rx&!#LH5!#MP%!z&,O3S7>!#J0$7>!#LP%g03A5p+04K!$rt5!so1O2S7?p+01kfRO6!|,,K!$g9Dg03BHS7@Q7?O1S7AO7!wU$\g03CUS7BQ7?f1!}o$000i2?1j!w3$?!sL%!uP,!sh$f!tX$C!u?&C!#Ni4?!#bu%4PO2S7DQ!#dv'4PO!#do&4Q!wT1S7E!#b}/4P!#b}37F!#b}0!sh/!sF$G!#d=&yO2S7H!tF,1y!tF,f!tF3I!#dE0y!tF5J!tF1f!tF3Kp-0!s%%!z[,!#3Z8!#3Q$FO2S7L!s:1@O2S7M!#3`%NO3!#3]%!sf8TO2S7O!s:'3Q78O3!sX+!#47&!#49-!|C$!s+&9Q2c!|,%Pf2!s5&5O2S7QO4f1Q6;O4!#4g^Q!#4b%!#aq$7O2S7RQ6BO3Q7:!s<'iO2S7S!#4sJ!#3q7g03DhS7T!sB7f7O6S7U!#4S:!s[:8O6S7V!s[R9O6S7W!v/BSQ5iQ!#fB+0Q1x!~j%X!#5^'!#dVF!#d?Dg03ELS7YQ!#9'+S7Z!w-J!xCG?Q7Z!x8%7R!s}J!#9'-!xO:H!#9Mh!vm+S7[!#f5&!#9SRi2@4__x4!s4$@i2A4__x5!s4$Ai2B4__p!#fi$Bi2C4__p!#@z$Ci2D4__p!sx%D!~m<!#:P'3f2O2f4O3Q1Rf6Q1Rf7Q1Rf8Q1Ff5!#[l%O2!$+u$1GQ2df2!#:_$!si,4Q2df3f5O2O2f6O!#wc$Gf6!s['f6O2S7\Q1RQ7\Q1Ff6!%>m$7]!#;M9!#;_C!s+$@!s+$A!s+$B!s+$C!s+$Df0Q4eQ4dQ4c!#;|2TO!$Uf%4T!'}?%p,2h0p+01\p!$uD&op+030p+04Np,3Hn0O>!#<H$!#h$$!#gv$!#gl&E!#g|$!sB%E!#:>'!s}$O2S7^Q1F!%`1$!uj%_O2g03EoQ1OQ1P!#F2,PO2!#GN$`O1!#;,+1NQ7`O1S7a!#;'%a!#=D+G>!sk4Q!sk'b!sk-g03HLS7cQ7bO1S7d!sp&d!%&L2!s%/47!%$J+!sx%eO1S7fO1S7g!tN&Ie!tN4R!tN'h!tN1K4S7iQ7hO1S7j!tN&jQ!sp+L=S7kg03L^S7lg03MfS7m!#?:%Qg03NlS7n!t-$g03P0S7oQ!#:q$2cQ49!s/'!$wr&!s5&A!s51v!s50!xs%S!s6,\!sE1]!sE15Y!sU2P!s62J!sV2W!sF2~!t,0!zK%!sE,2<!s/'B!s/%!%jE$!s1'h!s1,n!s1&Q7c!#Qw7g03PMS7pQ1I!ts-24!#D88S!#8L$q!#q7-!s;$!~Q$S7r!#Sy-7sO3S7tO1S7u!uM'!+45%!s5'g!s/'e!s>1q!s507iQ!sm%vQ5\Q2c!#>b$!s$Og03QbS7w!s0$RiS7x!z?$,1sO2S7yg03T6S7zO4S7{O3S7|g03U:S7}Q5og03VBS7~g03W4S80!%%p0!s%kVO1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8Mg03X<S8NQ1GO1O4S8OQ5~Q7lQ!v4'YDS8Pg03Z6S8QQ8QQ!v:;!sw%RO1S8SO1S8TO1S8UO1S8!ul$WO1S8XO1S8Y!si&!s4%ZO1S8[O2S8\Q8N!$3l'1S8]O2S8^Q8NQ2!v8$_O4S8`!tm/Q8PQ8NQ4PO1S8aQ80Q!t:%bO4S8!~h$7lg03[>S8dQ8\Q1G!tz$?!{w$\FQ5?Q!tI%eO4S8f!t%4Qg03]NS8gg03^V!u,'!u$$hO1S8i!sI%_^g03`fS8jQ8eQ8bO3!tY$!ur$kO2S8lO2!$09$8m!sk'!sf$nO1S8oO2S8pQ8oO4S8q!tR0!zM$aRQ8]g03bZQ8pQ8]!}:$8rQ!wz-s!s\&8d!wg$oQ8mO2S8tQ!%;E$!wx2!tE%uO1S8vO1S8wO1S8xO1S8yO4S8z!ss-t!vQ$@!xb6!sW%{O1S8|O1S8}O1S8~O1S90O1S91O4S92!uC+g03cbS93!vt%Q8b!u4$LO1O2S94g03dBQ1Lg03eJg03fRQ8gQ8yQ1^O2Q9!sK$5!%[;$96O2S97O4S98Q5\Q7lO1O3S99O3S9:O3S9;O3S9<O3S9=O3S9>O3S9?O3S9@g03gZS9A!%TZ19BQ4p!#<F&!s7$C!#M_&t!#NI19DQ9A!%^E19E!sT'!%_D+!sh,S!sh3F!#Oi%2:O2S9G!#Oi+2:!#Oi'74!s\3H!#Oi/2:!#Oi39I!#Oi/!sh0!sF$JQ7DQ7EQ7FQ!#Q='58O2S9K!tR,58!tR+59!tR3L!tR058!tR5M!tR0!sh0!sF$N!ur'7O2S9O!ur-7!tF+28!tF3P!ur17!tF5Q!$9H08!tF3R!#S}&!#:T+9S!#T',!s=-T!tU&6{!tU3U!#T40q!#g@+!t[1V!t[0!sn0!sF$WQ!$=%,4_!tE%XQ!$<y04!%0u%!$<y24!&{4$9Y!tl3Z!tl1!sR$b!tm7[!$<l:4b!t%%\!u#3]!w|'MO2S9^!w|-M!#W[+s!t_3_!w|1!$<z49`!#W[0s!tF3aQ7HQ7IQ7JQ7KQ5zQ5{Q5|Q5}!}:$!%eJ/9b!sl'!s=&O2S9c!}=-`!tm3d!sk$!#D:&!#3a$e!sT'A!sk,f!w\'!sH$g!sH'!wF4hQ2c!$Di3!#Wb$!sn$i!#WY_!#co%!$:A'9j!#QH&g03hK!swU6FQ7:Q5r!#U6&6!#Q:BQ2c!#N~%0O2S9k!#OM$f!%e#$g03hoS9l!v1/!#N\$!#c1'jO1p+04dO!s|%4i2F7__sat65!s7$Fi2G!s7&!#c6$Gi2H!s7&7!s7$Hi2I!s7&8!s7$Ii2J!s7&9!s7$Ji2K!s7%7!$7d$Ki2L!s7&!uI%Li2M!s7&!tV%Mi2N!s7&!$7g$Ni2O!s7&!#Nz$Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7%8!tx%Ui2V!s7&!tx%Vi2W!s7&!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7&!tx%[Q5H!$9>&3iLS9mQ7{Q8MO2Q!s1&!#?9%2S9nO3O1eQ!#N-+!sF$OO4eQ7kQ7lQ7|Q8`Q9?Q9BQ9DQ9EQ9FQ9GQ9HQ9IQ!#9f19KQ9LQ9MQ9NQ9OQ9PQ9QQ9RQ9SQ9UQ9VQ9WQ9XQ9ZQ9[Q9]Q9^Q9_Q9`Q!~d?bQ9dQ9eQ9h!#Wv'!s%/Q!#X&1!#cz:!#c/'7L!#cd$9oO3S9p!#c51S9q!#c68!s+-7Qf8!$P?&O4!s202!#ck56O2S9r!sM/S9sf8Q7PO4!#cr$!sS$!sD&f8!sc';!s1,!sn$7O2S9t!s;28O2S9u!t'1vO4S9wO4O4O4S9x!#4BB!$F7Wh!$H#+57O2!#4a'y!#c%::O6S9zO7S9{!$Gp}!#fW$bO2S9|!tb+}!tb;;O6S9~O7S:0!#aTN!u+y2LO2S:1!u+':2!u+;<O6S:3O7S:4!tbZ9j!t&;=O6S:5O7S:6!uf{i!uf&4>!yM,:7!t_;>O6S:8O7S:9!t_~!t_$19!t_-:!t_;?O6S:;O7S:<!t_w!#iX$!s+%!$_w+2!s%?!&$J-!#`D/:=O2!sk&48O2S:>O3!s{62R!sX,?O2O3S:@!zU-!wm/A!v4;@O6S:BO7S:C!v4+!w?AjQ5s!ud06FQ6?O3S:DQ5hO3S:E!#@E&8!s$1!#jeL!#j]$!#jU&\4__x!sF%\i2]4__x!sN%]i2^4__x!sV%^!s+$B!s+$C!s+$Di2_4__p!#kU$_i2`4__p!#kU$`i2a4__p!s~%ai2b4__p!s~%b!#:OP!$58/f7O2f!w{$F!#~|$f:O2S:GQ6M!#e1'f9O2S:Hf=O2S:IQ1RQ7=f?O2S:J!$0o'!s]%KfAO2S:LQ1RQ:KfCO2S:!sn+IQ1IQ:=!y:$Q:!sf$N!s]%OfEO2S:PQ2fQ26!sP%f8!tE%Q!$gP+!#GL0!s+J!#lCB\!s+$]!s+$^!s+$!#lU/!s+$_!s+$`!s+$a!s+$bf0Q4UQ4[Q4bQ4iQ4!$a}$J!#Es%!$WU$:RQ6y!#bv+!%_&+!%`^'!%aL'!#UZ'!sh+!#dj$!sr$!#fU%fZp+01Vp+02:p+0!%cn$kp+02lp+02m!%5$$G!zc$!#CJ$F!s+$!s8%!$VE$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[Q2f!#D8&_!#DC+^O2O2!#D93`!#D90cQ9>!#D9~!#D9JQ!#NF5!#N<a!#44'!#5x%LO2S:SO3S:T!$d=0:U!#59H6FQ!$m+'4P!#6D'!#NBJIf0!tS&V!zu&WQ2ff1!sr$!#N<2J!#N<,c!#N<&!s+$!z&~!z&Rb!z&,a!z&8c!z&1fQ9=g03jPS:X!v3$!&qI2!#nk$S:YQ2cQ2gQ5^Q1@O1S:ZQ:ZQ!$\H$1?Q:ZO1S:[g03jnS:\!tA&SQ1[f1O!$3j'O4g03knQ:Zf0O2S:]O3!#M['lPS:^f0O1Q!#n&+Q5?!tT&UO1O4O3O2i2c2bs!x4$cO2i2d1z!s3$dg03mM!ua+!$5v47AQ2dQ:Y!&>&-:_Q:Y!t>8SO1O4S:`f5!#NS~!#NS\Q!#;#:2!#NV6!$2j%UO2S:aQ77!$2_3!#NM=!#MI&:Q7QO4f2!#NG,!sU79tf:!sI-!s2/3!sO1uf4!#Mg,:bf:!#N3/9O2S:cf6!s;0:O2S:d!s|/S:e!#NC$O4!#NBY9yQ!#I`$f!#MJ~Q2cQ1jO2S:g!$/t&:5!$0xj9|!$62%B!$0xI!#N$[:2Q!#JH$h!#JH~!vK$s!#G:,iQ:;!$r||!tA+{!tA-jQ:B!tAy!#Ip-1wO2S:k!tD+l!#Is:AO6S:m!$8HeiQ!#Td'!sr,!{?\!$97$:DQ6FO3S:n!t$'!uwAn!$xE1!#KD2!#KFZ!s+$\!s+$]!s+$^i2e4__x9!s4$ei2f5__x1!#jW$f!s+$!#KK/!s+$_!s+$`!s+$a!#6yS!#K$09O2!#4c$o!#Jp+5O2S:pf<O2S:q!$86-5!$86%!sM%4O2S:r!s],!sV$sf@O2S:t!#KB+!s=$ufB!$Js$:ufD!$J}':N!sD%vfF!#mu&f;O2S:w!s|+Q2dQ1If9!ts%x!#6t$!$G$%:yf;!#K?Y!#KEZe!s+$f!s+$!#KQA!#KK/uQ!#K6_!#jw'!$:+2!#KI92!#KN0!#KI,p+04dO!#D+$!#DJ~!#DJKS:zf4Q:_Q:zO2!#Jt~!#JtN!#Jw5!#=|%:f1!#=r-{!%8:H:DQ7:!#J{+:nO3!#47'!#3ND!}o'!$Uy+1O2S:|!#J=$2dQ:|!$]B$O3!{;/f0!y;6!#J5~!#J5Rg03nXS:!%6G&!#Fe/O3Q7A!$;+,:_Q5m!sO%!}u%Q7A!yF~!yFe!y1K!#wE$!#:E$!#Af'6FO3Q6?!y<\!y,%1If1f0O2f1!y16!#M\1j!y1~!y1VO8O=Q1IQ:YQ1GO2g03o5S:~Q:YO1O6Q2gQ!#OF-:[Q!#O9'R!'BW%9mQ!$Cw$SQ!$CrjTO!$Cr?!sE,!$Cr$!sU-P!s62J!sV2W!sF2!$Cr6!sE,!$CrlQ!$Cm-T!$Cm=!'+_%!$+q,!',#%O2!$/z-;0O3S;1O1S;2!uB'!$CgZ!sm%3!$CgZQ7wO3Q7yQ7zO4S;4Q8\O2!yc$O!#UE,Q!#U9+Q!#U4%9mQ;4Q8eO2O3O!$Rq$c!#WN5f!#WN0qQ9<Q!#WI$7q!wb$fQ2BQ1IQ24g03oVS;5Q2<Q1Ig0404S;6Q8j!#ZS'!v}%!wM+!$S4$!$l[$6O2S;7O2!$p3$;8!ta&d!t;'s!t;2f0Q;7O2S;9!sX&:!sX'g041:S;;Q!$Hc,!#V;~!#V;MQ!#`XW!#zR]!$0,';<!#L?:3O6S;=!#KK-G!#ImGBS;>!uI&!#H900O2S;?f1O2Q6L!#EZ3BS;@f0!#DR-fZO!$+,$!#78~!#78L3S;A!#He+7s!$T2%s!${s%S;B!ycH!$8o%!{=$CQ5wQ5x!$8g%;7!$6$1;D!$8g06!$8g3;E!$8g/!sh0!sF$F!z{H!$<T-!$:y$;G!$<T2c!$<T9d!sV%H!u23I!$<T5e!$<T5;J!$<T;!+2I$;K!uK3L!$/Z~!$/Z%g042YS;MQ65!#`5,5!#`8&VO2S;!$lH&S;O!#`:>:f!$/l<!#`K&5Q9uO4f8Q9t!$/s18!#_{0rf3!#HN,;P!$/i%S;Q!#_H]6HQ9z!#Z]y!$/J,!&`+%jO1S;!'Cz$;!$mO'9~!tN\9}Q:3!%Pi~!#~B%I!#\k'!#aPG!#`/:iQ:8!sd]jQ:;O7S;T!sg[l!#^u0!#qsE79Q2cg043ES;UQ!#Ho%!$oh-!,dA&O3S;VO3S;WQ6F!#I2'!#[~x!#9a$!s+$!#[a<B!$#fW6L!,o$%!#:[-8O2S;Xf:O2S;YQ1RQ:rf<O2S;Z!s3$Hf>O2S;[!#[=+9O2S;\f@O2S;]Q1RQ;\fBO2S;^!#[C+!sJ$_fDO2S;`Q2ff7!#@R%8Q;7O2f7!#Z|S!$#7~!$#7&!$#4,!&7w&S;aQ6yQ1F!#Gw/m!#Gw=m!#Gw3!+2_$;b!#Gz3cQ6{!s9-!#\%MmO1Q;cQ2BfIf]p+01Y!#[T'!$n`'31O!#?@$!#?L~!#?LKi2g!$E]%!$GF$gi2h!s7&!$GF$!%kA$=Q!#Gt&Q;6Q8jQ7q!ui&S!#Gp,!$hU%S;dg043hS;e!$iG,!sX/!%=-+!#Eaq6GQ;=O7S;f!#DtUg!#Dt+6[f!xy$h!#Dh9if0!zS,T!zS&!s5,p+01@!#D{&!uWY!$$~J:TQ5s!$%^+!ubCS;j!s\$WQ2fQ1If!$Sf%;k!u8$!ua/S;l!#ME-p+04M!#WX&f}f6!w~p;<!$'\L2:!#qK+;m!#nsD!$~?F!t&+!$G<+!vjGn!yE&;?Q2ff0!$ao$;o!#7s$6L!$+h$2!#6T0!s_$pf0!#K=+D!vu'O9S;qO6!%5?$!$&L/;rg0457S;s!s@0f6O3S;tO6!#QG-!}a3:`!}a=!#Qq%u!#Qq%vO2eQ!$+j+o!$+j+p!$+j7q!#TB0sQ9;!#TB/!$R1+46HS;w!%8q+n!s<&fS;xQ;8!$:5+!%JK+Gn010!s#$20000!#VK$3O!%%y$!#T=0!t6'Q!t13Q;xQ;:!t+V;AQ;Bg047C!vs'!#U=$!vG&y!sy,g047eS;zQ1FQ!s>/!#=c,Q;yO2!tY$!sF-O3Q;x!t'&!#:c-U!#:c=U!#:c3!'a5%!#:`1{!tz,!t_-5nQ!tu%!tC5V!tC>V!tC4V!tC8|!v?/}!v#:}O2!wt=f1!wfEf1!u89W!u8>W!u84W!u88~!u8-<0!xQ08IS<1!u08!yr-!to$!#TCG;CQ;DQ;EQ!#S7U!&_s$!#S41gO!#S48h!uP$<!#C]1!#S15i!#S14!#S-;!+Wi$<3!#S-0!#S'g!$[bD;M!#R{%;NQ7OO3Q!#Rk@!#RT/8!s6:!s<3!#Rz%!#RV'O4!#Rw3!s_74!#ST$1!#ST0:!sb-!tG37Qf3Q9s!$3wJ!$1sE!#MH%!#R^$!'3g$nO1!ww%4Q;VO3Q;SO3Q5iQ5hO!$2;I!#R$[<4!#Sv'z!$-%g!#To'S<5!#TmZyQ9~O7S<6!#Tp~!wF$WO2S<7!u$+8!$8f$<!$XcZ:2Q:5O7S<:!#T|]8O7S<;!uq{iQ!$4&+<<!#V:$<=!t<w!$5K/n!#DA+<>Q:BO7S<?!tD+:m!$2n|!#J[$!s+$!#UnAi2i4__p!sv%i!#5TS!#;<&f7!#TZ$6!#=r/!$23'8O2S<@f9!#8\&!s7%AQ1RQ;Xf<!sQ%:rf>!s0&Hf@O2Q!#U{$;\fDO2S<B!s3$_fFO2fH!#UeO!#Uq~!#Uq%!s+$if0Q9l!#Uz75!&^j&!#Uw4!sA$!#>c951!#>c2!s8$!#>c3<C!#Ut$<CQ2B!#UzU51O1fIfMfXfa!%Zg&!#Un$3p+034p+035!$2N~!$2NR!s+$g!s+$hO2i2j2H!#>^$jf0O1!#Cc-<0O!%JA'!#CM'O3g048h!s;1f0O4!sP'G!{++3g049DS<D!s>&!{^$p-0f0Q4~Q9lQ9ln0112d00030!#DM$!s'$i2k1e!tb$kQ1Y!sv'f0O6Q9lQ<1Q9lf0O2i2l2H!~K%li2m3He!~^%mi2n1x!sf$n!#Ci8G!#Cd'd!uq,i2o1bn200212o!#F%%11000!s'$i2p2b!t;%!&F-$o!s+$=Q;dQ;qO6Q;rQ;tO6!#L&Av!~B/!#GBBe!ss,!#Nu%rO2Q!$x}9s!#Nz0zQ9:!#|>0!$'y<S!$'y%!%lj'!#Q$0f1!#Kc,3!#LE+!#Q#'O2S<EQ26!#~Y$@!#~T7!$%w:;{O3S<FO1S<GO3S<H!#~q+!s-$!#}>1!u;Mf1!#Rk$<IO2S<J!tm5!t95g049`!vs+2B!%m7$Q7s!v;07s!uk+K!&K`$8!#Pm$!#~Jk!#J<-`!#J<6!'9s+GQ!%2c/!#J&8c!#J&Mc!#5l$L!#J&rQ!#;N:!s%%!$W678!tY$!#J>-7O3S<N!$WDN!#IN66Q:cO4f:Q9uO4S<O!$W'/!$~{09t!$W'-!$X2%S<P!$X'9!t61:Q:d!$X13!ss/!#w/+<Q!#v{\!%]gG!#H7'!#I,a;S!#C,,4O2S<R!#K<~!#xL-2Q!#xD%<!#xD'!#HN$T!#Io~Q2cQ2DO2S<U!#Ei'V!#I-%W!tG~!tG$;R!#G/,X!#Ic%Y!#JLZ7!#I6%Z!sg[:!#HY%[!sg[AQ:mO7S<\!zB`<RQ!&N/-!sr+!%xN&!#J6{!#?{$!$Um{!&-|%f9O!%f+$f:f3O!#y?2:O2S<]!#Ip&7\!#Ip&!#JM$;O2S<^f@!#J+%w!$UM'w!#J%$_Q!#y3'!sQ$`fF!t9'9!#J`&Q1F!$UF$O!$U0~!$U0l!#qo'k!#JH,6{!#x?Vk!&2y'7!$Bz0k!#bm=k!#bm3k!#K05fGfWf[p+01Wp+02j!$Ui/2op,4Hext!#JH~!#JHW=S<a!#d1~!#@^+S<b!#@v2!'O:+GQ!#?y/000S<c!#@y5d!$805<d!$:C0H!$7v1<e!$Q%~!$Q%5!%0?1;WO3S<fQ5j!%ue%!sE2U!t:$!$z`$JO2S<g!$QQ$3S<h!s[$!#5^&!$WqT!$Wh$!#GI$iQ26O2!s;+24Q4Jf!#~?$<j!#Ge$!$Qz2!|0/l!|0>l!|04l!|06!#ko%k!u+$!#S2~!#S2X:!#OQ3!$RdE!#Mi9!$yI7TO1O4!v>&!$KW6!#K<&l!#N%A;!$MO1!$T[H;4Q8tO2S<m!t,B!sR&y!$N^Az!#QF/92Q99Q!%#%'2BQ;uO2S<n!zO$!#O<@!$~_$!#Pe9iQ!#PK$oO3S<p!#PK:!#R`G<E!t60!st=!#QAG<J!stBg04:m!#P|7<Kf8Q!#6uy<bQ<cQ<dQ!#5L~!#5L7<fQ7:Q<h!#4\Z<iQ<j!#410Q!#33~!#33~!#335<l!~0>3!|y11IQ<n!#]]$:~Q<n!$_zJ<m!$Yw'!~:?91!~:A92!~:1!%lL'!|/%g04<AS<q!%xq$<rQ!#id'!#52'!$3l$<sQ4Rg04=KS<tf!&lr'!sA$!~|$vQ!s-%w!}821N!t&$!t#&<sf0!sG'p+04KQ4RQ<tQ<r!se$!s'$g04=hS<x!s^$O6g04?7S<yQ24Q7u!tG'^O2S<zO2Q7vO2S<{g04?TS<|!s[&!u;0S!u;&!t:'{!t:,!wh$F!#`A%94!$0C'97O!$0C598O4eg04@d!vm%O2O6!s$3g04AES<}!s^/!%rW%OQ9@O3O4S<~eQ<~g04BL!so$!t3'RQ;4O3!sU&98!s/'!%rN&!%sI+!%tG'!%u-&!%vc'!%wE&Q!%wx'8O!xa'!$a/4S=0f0O4Q!t}+RQ;4Q=0O4S=1eQ=1g04CZS=2Q!+SC,4TQ45O2S=3!+b&64TQ4;O2S=4Q4=O3S=5!sG6@O2S=6Q4BO3S=7!sG6CO2S=8Q4FO3S=9!sG51ZO2S=:!#=P&!-`:+p!#cv'1O3S=;!sa6_O2S=<Q1aO3S==!sG6dO2S=>Q1hO3S=?!sG6lO2S=@Q1mO3S=A!sG6pO2S=BQ1rO3S=C!sG6uO2S=D!-%w-S=E!sN6zO2S=F!,y&-S=G!sN6}O2S=HQ20O3S=I!sG523O2S=JQ29O3S=K!sG6!wz$LQ2!wz$M!sG6!wz$NQ2CO3S=O!sG6GO2S=PQ2HO3S=Q!sG6KO2S=!#56$!#hf'!uH$S!sS6NO2S=T!sS$H!sS+S=UO3S=V!sV6QO2S=WQ!sG%X!sG6TO2S=Y!yH'!$r00!-2T&=ZO3S=[!sd6YO2S=\Q!sG%]!sG6[O2S=^Q!,#:&!t~'_O3S=`!sV6^O2S=aQ!sG%b!sG6aO2S=c!+rD$!#M}+!{B-dQ4~O2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=!zo$mO2S=nO2S=oO2S=!zb$qO2S=rO2S=sO2S=tO2S=!zZ$vO2S=wO2S=xO2S=yO2S=zO2p+02lQ=2Q=5Q=zp+02h!s4$7Q=yp+02d!s4$9Q=xp+02`!s4$;Q=wp+04B!s4$=Q=vp+04>!s4$?Q=up+04:!s4$AQ=tp+046!s4$CQ=sp+042!s4$EQ=rp+03n!s4$GQ=qp+03j!s4$IQ=pp+03f!s4$KQ=op+03b!s4$MQ=np+03^!s4$OQ=mp+03Z!s4$QQ=lp+03Y!s4$SQ=kp+03U!s4$VQ=jp+03Q!s4$XQ=ip+03M!s4$[Q=hp+03I!s4$]Q=gp+03E!s4$`Q=fp+03A!s4$bQ=ep+03=!s4$dQ4~p+039Q1Y!$3>&!s$K!y8,=3Q1[!$wZ+T!$wZkUO!$wZ?!sE,!$wZ$!sU-P!s62J!sV2W!sF2!$wZ6!sE,!$wZU<G!t%'!$vAW<o!$v9h={Q80Q8HO1S=|!,?c2=4!w~&!sL&IO1S=}!sL46!sL1JO1S=~!sL48!sL-NQ4EO1S>0!sL4:!sL-Q!su$RO1!s-$!$Kb$>1!sY4<!tM1{O1S>2!sL4>!sL1|O1S>3!sL4@!sL1}O1S>4!sL4B!sL1~O1S>5!sL4D!sL1uO1S>6!sL4F!sL1vO1S>7!sL4H!v51Y!sR$w!v0%8!sT4J!sT-gQ>7!&06$>9!sO4L!sO-i!sD4N!sD-o!sD4P!sD-]!sD4R!sD-k!sD4T!sD-MO2O1S>!#Bv/=WQ!s72Y!sX-\!sX%;!sG0\Q!s72^!sX-b!sX%!-PO/=aQ!s72c!sX+g04D5!%{K&!se$S>=!u<&4!,:?'!s$KS>>eQ>>eg04E=Q={!#5Z$5~g04FES>?!#LD$FeS>@O2S>Ag04GmS>BQ2cQ>@Q26Q=|O4Q5~Q>AQ!s=+1LQ=}!s=54?Q=~!sT6!$+=%>0!sB6XQ>1!s=6^Q>2!s=6cQ>3!s=6kQ>4!s=6oQ>5!s=6tQ>6!s=6yQ>7!s=6|Q>8!s=522Q>9!s=6:Q8i!s=6?Q8o!s=6FQ8]!s=6JQ8k!s=6MQ8M!s=6P!s=9SQ8\!s=6X!s=9ZQ8b!s=6]!s=9`Q>=O4Q5\Q>AO!#8TSS>CO3S>DeQ>DQ=!&l@,49O2S>EQ1FQ49!yM$2!s%~!s%S7fO1!s$?S>FO1S>G!sLA!s$CS>HO1S>IO2S>J!#tg$1RQ9c!v3$!#@4&!sE%KO2S>L!sH'f!sH$A!sH0MO2S>N!sH&4w!sH$!#@Z&2]O2S>OO2S>P!sH&!#n`%Hp!$XI&S>QQ1F!s8,Q1KQ!u\%RO2S>SO2S>T!sc1!+w$+>U!sb$\!t`0VO2S>W!sY1]!t>-X!sZ$!s8'Q!t6%YO2S>Z!s[0!#B3$!s[&[Q1F!s8,!s[&\O2S>]!t81P!s[-^!t8$P!uP-12Q>H!wJ%_O2S>`O2S>a!sh1J!sh-b!#wG+V!#wG%S>cO2S>!'@,/!#CW%!s[&e!tz$W!tz1fO2S>g!t81!%eB+>h!t7$~!vg0iO2S>j!sY0!$]\+2S>kQ1F!s8,!t6&lO2S>m!s[&!&}S'1KQ7eO1S>nO2S>oO2S>p!t#1BO2S>q!sU$B!tN&rO2S>s!sM/!#TK$2S>t!&aM$b0!sQ&uO2S>v!tD'!&ak+!tb%wO2S>x!so2n!so$y!sQ%n!sQ'zO2S>{!ti0!$<+;|O3S>|O1S>}O2S>~Q1FQ>}Q7gO2S?0O2S?1!w61!/hD&2S?!#w@$!#GB&1KQ>GO1S?3O2S?4O2S?5!sa1!sz$!#_+$gQ!sM%7O2S?8!sM1e!t0,9!sS$!#H4&!uT$?:O2S?!#Yy$RQ!&I:%!#HG&1^O2S?<O2S?=!uv1iQ!u\$?>O2S??Q1FQ?>!u\&@O2S?A!#RV$?BO2S?CO2S?DO2S?EO2S?FO2S?GO2S?HO2S?IO2S?JO2S?KO2S?LO2S?MO2S?NO2S?OO2S?PO2S?QO2S?!u%$SO2S?TO2S?UO2S?VO2S?WO2Q=2Q>EQ>J!$>7k;GQ;IQ;JQ!%3iWQ2!%=[~!%=[-!$TZ%!%=[&Q!%==/!$53E!&s\':>O3S?!&ti'!$x#G!%=r/:N!%Mw&!}{'df1!&07$?!&Io-!$x:'!$,R%!$+e%p+031!%=|~!%=|R!ya~!yaO!yds;=!y~X!'1Y%!%2J,4DO1O3S?!&z#'!%Dk94O6S?[!$@|/!t8@?XQ!'p0'>IO2S?\!zSQB012C!vX,1Rf!#6w$Ff0Q4QO2f2O2!$/2$?Y!t0$!zY5!$5K$f0Q4T!{A%!&]=-!zp1!zj%!%En~!%EnL4Q=2Q>LQ?WQ=2Q9cQ>K!#5g~!#5g~!#5g>9jQ!%KTX?]!#4`+9k!%KE<?^f0Q4b!#F}'p+02o!#4J~!#4J~!#4J~!#4J~!#4JL!&3p14^O2!$q=$!#4J+!#4/N!#5A$!#3|'S?_!#4#b!$7m$4^!'H@%!#4/'f!#H&%?`!#41>aQ4\!zI2!#3{~!#3{XNQ?VQ=2Q9fQ>M!z]~!z]LQ?]Q!}~%[!#Q['p+030!}~~!}~~!}~~!}~~!}~aX!}~D!}QlX!}Q1!}GAZQ4V!yj2!}G~!}GZPQ?UQ=2Q4wQ>O!}G~!}GM;gQ;if0Q4x!#[Z'p+02k!}G~!}G~!}G~!}Du!#;6C!%BD'!&G~,!#;uO!se&]!&HeK!#PP1f1!%C-%P!#;b+2]!#PE:w!yX~!yXb!}5&TQ?T!s/$QQ>Sp+01b!#8:~!#8:P!$^LJ!$lx'<N!$lT@!$k+&!&DS7r!&Dv-S?a!%c,%!&k^69tf5Q9vO4S?b!$&5%!#J@Yz!zrA9|Q!'J8-!$jPD!%4@D!%3AD!%2zD!%2[D!%1gD!%0k,!$fOV!#[\-9|!%`K-!~lU!#bD$c!#Gn'd!%2H~!%2HH!{gQ!'N9&2!'N9%Q!%`~$6Mf<O2Q;[Q;]Q;^Q;`!#^0+9!%`8$S?eQ1Ff8!uz&f!$f0O!#5G0!%`N~uQ!%`<$7^!$eyO!--d%Jp!%a-&H!s0&fM!%_C=p+03H!&`F~!&`FR!#7Q%WQ?S!s/$UQ>V!#L%~!#L%Tn!#t|'p+02m!#L%~!#L%~!#L%~!#:pX!'dR'9o!%$Q3S?g!%$TC7P!&~a/?h!%wO=7Q!#;H0if8Q;!'$:@!s6,!'#^$S?j!#;RD!&~G[<V!%HE$?k!sgC!&{h[:5!#Ox`!$~;%1O2S?l!#O{2!t$W!#;-$?l!sj':8!'eDH!$}HD!$}%D!$|b,?_!#;P$S?m!#;[~!#;[AB!%FuW!&vH$2fQ1Gf2O2S?nf:O2S?oQ1RQ<@f<O2S?pQ1Rf>!#Sr+3f8!+#^&?q!sO&!/aV%!s4$AfA!s0+CO!&R<,8O2S?rfE!#J;$7!#l#0!s++S?s!#<A~!#<A8!s+$i!#<G/mQ4j!#<M+!#<J4!+F9&!%tgH!#8S&!#<K2m!#<P1!#<K~!#<KYZQ?R!s/$XQ>Yp+01Z!#9/~!#9/b!{U?!#954:aQ9p!#955t!#95C:bf9!%]$$9!#9,,9!sD&?if9Q6;!#8p79!s6:9r!s1+:c!s|/S?u!$Pr&S?v!#9:B!%Yp[<V!%7h$?w!#KE_!#8?11:O2S?x!$|{$!'72'!#LOe?x!srJ!ue;X!%9-$?y!#;WZ8!s@<;!s@<B!$+:A1!#R41O!+^e\:7!%8-$?z!sg[!'7X;BO6S?{O7S?|!t&[!'5N;CO6S?}O7S?~!#<R+!#Q-,S@0O8S@1O!%9Hz!#<_Mi2q4__p!&h~$q!#4AY!%\'$9O2S@2Q1RQ?nf;O2S@!$sT&1If2f9O2f7!&h;':O2S@4Q1RQ@4f?O2Q1RfAQ1RfBQ1RfCQ1Ff:!'uv$@5!#=0+:K!#<j$!s0$G!s0&OfI!#<~$9!#RG$@6!#R;FS@7!#=5i!%9`$!#=;M!s+$q!#=A/lQ4k!#=D8!$C#$m!#=N]]!#Rv&!#=O'1ip+01m!#=Y<!#=/$!#=Y~!#=YR]Q?Q!s/$[Q>\p+01V!#=Y~!#=Y~2cQ!#=3,!#;Tf!#;5g?x!&c+$!#;&7!#4Z~!#4ZL!s+$!#4RZ@2Q!#4>-9f2!#4>%!~f~!~fo!}}+!~f[!#3O'!~f221!~f~!~ftaQ?P!s/$^Q>`!#yH~!#yHS!$Rv'mO1Q;bO2!s5,p+01X!#yX~!#yX~!#yX~!#yXq6I!#m8W_!#x~]!$Bo$z!$5b,_!#x~9!$R,%!y&'!y63W!#y6~!#y6YdQ?O!s/$bQ>c!|{~!|{U;a!#50+p+01Y!|l~!|l~!|l}!|iY!'L4N!'Ll-@!#>ZCQ!&J4$6J!|&/f0!x40!+Q3$!{j~!{jWgQ?N!s/$eQ>f!$%u~!$%u~!'oW463Q65O3!%oaT7Pf8Q9r!&fT9?if8Q6;O4S@9!%o:?9t!'p=;!s~7!#nZ=v!%-<'!#nYc!#n:D!#lTV!&gS+!1>1$@:!$^+0!&fkF!#\<E@:!#\<I!#[uD!'juD!'i^D!'fr,6GO!$&R~!$&Ru:FQ!#mX$2ff8f2O2f<O2Q:HQ!&5%$!#WV$Q;\fAO2S@;!s3&!#mA%;_fEO2Q<@!#W,F!#K<c!$&NV!,Yv&4!,ut0!#VyE!#K0HW!#K04a!#Vp0!#mF~!#mF]!#VR~!#VRe!zq?!+$1FP!&w78!#7Q/!#6h<!#7_%r!#6s~!#6sN:3!$DAF!#Ws'!#Wu-0O!#{+~!#{+DB012qi2r5__p!'OC%r!xfZ!#4Y&f<Q2ff!&pr%Q;[Q1Rf@!#e+-Ff9!+_c-!&Bd%\!'N%$RQ;_fHO2Q!$84~!$84R!s+$!#Xt%!s+$r!#Xz:!,h8&!#4,0!#5$4!#Y1Z!#5#9!#Y+9!#4[$!#FC~!#FCRjQ?M!s/$hQ>i!$8l~!$8lTi!%'%'p+02n!$8l~!$8l~!$8l~!$8lO!$8F??hf8Q9s!#8D-!$7;h!$6t~!$6th_O2S@<!$6t1S@!$`sX<gQ5sQ@<!$6w;!$5`~!$5`|?oQ!$5B,!$51$2fQ4Jf8O2!$58'!$4L~!$4LMgQ4c!$4L?D!#81N!'^s'!$4L1n!$4L~!$4LhmQ?L!s/$kQ>lp+01f!$4L~!$4L~!$4L7!,+8+7!#WV5S@>!#5F=!$3g3t!$3\/@?!$4_,6;!sB/!#Wc3?af9!$[:$!$4l;uf5Q!$4W+!#w~~!#w~M6FQ<7!#w~$!#4^+!s}B!&g#\!$2ou@<!$2o/S@@!$2r`jQ!'tEF!sd:<<Q?{!sd]>Q?}!#[3eiQ!&ld'!#9h+!$]/3!#}E~!#}E~!#}E&!$];$;O2S@A!$2g-3O2f8!%Ze$@4f>O2S@B!#L\2!$2S1D!s0+F!$2S'HO2Q;\Q!$2LH!#;2i!#~af!,,^&!#;Al!$^7&!'?q+!#;L,5!#;Q;p+04g!#~a~!#~aYpQ?KQ=2Q73Q>o!#td~!#tdS75Q2<fQ!$xz~!$xz~!$xz~!$xz~!$xz6!,?[1wO1!'N_+!$#&Vn!$#&b74!$#&,n!$#&973!yW~!yWY!}'&sQ?J!s/$qQ>r!#{G~!#{G~eQ!+p++!%B/EQ2cQ9k!%At1f0Q2BfT!#zh~!#zhR!#J,~!#J,\Q!#><=!#J#3g04HMS@C!s1%I6S@DQ!&Q6&@E!&kf&2O2O!-5c&!&kn'!s[$Q@EQ!'b~$!s:176O!#{O$S@F!%jE$!#{VL<O!+DK/:Q!&kM%!&jZG!#D$[5j!#G/'!,]XdsQ<!,Py3<5O8!-5TC!#K@I!&V&$<gQ<R!vz$!$ih0!t0^!&le$!,N#K!&kYD!&jZD!&i^D!$juq!w@XR!xC$!v64!$ki&!#J>~!s+$!&h[x5wQ:HQ:w!#HO-!$kR%1!&[`%!-7j$4Q!&ge$;!&hx5;O2!20g&!$VB$7O2S@!#}d':s!$k|&:u!#}a&:u!$V-'vfG!&hh&;!#=>$:!$l,9!#Jb~!#Jb'!&hgV!#JM$!&hXXmO1Q7!&h[&2Bf<fSfY!%%^>!&gf%!#or~!#orXvQ?I!s/$tQ>up,3Hb0!#;g~!#;gx!#^e1!#:n%!'4H$LO2Q64!#;2'7M!'$6$@I!$7SO:!$lD1!s2,!%;#7t!'w-/@Jf9!+Y5$!#^[&7P!#^f-6Q?uO4S@K!#^ij!%9o~!%9o~!%9oA!$8H$8O2S@LO3S@M!#>:'N!#=7n:SQ@MO3!#a\$!#\I4!t0]<7Q:!'O4&t!#:2F!#]H~!#]H9!}-P@2Q@AQ!+un$;\f?O2S@OQ!$7h%_fCO2S@PQ?e!#]F+7Q!0DI&f:f8!#]+$f9O!,bq$If:!&\N$@Q!-YN&f9!#9M`!#]'y!#9A7!%;ugp,2b0!%;xBp+03Mp+04fO!#90$!#9H~!#9HRxQ?HQ=2Q7^Q>w!#\_~!#\_T_!w=$fM!#\a~!#\a~!#\a~!#\aq7[O7S@R!#55+d!$[TZ!-L6$@S!#[S%RO2S@T!~?4Bf0Q7^!xN~!xN[!{|&{Q?G!s/$yQ>z!,nt$!#z6~!#z6~!s%+!#BU1!#Vb'!#zE+4Q@I!#VGR6:f;!s1&:cf5!#y{/;!#BWBu!'Bb/;!$Sa$;!#BT+!t$+df7!s`'9Q2!2d`$!t+-!#zUJ!{g:9y!+7k^<8!+7kG!#?XE:gQ@L!#{5Q!#xx:2!+q;^:B!s@<m!s@;?{Q!#z|d!#yXF!#z|<!%,i9DO6!#{<^!s|:E!s|G!#Fij@M!$z<%g!#F^f!#_s$@L!#|uF!#FWyfi2s5__x1!'~S$!,+R$!#}6~!#}6-!s%%1RQ<]!-DP&6M!#YU$!#Fx&6f3O2f:O3Q:t!%0h-RfDQ1Ff<!$Jl-!#Yb$!#}3&ufH!#Yl'J!&;Q-;!'Dz%!$|u+Q2df<!'Cc$f=O3Q:wQ1Ff;Q>R!#Z9c!#Gv`!#Z?$s!#=A$!s+$!#~/~!#~/E!#}s'!#HX>n0!#~9J!#Hb$I!#~C$!#>z$!#?d~!#?dQ?1Q?FQ=2Q>~Q?0!#Hb~!#HbS1F!&Lm<cO3S@UO1S@VQ7gO2Q@VfK!#~m~!#~m~!#~m~!#~m~!#~m8!#}~$7g!'Wg+@W!#8F,@W!#IdHS@X!#~94g!#~9+7g!#~96S@Y!$~@'@V!y-~!y-[!}+&5Q?E!s/$2Q?4!}+~!}+X!&Uq'28O2!s4+p,3Hhv!$0a~!$0a~!$0a~!$0a~!$0aE:!$0aa?3O2S@!#yd&!#T:Y28!}Q,?3!$0d9?!yd~!ydd!}P&8Q?D!s/$6Q?7!$]/~!$]/{!#T&'@I!$O&3[!#Sd2!+gJ+;Q!$nI5!&&8&S@\!$]Rd!#R2<9~O7S@]!sgC!$]q\j!%Yw$@^!#OW\:8O7S@_!#OB\:;O7S@`!sgZ!s=;G!+e,%!sE:HQ:m!~uM!#pe$:!/91'@a!#N[}!$_J~:FQ:G!$_J$Q<A!$L&$b!s3&@O2S@cQ1RQ?rfBO2S@!&o6&7\!$L/&@HfEO2!#Mh'1If7f8O2S@e!#MDQ!#M+T!$`5P1FQ!3Te&!%Y|%f!&kB/!s:%g!#nRa!#Ls-!t<'!t1'!$$j?3Hnd!%#^~!%#^~!%#^~!%#^6!{3<!#7\,!#7,f!#6ff!#6GD!#6$D!#5ar:BQ7[!#5a<:m!#AIA?!%j-3!#63H:DQ5iQ!#Aw,!#60~!#60~!#60$@bQ@cQ!#5j&fDQ7]O2Q1RfEQ1Ff7!#\{'Q1FQ@e!#Cs0!#5h~!#5hJ!#7X%!3cR+@hQ?9!#5W~!#5W~!#5Wr!#Fd%;Q?C!s/$9Q?:!#5k~!#5kPQ!#MaofQ?[!#i4-!&l#I!|s&!t_+1RQ;hf2!&l,9!zZ%f0Q1RQ@hQ@fO2S@iQ@g!y6+!xs&!xm%!#;L~!#;L~!#;Ly!x_p@R!x_1!$#?K!x_5@S!x_$!$#46!x_+@iQ?9!xT~!xTc!~I&=Q?BQ=2Q9TQ?<!#\Y~!#\YL>Q!,Ai3]!#\G~!#\G~!#\G~!#\Gq!+{k/!#[eK1^!$eH]!+{J$Ff!'7I$!|[5f0Q6x!xt~!xt_!|N&AQ4~!s/$?Q?@!#p/~!#p/WiQ!#om$!-vP$Q@jfJ!%e8~!%e8~!%e8{@XQ!#m,-j!vF~!vF[O4!'fDZ!$YZ%g04I_S@k!'fF%U!'fFkVO!'fF?!sE,!'K#+!sF&P!s62J!sV2W!sF2!'fF6!sE,!'fFU>}!t%'!'fFW?>Q!'fFg@lQ8HO2S@m!#MK%mQ>I!$'S&!'F$'@kQ@lQ8IO2S@n!sO&n!sO>JO2S@!#6\$Q@o!sO>KO2S@p!sO&p!&pC$!sO8LO2S@q!sO&qQ>R!sO;RO2S@r!sO&r!tI>SO2S@!,Vn%@s!sx>TO2S@t!sO&t!sO>UO2S@u!sO&u!%x`$!sO8VO2S@v!sO&v!/sd,!sO3WO2S@w!sO&w!tI>XO2S@x!sO&x!ul>ZO2S@!,{0%@y!sx>hO2S@z!sO&z!$zy$!sO8nO2S@{!sO&{!tI>uO2S@|!sO&|!sO>vO2S@}!sO&}!tr>wO2S@~!sO&~!sO>xO2SA0!sO%A!#}A+!sO5{O2SA!+Hm%A!#s3$!sO9|O2SA2!sO&2!sO>}O2SA3!sO&3!tr>~O2SA4!sO&4!#@h$!sO790O2SA5!sO&5!uC'!'h,UA6eQA6eg04JcQ@lQ5~Q>?g04KlSA7Q2cO2SA8Q>BQ!s4$Q8HQ>IO4SA9Q5~Q!s@0I!s@&:!s@4J!s@&;!s@4KQ2]O4SA<!s@4LQ>RO4SA=!s@4R!st&>!s@4S!sZ&?!s@4T!s@&@!s@4UQ>_O4SAA!s@4VQ1MO4SAB!s@4W!st&C!s@4X!tj&D!s@4Z!sZ&E!s@4hQ>nO4SAF!s@4n!st&G!s@4u!s@&H!s@4v!t6&I!s@4w!s@&J!s@4xQ7gO4SAK!s@4{Q?3O4SAL!s@4|!s@&M!s@4}!t6&N!s@4~Q1^O4SAO!s@390!tP&PQ5\QA8O1SAQ!#:dD!s$1SARO2SASeQASQ=2Q!#S-$!|D%!+K[/f0O4SAT!|K&T!/?Z%SAUpB112n!s\$!sb:!,r;$!sg%V!sg&!$7F$O2SAW!sg%SAX!sj?@!se%Y!se&Y!#3>%SAZ!se'[!'[9$A\O!u<$!/V6$0O2QAU!$Cv$nQ=2QAXQA\!%%<$LK!+QT&B!#b3&!sV%W!sV/[Q4~!sV%M^!sV'G!sV1Z!sV'!#Cr&!u?2g04O1SA]!#CK%W!#CKkX!#CK@X!#CK1X!#CK1X!#CK1X!#CK1X!#CK@X!#CK^!,{GFX!+VA=XO1O3SA^!+VD/XO!+VD%SA_!#C}'O2SA`O3SAa!uE,!,{JZ!sj%!#DlfAb!|b%3SAc!{:&c!/]C+!|_6A]QAb!|Z-3SA!/I,%Ad!|Z&!s_@@!sZ%e!sZ&!#lP$!sZ+!#;J&SAfeQAfeg04P6!zn&V!znlWO!zn@!sE,!zn%!sU-P!s62J!sV2W!sF2!zn7!sE,!znn;~O3SAgO!yqe!sj$!yqfQ!#8u15?Q48!s=6!/e\%7g!sB6@Q?3O4Q!#9E'2SAheQAhQ=2g04Q?SAi!+IC%VQAbQ>Bg04RGSAjQ5ng04SMSAk!/BS%!,1t'SAlQ93O4SAmO4SA!zf$!sm3Q!sh$QAk!/?e%4JO3SAo!s^&pO4SAq!zj$Q!-\+:!~a$SA!+Ps$RQ6[!{l$I!sP6YO!,0C,!0MT%O!+Pf&=!$+Q&Ar!$+\%IQAr!sT2!#XTk!+ir-!,z^$As!+ir2!14L+!,'#0f!sV%!/@=2Au!+j+5g!+j+5Av!,+&;g!#6M$!#`m,5SAw!$%NgQ!#zN:!&%},!/$sD!$%KD!-~Bf!$%mD!-|FD!&78q!$7#2!$#w~!$#w;!$#nU6MQ:IQ:JQ:LQ:MQ!-t3$1GQ:Q!$\\W!$#Zyf!-su<oO!+%$%Ax!$#RYo!#4/'o!%o]-_p+01[p+02?!$[w&!$[r,2p+033!$60~!$60~!$60?AsQAuQAvQ!#3`1!#3T-!#3l-!$60^!s%%!%np?!$rt%r!-g{1!$s3'!,6c-Ay!,8-,@J!,7t%!&725:!$sU+!s1':cf:Q!-gqL!-gR[9}!$Fa$A!&w%C!$ltF?Q<U!$r{Q!-f7[!%np<@=Q:B!$rCF!&ynD!&y4D!&xR,!vWW!%mE%U!vL3!$91@EQ5s!0ZI+!#8:2!%JW~!%JWAB!$9A]!s%%:oQ;Z!$n?+3f4!%76&RQ<^!&yA-Q!%7H$4f;!'dF&BO2O2Q!,3{$:w!$oU&<`fHO2Q:K!#C-%:x!#C-1!#9PU!#9VZ!%J;M!s+$!&&76h!$nk%!#9Y:!%mtLo!$n\'!#9lC7!#9l;p+04i!%m}~!%m}U!#H\%!+uG%Ar!+qE$!#RP&!,$O$AbQ8\O2SA{!+u;$!#I='{!#Ik3eg04TSSA|QAbQAlO2eQ5np-0g04UXSA}!#K]&mO3g04V5SA~!#K~,g04W9SB0!sL-SB1O4Q!sv%B1O2!,T?,101eQAneQ=2QAqQ4~!,%</!,+HHXO!,+H+XO1O3!#Y#+!u_$!,+H%B!#`]&!#Lt-!t3LY!t3-Y!t3-Y!t30Q4J!#MR2!uF%A^Q!#W+-!,Ub:0!t0DSB3!x&+B3!t>=`!t>6;9O2SB4!sf,4!sf6!#Xx+`!#Xk%`!0Ig&!#@[-!,&8/!#@O,!-S0-!#@C-!#5N1!%P@8EQ63!%P8+L!%dM3MO3Q!%dH1!sn:7OO3Q66O!06%I7P!'Ov/B5!#@C'7Q!%5$-O4SB6!$3bY6H!$MqF!%^k'!%,$a!%c{47!%c{T!%n>-!tRV!,Jh%!/%LJ!v<AB!%e99E!#?lXsQ<f!sr'!vgF<fQ<gO3!#?o07!#?ibQ!{|2!-4v$1Ff1!02a&!%b3/!s:%!2MI$F!'OI%Q2ff7f5!s/%6f7!#>C$!~T'f5Q24f6!#3B'7!~Z,7!~Z1!#>:\f0Q6{!%_t+!#i%-d!#i%=dO1O3Q;H!u^%!#hl'Q2Bf;fJfKfP!%`C&!02o$!#<[$<!s+$Ei2t!02u$!/`n$ti2u!s6%!/`m$ui2v!s6%!-BF$vi2w!s6%!-BE$wi2x!s6%!/bd$xi2y!-Bf$1!/bd$yi2z!s7&!x=%zi2{!s7&!xH%{!x0$=Q;;Q!#j|,!#On~!$Dh__!$7n~!$7nS3O1!#<b2A^!#=X>e!#oj,!sP/!w?,!$}0-!#<1&!-DV-Y!&|H$E!u~'Q;jQ!-BR,!sE%4RO!%{o&+01Cf;Q;nQ!->}0I!sH'O9!->z1!t{$Q!->r-XO1f;O3!#Bk-B!#BX+B!#>l/e!s9&!#CL&B2!#CL:tO2SB8!#CL0B8!sr1!#CB%o!#CB'Q!#C=+pO3Q!#C8/Q!#C3+pO3SB9!#C3+9!#C35qe!#x$%g04WV!sn/5~Q>?!sq%O2SB:QAmQ5~QB:QApQ5\QB!$|s$3SB;O4SB<eQB<g04X_p,2fxQ2ig04YkSB=Q8JQ5~Q5nQ5o!s/N93Q5\Q5n!#mI0SB>Q5~Q1?Q>@O1g04[JSB?Q8yO1!s>-QB?Q91O1Q5\!s9'!t{'@Q>CQARQB;!xC$!#nc%!#rX^Y!s6,!#rX6!sE,!#rX$!sU-P!s62J!sV2W!sF2!#rX6!sE,!#zHyY!#8E=!41W%!#jv,!#F^%!#8T/O3SBA!u<,!#sLZ!sj%!#sLXSBBQ7w!#sM$Q!1m2&4WQ2mg04\OQ8NQ2kO1SBCQ5~Q>!028$?!tL%>@Q>0!s/&=|!sF-E!sF+80Q5F!s4+94!s='QQ8MQ8Ng04]XSBD!#NX$1O2SBE!sR3=}!t:'!s{-82!tQ,3!s/'!sX'>5!sO'o!s/'i!sA'2!s/'8!t,'~!s8'6!tk,>=Q8NQBD!5H=$B!11@$!sD&]!sV'!|$$>@g04^6Q27QBE!sK+9!tP+l!s/'^!s/'0Q8C!v>,!s='9!tL'97!t-'7Q5\!}X%3!s$aSBGQ5\g04_>SBHO1Q5>Q90!tR%A8Q!$9W'!$9F'!$95'!$8|'!$8k'!$8Z'!$8I'!$88'!$8#'!$7n'!$7]'!$7L'!$7;'!$7&'!$6q'!$6`'!$6O'!$6>'!$6,'!$5t'!$5c'!$5R'!$5A'AP!s/&!#{S->_!#{S<!sB8@!s=9E!s=9F!s=9S!s=9T!s=9U!s=9V!s=88!u-982!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9!y+98!xh98A!s=9B!s=9C!s=9D!s=9!yl98!yl98G!s=%!$=MT!s$c!tX$jQAl!s/'oQ5\QAj!#Vp&\!#AN%AjO2!#:0$Aj!#5@%?!s%'@Q2cO2SBIQA7O2SBJQ>@O2SBKQ>BQ!s4$!s/$IQA7Q>B!sV%!$+F$O4!,Vo$9!,/&%!sYD26!sY'8y!sYH\!t4&!/2v'8eO4Q5\QBK!#7''9SBLQ=0Q5m!$I3$`DSBMQ5^!,Q~$2SBN!t$$!s9+Q!sU$O4SBOO2Q1TQBNg04aMQ2iQ!#D0%oQB>QB@g04bNQ2k!#Be$g04cZQ2cQBBO2QB;O5Q!,S3&8QBOO3dQ5pQ5mQ1=Q1[!#=:%PO2f4f3f2f1f0OL!0{X-g04d:SBQ!$7E%Y!$7EkZ!s6,!#Ck6!sE,!#Ck$!sU-P!s62J!sV2W!sF2!#Ck6!sE,!#CkyZ!#Ck=Z!#Ck3Z!#Ck9R!u<,!#Ck[!sj$!$?+fBSg04e?QBLO1SBTf!4FB&6Q15O1SBUQ!1-q%4fCSBVf0g04gJg04hRQ>Cg04iZO2QBT!u^$93O3SBW!,<J%1Uf2f!{m$X!,P>%[!/EN'000i2|1rpB112|!zQ%j]SBY!#Mr%XQBSQBLO4!1'C4!1>+%4!1>+3!,=_$!uG$ka!uG&ZO2O1g04lcSB[QBS!s_$g04mj!sG&\O3!1't%!wr%i2}1RpB01!4}0$!1+t,!|=+Z!|=l[O!|=@!sE,!|=%!sU-P!s62J!sV2W!sF2!|=7!sE,!|=z[!|=>[!|=4[!|=:]O!|=e!sj$!|=h^Q!|3,BUQ!{S+!{J+\!{J/!{E+Q!{@+YQB^!{@:Z!{@&Y!{@:^Q!{6%QB[QB^!ss&!{#3!zz%!14n@[!t7&Z!14n8Z!14n7\!14n5!|$2\!|$l!xc-!|$7!sE,!|$%!sU-P!s62J!sV2W!sF2!|$7!sE,!|$z]!|$>]!|$4]!|$:_O!|$e!sj$!|$h`!|$C^!|$B[QB`!|$:!3K\%4[!|$:`!|$/`!ss&!|$3!zi0]!zil^O!zi@!sE,!zi%!sU-P!s62J!sV2W!sF2!zi7!sE,!ziz^!zi>^!zi4^!zi:!$Y0eB!$Y0kBbQBTf1!zi51Uf3f1O2!zo&_!zoB\QBb!zo:!1Ut%4!1Ut11!zo'b!zo/b!ss&!zo1!#7i@!2ke%4!2ke84!2ke74!2ke6!{x+_!{xl`O!{x@!sE,!{x%!sU-P!s62J!sV2W!sF2!{x7!sE,!{xz`!{x>`!{x4`!{x:cO!{xe!sj$!$[7fBTf3!{u86!{u-b!{uB_!y_&`!y_l!#3<,!y_7!sE,!y_%!sU-P!s62J!sV2W!sF2!y_7!sE,!y_za!y_>!4gP$9Y!yP6dO!yPe!sj$!#6Jge!#5X9!3^,%4!3^,1!,mt&Be!#5X-e!sP%!#5X2!zN57!zN-c!zNB`!zN&a!zNlbO!zN@!sE,!zN%!sU-P!s62J!sV2W!sF2!zN7!sE,!zNzb!zN>b!zN%\!zN6fO!zNe!sj$!zNhg!zN:!1jY%4!1jY15!zN'g!zN/g!sP%!zN0!#<~@!2w=%4!2w=84!2w=74!2w=6!{W29!{W-e!{WBc!{W&d!{WleO!{W@!sE,!{W%!sU-P!s62J!sV2W!sF2!{W7!sE,!{Wze!{W>!4p5$;K!{W6hO!{We!sj$!{Whi!{W:!3jn%4!3jn1!,}%&Bi!{W/!yV&!{W1!yr/d!yr&e!yrl!#3=,!yr7!sE,!yr%!sU-P!s62J!sV2W!sF2!yr7!sE,!yrzf!yr>f!yr$At!yr6jO!yre!sj$!yrhk!yr:!1xa%4!1xa19!yr'k!yr/k!sP%!yr-!#6I@!2|f%4!2|f84!2|f74!2|f6!z{+f!z{&g!z{l!~a-!z{7!sE,!z{%!sU-P!s62J!sV2W!sF2!z{7!sE,!z{zh!z{>h!z{$<!#LB6lO!z{e!sj$!#LBg!zx8!3v~%4!3v~1!-2n&!y>%h!y>liO!y>@!sE,!y>%!sU-P!s62J!sV2W!sF2!y>7!sE,!y>zi!y>>!4~V$<3!y>6mO!y>e!sj$!#5;gn!#4[-!#3-%!#4[/!yZ3!2,r%4!2,[$SBo!y]+=QBP!s@,O3SBpf!%%]$n!sm&!sS0!z2/i!z2l!#99,!z27!sE,!z2%!sU-P!s62J!sV2W!sF2!z27!sE,!z2zj!z2>j!#Yu3j!#Yu9qO!zAe!sj$!zAhrQBC!zA+r!yX%5\QBH!uF%!zF:j!zF&!5/d1>!zC&!5/g&!#JN$ef0O1QBpg04nmSBsQ16!s8$16f1O!,U\$TQ16f2O1f1!#l6$T!%EL$oKSBt!1ej$Q!s/$!va&u!t#%!$q@%Bt!#~+$!s/%0O2!sh%16f3O1!sA$!tW&SBvQBu!sB&4O1!t$$!sB&g0505!$-0%3f0n2!/Av%0012!s-%0i2~2b!#=|$~!s+$pi301npB0130Q!uN4BvpB1!sQ$112ppB1130f0Q1<Q1VQ1<Q2!6g;%BwQBP!0J/&kO!&c#&BtQ1<QBw!uN$!s1$PO2O3!%w5&=SBx!#Nj&!su,Q4M!s2%O2dO3QBPO3SByQ:XQ1=QBPQ1=!x:5l!x:&k!#3Z%z!x=+@f0!s?,O!$^\$of1QBwf0O6!sp5!$HE&!36Q1?QBw!s=,O3g050Y!#Bd=!2:j%4!2:j84!2:j74!2:j1SB{f@Q=2!#5R&!uK-!ue0!sm3mO2f@O2QBxQByQ<D!vV$w!vV8n!v<%!5-91B!s</!vR'!su&!wM@o!s_%!31g1C!vZ&n!wJ12!wJ<n!sW&!te3!s=0O3f0i313HmspB213!$^t$=QBPf0!2%n%=g0513SB|!#Ud%@!4LP&J!y}'5Q2J!y}&UeSB}O2SB~!#9O/l!#9Ok!#=M,!#9O6!sE,!#9O$!sU-P!s62J!sV2W!sF2!#9O6!sE,!#9OU@V!t%'!#8<W@j!#87gg051QSC0QBGQB!4`i$1Q!-`9$!$vD<m!$vD,!57i%!vm'O2O1SC1f<QB}O1!$=W%C1O2O6!#|k&~QC1O3Q!yX+A!yX'M!yX-M!yX,C2O2SC!-Yr0m!yXln!yXAn!yX2n!yX2n!yX2n!yX2n!yXAn!yX_!#@%Fn!#@%=n!#@%3n!#@%8C4!u<,!#@%Z!sj%!#M\f!zk%C2!zk+g052USC5Q27!uo$!xF+!$Yo&!sO$SC6f=QC2O!zT+6!zT-C3QC6!zT/B!zT'P!zT-P!zT-7O2SC8!zT0n!zTloO!zT@!sE,!zT%!sU-P!s62J!sV2W!sF2!zT7!sE,!zTzo!zT>o!zT4o!zT:9O!zTe!sj$!zTn7!#6A/!x;,!zI,1SC:f>QC7O!zG+:!zG/8QC:!zG/C!zG'S!zG-S!zG-;O2SC!#V+0o!zGk50O!zG?!sE-!zG$!sU/P!s62J!sV2W!sF2!zG6!sE-!zGy!t/$!zG:50!zG3!s8$!zG7=O!zGe!sj$!zGn;!zG1!%[02!uB%!%8C+O1SC>f?QC;O!zU+>!zU/<QC>!zU/D!zU'X!zU-X!zU-?O2SC@!zU/50!zUl1O!zU@!sE,!zU%!sU-P!s62J!sV2W!sF2!zU7!sE,!zUn<CO3SC!$p=eC!$p=]!ya8?!yaB1!ya5Bf@QC?O!ya+B!ya/@QCB!ya/E!ya'Z!ya-Z!ya-CO2SCD!ya01!yal2O!ya@!sE,!ya%!sU-P!s62J!sV2W!sF2!ya7!sE,!#58y2!#58=2!#5832!#589EO!zUe!sj$!zUnC!zU1!wD+1L!zB%FfAQCCO!zB+F!zB/DQCF!zB/F!zB']!zB-]!zB-GO2SCH!zB02!zBl3O!zB@!sE,!zB%!sU-P!s62J!sV2W!sF2!zB7!sE,!zBz3!zB>3!zB43!zB:IO!zBe!sj$!zBnG!zB63!zB-JfBQCGO!zB+J!zB/HQCJ!zB/G!zB'`!zB-`!zB-KO2SCL!zB03!zBl!#OJ,!zB7!sE,!zB%!sU-P!s62J!sV2W!sF2!zB7!sE,!zBz4!zB>4!zB44!zB:MO!zBe!sj$!zBnK!zB0!/9j,!u<%QBF!zJ%NfCQCKO!zJ+N!zJ/LQCN!zJ/H!4pL+;RO1SCO!zR,CO!zR-PO2SCQ!zR04!zRl5O!zR@!sE,!zR%!sU-P!s62J!sV2W!sF2!zR7!sE,!zRz5!zR>5!zR45!zR:!we$S!u?'!zU\!sm$T!zXpP!zX,!/Om$CSQ<zO2QCT!zQ%UfDQCP!zQ,U!zQ/QQCU!zQ/I!51p/2>O1O1SCV!zV-V!zV-WO2SCX!zV05!zVl6!zVA6!zV26!zV26!zV26!zV26!zVA6!zV~!zV$6!zV>6!zV46!zV:YO1SCZ!u?'!zV\!sm$[!zVpW!zV-t!zY'Z!zY&[!/V`&1SC\fEQCW!z^,\!z^/XQC\!z^/J!z^-2!+N<$1SC!#D~,C!#D~-^O2SC_!z^06!z^l7!z^A7!z^27!z^27!z^27!z^27!z^A7!z^~!z^$7!z^>7!z^47!z^:`O1SCa!u?'!z^\!sm$b!z^p^!z^,!/^8%!za%a!za&b!za&!zf+cfFQC^!zf,c!zf/_QCcO3Q!0Ci$!%Qa,58O1!&IM$!sO%!6u6%!%hS15!7Yy%P!s2'2O!&5D$12df:!wJ98O1O3SCd!%Re-58O1f[!%Re$!$Op&K!6&8+!#su&Cd!tE&8!tE-8!tE'!u;&!/b2%!y@F9!y@>9!y@49!y@:eO1!w@%7iQCe!vT1!6sG$!~W$CO!$'?$Cf!uK$f0!vH-3Q<q!sb$SCgQ<|!sm%!v%-LQ!s\&QCg!u`X:!u`>:!u`4:!u`:h!u`/h!u`4N!u`'V!u`&i!u&%<v!ua4hO1SCj!ua$h!ua1MQ!s]+tQCj!{'&!uiV;!ui>;!ui4;!ui:k!ui/k!ui4O!ui'!7dO%ClO2SCm!u5$w!ul4kO1SCn!ul$k!ul1NQC!7q[%!~1%Cn!}y/!ut+!~N&q!utE<!ut><!ut4<!ut:oO1!tV,!uo0P!u#'!{-00Q1NQCoO1SCpQ<x!s1$!#3q+!v5$C!61Y$!/B+$!7UR%PO2SCq!$79&!t-&1ZO2SCrQ!/g265!7Z0%O3SCs!s^3_O2SCt!/g/$Cu!sD3dO2SCv!/g+$Cw!sD3!x,$x!/g%$Cy!sD3pO2SCz!/f~$C{!sD3uO2SC|!/f{/C}!sK3zO2SC~!/fx/D0!sK3}O2SD1!/fu$D2!sD223O2SD3!/fr$D4!sD3;O2SD5!/fo$D6!sD3@O2SD7!/fl$D8!sA0GO2SD9!/ff$D:O2SD!sq$<O2SD=O2SD>O2SD?O2SD!sl$AO2SDBO2SDCO2SDDO2SD!+PH%!s}%!6|Y%!zP'=!zP>=!v#%!3pp/!xR&2SD!th$H!sI%!/i{,!6}=$2d!#@d%=O!0rX,SDJO1SDKO3SDL!sY-7Q!s:%!/j$,!6}B41I!te,!sy/NO2SDOO1SDPO3SD!/j&,3:Q!s:%R!s:-;Q!#[>-=!#[>%SDSO1SDTO3SDU!sT-=Q!s:%!/i{,!6}J'!sY%W!ux%!/i{&2c!5_p9DJO2SD!$pW$DSO3SDZ!sY2n0QDYO2QDNO3SD!&$x$G!s9$SD\O2SD]O2SD^O2SD_O2SD`O2SDaO2SDbO2SDcO2SDdO2SDe!/<1$CqQDEQ!/sU,fP!/sR$Df!/sR3fP!/sO$Dg!/sO$Dh!sD3!yt$i!/sL$Dj!sD3!z'$k!/sI$Dl!sD3!yA$mQ4IO3SDn!sA0KO2SDoQ4LO3SDpO2SDqO2SDrO2SDs!&R=$!sR$p+05<!5Xb$1=!sh%f0!u=$!$;L$p+03TQDffHQ45Q5mQ5nQBV!s2$~QBUQ2[!s/'Q!s/'^!s/'a!s/'N!s/&Cf!s8'K!s/'T!s/'Y!sJ'i!s/'lQ5\QBUO!#Dv9SDt!#7l$O6Q=2QDhQDs!uM3;!uM2=!uM/PQDgfHQ4;!uM-;Q!s|2jQDr!s|3@!s|2B!s|/LQDifHQ4@!s|-@!s|3lQDq!s|3C!s|2F!s|/HQDkfHQ4C!s|-C!s|3nQDp!s|3G!s|2I!s|/DQDmfHQ4G!s|-G!s|/!ss2K!ss2L!ss/CQDofHQ4K!ss-K!ss-!',V,Cqe!|W$sQDD!t22!7\k$!t2,!#;V7>O!#HI-op+04jQCrfHQ1Z!tL,1Z!v?2CuQDC!t>3_!t>2a!s|/fQCtfHQ1_!s|-_!s|3wQDB!s|3d!s|2h!s|/bQCvfHQ1d!s|-d!s|3yQDA!s|3l!s|2m!s|/^QCxfHQ1l!s|-l!s|3{QD@!s|3p!s|2r!s|/ZQCzfHQ1p!s|-p!s|3}QD?!s|3u!x63!#>f'!t',VQC|fHQ1u!t'-u!{<30QD>!t'3z!t'6h!t'2RQC~fHQ1z!t'-z!t'32QD=!t'3}!t'120!s|/NQD1fHQ1}!s|-}!s|34QD<!s|223!s|29!s|/JQD3fHQ23!s|,23!s|36QD;!s|3!#5712!#57-4FQD5fHQ2!#57,2!#5738QD:!s|3!#5712C!s|/BQD7fHQ2!#57,2@!#3;<2!#4012H!ss/AQD9fHQ2!#40,2G!#3;7!s$1!u1$IQDe!t<'!#S=,DF!#B1,3SDu!#Bq+!#VH$!#3d3P!#3[%!#C8;>!sp%v!#C8/!4Ai+1SDw!uL'Q!&>l$DG!#J_,[!/0N$!t6+!tU$!sY+dQ!1zp$!sP&!ta$DG!u'/QDHQ!$Wb$1=!$Z4&[O2SDx!&0+G!&f|%LO2SDyQ5wQ9g!&ff%<u!&fT1Dz!&fT0L!&fM3D{!&fM/<uO2SD|!%$C,5SD}!&hcR5K!#EJ$~!&hc15!4&8%!&hc25!7O4$!u21E!0ma55N!&h`5E1!&h`:5N!s~2!sU$2!&36Rg053]!#QoG!1Ac=5!1Ac35!1Ac6O3O1SE3!wO%E4!uJ&E3O2QD|!wk'!#SLH!1?i=5!#H]$E5!t^0W!w|$E6!ta6!0??%!wg17Q2!&F+'!'Pn1!3a#,!&>zE!18s%!2`J%E8!3S&'!&C&%BQE8!0VeO!s+$8!tm,!#J]&Q24!2/d%E9f!u\$If2QE9O!0VZ1!s+$8!~B+WO1QE6QE5O!&8r~!&8rQ!s+$!0If%i32!1Xt%9pB2132O8QDug054N!#6>/!&8S-Dv!2`;$Dvfa!uN+!'V+Z;!&bNC!-31,!+#j<@8!&Da$!'UvM;hQ1FQ!1V/%Q1RQ?nQ1Ff2!'C2%!zp/!xP-Bf!&;O+5!4Sl&!s5,p+01jp+057!'_p&g055\!#Uc,!vt/p+01hg0571!#5C/!4V]05!4V]&p+01iO3f`O!&:[,DH!sQ%DH!}H&D!6}B%g057L!}Y$I!t|/LO2SE:Q1M!wr4!&NH%!ww+@G!vk;Q5w!4Ij&!#7c/!4VY$!#7`1?!#7`9@!#7`4!#7]5A!0~@L5!6Ja$E;!#7]0!tp'I!tF,!$3P$!tx/I!si,!sC'!u$0!sF'B!sF+!u0?!sT'C!w7+<!u;FE<!#9h2!&B#05C!yG$5<!&A]&!s+$!#3R5O5Q!3ym'E:!'#%&!wo/?!wo7@!wo-!vc0!w`9B!w`NB!#<<4!#;y/!tj%E<!wZ8D!wZBE!wZPF!wZ+=!wZG=O2SE>!u11!&hO;!-;I2!3hk'4Q7NO3!,bq4E?!}4+!&XJD!&UfF!&SF&!&opY7U!#<cF7RQE8!&X=$!&YIM!&VL\!&W@'SE@Q7V!t9~!&YG,7W!&pRJE8Q!4Ku-!&pHe!&p&0!&oU;ff4!~9%!3d+$!&o&$Q24f1!/TF$!3c\$Q1RQ:p!1w?&:p!8R;$FQ24f4f5!&nwD!&nYB!&n;/!#;c-!4[I-!#;E$FO!4b%/5!6RV$EAO!+:E+!sP/!#EX9F!|I%BQEA!~S%QE>!s]-!tK,EAQEBf7f8p!-\j&2O<!#69@!s+$!#Be-j!s+$=O5O6Q34f4!#S3%LQDd!#Q$+!$jD05=!$by-SECO2SED!#P~3!#l0'>O1!$U>/EE!#PQ1ECQ!#PQ,f0O1Q!sJ+dQ!$$l$DKO2QEDg0583QEC!#O]/!#Ko,!yc6!#42,!'$,/;!+su/1Q6:O!1Zuf7R!-f|'!&cDKE@!#4~Z!+nL85O6!sXR6!sX>U!&e4D!-zES!&gD-!#4{VgQ2cQBD!07s$EFO2Q!3-m'!/ag'!$j\+3SEGO!&f/FEGQ5iQ!/Kj'!#5C[!#57B!,l2,0!4,j&MQ1Rf5Q!3rH,Ff3!+mp/FQ!4Z1$!#GC%E!#5g%!}A-!#GR%EH!'`2%!#5MQ!#5A2!+kw'!#4G$BO!&{y,!~:%B!-3s$Jp!5jp%3Cp+05<!&eN/!3qK/!s+$EO2O6Q35f>!#3u%MQDcf=!s1$QQDb!#^&/1!$aq3!#J]%!#wh'EIO1SEJ!#^-5!#xI3!#4:0!#jy,SEK!#]42EIQDOQ!#\iIDyQDzQD{Q!#[ZID~QE0QE1Q!#YkTQE4Q!#V`'!#LS2!2^vKE!2^v/!'3\'5hO3!1-6_:|!&~S,!#aD$If!w;1!2_275WO!2_2~!2_2\!s+$!#VL%p!#VA%SELQ38f<!z}&RQDa!zr&EJQEKQELQ3:f;!sE&UQD`f:!s1$VQD_f9!s1$XQD^!{O0!$T3-!{I%BFO2SEM!#<I4bQE:!&bC$!#<7&!zy2MQDW!zy~!zye!#Y?=!#<SFY!sj$r!#<Y$!#8=%FO2O3Q7:g059?!{J$T!2B6+!{0@!{#0!wM$f0!wE&Q2bQ:V!w0%1!-e?,5WO1O!sq%!zd~!zdaQ3>f8!zB&ZQD]!x|~!x|^!':VP!,j'259b!s-%:KQ!#>2-!,iF+!#QJ3N!#D>1!''8,!'Do%?!,Tb&3!'Dm19Q!,TWl!#A-9E@!-cMG!,Ts~!,Tsk!,Sc4!0DN%?!49+$EO!$L<$!4876!t#[!s/&B!#:h%SEP!t2+!#Hn&:S!2Ja~!2Ja&!,Szx1RQ:rf;O2Q:IQ!,Sw$@P!#D~+6!$8C'!+d>%EQO!,Sm'!,T758Q2df9!#=4-SE!'}t$@QO3!#Dm=!#SNT!,Suh!#T+'W!#T+%SES!'UVX!sh%H!s0&p,2h0p,2b0p+0!s<$2Cp+03Vp+03Yp+03Zp+03[p+047!2IN~!2INR!s+$!#8G/Q=2QD[QD\!#8>~!#8>~!#8>-2cQ!#7WDAyf:!,Ie$3!'<%+!'U6,7!'U6o!'ToD!'SpD!2Y\[<<!39S^<>Q!38Xc!#6z'EO!#7b`EP!#7>15h!#7>~!#7>0!,wDx:oQ:qQ@BQ!-AY$!1`;&K!1`;'O!+tn$!#7U+EQ!#7D4ER!#MQ$!2FM,!#72~!#72,!,vJV!#6~_!#Oa,!#702n!#70E!'e_~!'e_S!s+$!#700!#V8~!#V8}!~uW!0a61!301-!~uH!sf2!#CV'!#W7/!~iI!}F'!#u>$d!$-V$O!0a~/2df!%>{-!#wb0!#W@+!zS2+042!$-g~!$-g^p!#O[$!$>C81RQ1RQ!$_2-!$_$6g05:lQDNQDJ!$_6+!$rL%=O1QDHQDS!5bB$!s@%W!s0&g05<D!#W]&9SE!1]n$1O3QDD!#qY&!tE%!8Xv&Q!sJ$1!$UZ-!8Xm&!sA$SEUO1SE!7|}/37Q!s72!8X]5!sd&W!#n$$!7yB/3:Q!s72!8XM%!sZ&YO1SE!7xF/3=Q!s72!$Yq&EY!u502!$Yk:EUO2SE!7xH$EY!sV4n0QE[O2QEWO!5PB&E!7x@9O2e!%m3/5=O2fPO2ei332H!$4K$!zY$33i342H8!s2$4i352H7!s2$!'Kv$=!sP-!{'$35i362H6!s2$6i372H!sP$37i382H!sJ%8i392H!s\%9i3:2H!}-$3!#fZ$l!s+$!#sQ&4O4!&4G%B{O2e!sN$!%lB%i3;4__rc!s:$;pB0131i3<4Hinv!s4$<!3;^$n211100001012!s/$0!$$R$=i3=3Hfr!sS$=!sSE>3H!9L1$3>!sSC!s+$0!sL'0!sL-12n!sL$212ki3?4Hsok!u8$?i3@3Hfb!s3$@i3A3Hv!s3%Ai3B5Hpin!%o9$Bi3C4Hsc!sk$3Ci3D3Hs!u|%D!&7k@!7?%%4!7?%84!7?%74!7?%3SE\eQE\ei3E4Hclo!tH$Ei3F3Hcv!s3$Fi3G3Hc!u4%Gi3H3Hh!t|%Hi3I4Hinr!s4$Ii3J4Hin!sB%Ji3K3Hby!s3$Ki3L5Hone!uj%Li3M3TAB!s3$Mi3N3HA!wQ%Ni3O3HA!w>$3O!w8+0!w^5!yJ%P3Rt3!sS$Pi3Q3Rt!uN$3Q!s`?!xm%R3Rt!tB%R!xG7!t5/!wMA<!w6&;!wM9;!wM8=!wM3ei3S3Cdt!t`$Si3T3Cad!s3$T!uBEU3Cto!sS$U!uB?!sS%V3Cti!sS$V!sSEW5Coutb!sU$W!sUEX4Cin!sT%X!sTEY4Cna!u-%Y!sTEZ4Cao!y/%Z!sTE[4Cn!sT&[!sTE\4Cna!v3%\!sTE]4Cai!t&%]!sTE^4Cn!sT&^!sTE_3Col!sS$_!sSE`3Ci!sS%`!{&Ci3a7Rhold6!#7\$ai3b5!s7$!sf$bi3c5Rbits!s5$c!z2Ed5Routp!sU$d!sUEe4!sU$B013e!uOEf3Ri!&--$f!sSEg3Rp!u|%g!sSEh4Rl!&8~$3h!sTEi4Rpt!sT%i!sTEj3Rnh!sS$j!sSEk4Rhv!t%%k!sTEl4Rnx!sT%l!xYEm6Mmap_W!xX$mi3n!s6%P!s6$ni3o!s6%S!s6$oi3p!s6%Z!s6$pi3q!s6%f!s6$qi3r6Mleft!#:4$ri3s5Mou!s5&si3t3Mf!#8Q$ti3u3Mz!#84$ui3v4M!xd$213vi3w4Minp!s4$wi3x4Mwin!s4$xi3y6Mcod!#8n%yi3z5Mwor!#<:$zi3{5Mle!#;x%{i3|3M!#;j%|i3}4Mrod!s4$}i3~3CS!#:I$~i405Csp47pB2140i413CP!v3$41i423CI!s3%2i433CI!v=$43i443CS!s@%4i453CS!s@%5i463CSI!s3$6i473CZ!sM%7i483CZO!s3$8i493CZ!sM%9i4:3CZ!w0$4:i4;3Cf!sZ%;i4<3Cf!t%%<i4=3Cf!sZ%=i4>3Cf!sZ%>i4?3Cf!wa$4?i4@3Co!sg%@i4A3Co!sg%Ai4B3Co!sg%Bi4C3Co!sg%Ci4D3Co!sg%Di4E7Cnofas!w\$4Ei4F6Chook!vz$4Fi4G5CTOT!yb$4Gi4H6Cflush!s6$Hi4I3CWB!s3$Ii4J3CP!sP%Ji4K3CI!s3%Ki4L2C!tN%Li4M3CZ!tu%Mi4N3Cs!xr$4Ni4O4Cre!tX%Oi4P2G4pB014Pi4Q2G3!s2$!#=aD4R2G1!sR$!#=`'!#C|;4S2G8!sR$S!}'D4T3G!#\'$4T!sSEU2G2!sR$U!}VD4V2Ih!sR$Vi4W2In!s2$W!u_EX2Ib!sR$X!sREY3G19!sS$Y!sSEZ2G!u_%!#<HD4[2G5!sR$!#<FD4\3G!#__$4!#<ED4]3G2!t$%!#<DD4^2G6!sR$!#<BD4_3G2!yo%!#<BD4`3G2!x7%`!sSEa3G2!s3$4ai4b3G1!t5%b!w8Ec3G1!uc%c!t5Ed3G2!{H%d!{HEe3G1!x;%!#<WD4f3G3!t$%!#<WD4g3G1!x<%!#<WD4h3G1!}x%!#<VD4i3G1!w;%!#<UD4j3G!-'T$4!#<UD4k3G1!y?%!#<TD4l2G!|A%l!sREm2HF!sR$m!sRC!wy?!~n%n2H!~6%ni4o4Hb6!y]%oi4p2H!#30$pi4q2RI!s2$qi4r2HJ!s2$ri4s2HM!s2$si4t1!s1%t!tI$}!s+$|o").
Qed.

  Lemma cl_step_E : forall r R M,
    LMEM v (mkW s c r) M -> CJS r R -> RINV (cv_NI v) (cv_NO v) r -> 0 < ir_have r -> ir_bits r + 8 < 64 ->
    code_bits (cent1 (ir_hold (pull1 c r))) <= ir_bits r + 8 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xa88))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xaf4))) M s6u_rom)
               /\ CJE (pull1 c r) R1.
  Proof.
    intros r R M HM HJ RI Hh Hb64 Hb. open_djs HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    c1_prep C TD Hofs HM Rt1 Rt2 Rt3 HA0 HA1 TAB Hones.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    pose proof (code_bits_range (cent1 (ir_hold (pull1 c r)))) as Hcb.
    pose proof (code_val_range (cent1 (ir_hold (pull1 c r)))) as Hcv.
    pose proof (clo_range (cent1 (ir_hold (pull1 c r)))) as Hclo.
    unfold cent1 in Hb, Hcb, Hcv, Hclo |- *. cbn [ir_hold pull1] in Hb, Hcb, Hcv, Hclo |- *.
    arm_symexP (@nil (Z * expr)) ilC1 34%nat [true; true; true; true; true; true] [RVal (EVar 50%nat); RVal (EVar 55%nat)] cpins1 cvb1 v r
      [Z.ones db; A; b0; h0; n0;
       code_val (cat (is_codes s) (is_lencode s) (BITSv (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) db));
       is_have s; is_nlen s + is_ndist s; is_nlen s; db;
       clo (cat (is_codes s) (is_lencode s) (BITSv (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) db))]
      NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xa88))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: c1_side Hby Rbits Rhold Hb64 Rt1 Rt2 TAB HA0 HA1 Hext.
    all: match goal with |- ?G => idtac "LEFTC1E" G end.
    exists R1. split; [by_run Hms|].
    cj_close HR1 Hfr r Hby Rbits Rhold Hb64 Hh Rnh Rnx0 CI0.
  Qed.

  Lemma cl_dry : forall r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> CJS r R -> RINV (cv_NI v) (cv_NO v) r -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xa88))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros r R M HM HRC HJ RI Hh. open_djs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    c1_prep C TD Hofs HM Rt1 Rt2 Rt3 HA0 HA1 TAB Hones.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilC1 14%nat [false] [RVal (EVar 50%nat); RVal (EVar 35%nat)] cpins1
      [(45%nat, 2 ^ 15); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 2 ^ 31); (49%nat, 2 ^ 31); (50%nat, 2 ^ 64);
       (51%nat, 2 ^ 32); (52%nat, 2 ^ 32); (53%nat, 2 ^ 31); (54%nat, 16)] v r
      [Z.ones db; A; b0; h0; n0; ir_ret r mod 2 ^ 64; is_have s; is_nlen s + is_ndist s; is_nlen s; db] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xa88))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTC1D" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as G26'. symex_reg HR1 (19%bv : reg) as G18'. symex_reg HR1 (26%bv : reg) as G25'.
    symex_reg HR1 (13%bv : reg) as G13'. symex_reg HR1 (11%bv : reg) as G11'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr.
    all: first [ rewrite (Hfr (23%bv : reg) eq_refl); rewrite G24; rewrite Hh; reflexivity
               | rewrite G18'; f_equal; clear - Ib Hh; lia
               | rewrite G25'; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - In Hh; lia
               | rewrite G26'; apply zw_neg_mod
               | exact G13' | exact G11'
               | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption | rewrite Hh; reflexivity] end
               | match goal with |- ?G => idtac "DRY LEFT" G end ].
  Qed.
End CodeL1.
End FXG.
End InflA_Codelens1.
Export InflA_Codelens1.

Module InflA_Codelens2.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflDec6.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

(* [comment removed for export] *)

Definition ilCN : cfg := ilSx [(addr! (AddrU.f_inflate + 0xb84)); (addr! (AddrU.f_inflate + 0xbdc)); (addr! (AddrU.f_inflate + 0xc34)); (addr! (AddrU.f_inflate + 0xc88)); (addr! (AddrU.f_inflate + 0xcbc)); (addr! (AddrU.f_inflate + 0xd20))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section NeedLoops.
  Variable v : icv.
  Variables (s : inflate_state).
  Hypothesis C : ictx v.
  (* [comment removed for export] *)
  Variables (n hb chi h0 n0 : Z).
  Hypothesis Hn : 0 < n <= 56.
  Hypothesis Hhb : 0 <= hb <= 15.
  Hypothesis Hchi : 0 <= chi < 2 ^ 24.
  Hypothesis Hn0 : 0 <= n0.

  (* [comment removed for export] *)
  Definition NK (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 16 = zw (is_have s) /\ getr R 11 = zw (is_nlen s + is_ndist s) /\ getr R 12 = zw (is_nlen s) /\ getr R 13 = zw (is_lenbits s)
    /\ getr R 15 = zw (Z.ones (is_lenbits s)) /\ getr R 14 = zw (ctab6 v (is_lencode s)) /\ getr R 21 = zw 1
    /\ getr R 30 = zw hb /\ getr R 31 = zw n /\ getr R 29 = zw chi
    /\ getr R 26 = zw (cv_I0 v + n0) /\ getr R 6 = zw h0.
  (* [comment removed for export] *)
  Definition NJS (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    NK r R /\ getr R 25 = zw (ir_hold r) /\ getr R 5 = zw (ir_bits r) /\ getr R 7 = zw (ir_bits r)
    /\ getr R 23 = zw (ir_have r) /\ getr R 19 = zw (cv_I0 v + ir_next r) /\ getr R 28 = zw (cv_I0 v + ir_next r)
    /\ n0 + (h0 - ir_have r) = ir_next r /\ 0 <= h0 - ir_have r.
  (* [comment removed for export] *)
  Definition NJE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    NK r R /\ getr R 25 = zw (ir_hold r) /\ getr R 5 = zw (ir_bits r)
    /\ getr R 23 = zw (ir_have r) /\ getr R 17 = zw (cv_I0 v + ir_next r).

  Ltac open_njs HJ :=
    let X := fresh in pose proof HJ as X; unfold NJS, NK in X;
    destruct X as ((HF & G9 & G16 & G11 & G12 & G13 & G15 & G14 & G20 & G30 & G31 & G29 & G25 & G6) & G22 & G5 & G7 & G24 & G18 & G28 & In & Ih); open_fixc HF.

  Definition npins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (16, EVar 45%nat); (11, EVar 46%nat); (12, EVar 47%nat); (13, EVar 48%nat); (15, EVar 49%nat); (14, EVar 50%nat); (21, ELit 1);
     (30, EVar 51%nat); (31, EVar 52%nat); (29, EVar 53%nat); (26, EAdd (EVar 43%nat) (EVar 55%nat)); (6, EVar 54%nat);
     (25, EVar 40%nat); (5, EVar 41%nat); (7, EVar 41%nat); (23, EVar 36%nat);
     (19, EAdd (EVar 43%nat) (EVar 44%nat)); (28, EAdd (EVar 43%nat) (EVar 44%nat))].
  Definition nvb : list (nat * Z) :=
    [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 31); (48%nat, 16); (49%nat, 2 ^ 15); (50%nat, 2 ^ 63); (51%nat, 16); (52%nat, 64);
     (53%nat, 2 ^ 24); (54%nat, 2 ^ 31); (55%nat, 2 ^ 31)].

  Hypothesis Hhv : 0 <= is_have s < 2 ^ 32.
  Hypothesis Hnd : 0 <= is_nlen s < 2 ^ 31 /\ 0 <= is_ndist s < 2 ^ 31.
  Hypothesis Hlb : 1 <= is_lenbits s <= 15.
  Hypothesis HA : 0 < ctab6 v (is_lencode s) /\ ctab6 v (is_lencode s) + 4 < 2 ^ 63.

  Ltac njs_close HR Hfr HF c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 :=
    let Q24 := fresh in let Q22 := fresh in let Q5 := fresh in let Q7 := fresh in let Q18 := fresh in let Q28 := fresh in let Q17 := fresh in
    symex_reg HR (23%bv : reg) as Q24; symex_reg HR (25%bv : reg) as Q22; symex_reg HR (5%bv : reg) as Q5; symex_reg HR (7%bv : reg) as Q7;
    symex_reg HR (19%bv : reg) as Q18; symex_reg HR (28%bv : reg) as Q28; symex_reg HR (17%bv : reg) as Q17;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold NJS, NJE, NK, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ assumption
          | lazymatch goal with |- LFIXc _ _ => lfixc_close Hfr HR end
          | lazymatch goal with |- getr _ ?k = _ => rewrite (Hfr k eq_refl); assumption end
          | rewrite Q24; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q22; f_equal; lia
          | rewrite Q5; f_equal; lia
          | rewrite Q7; f_equal; lia
          | rewrite Q18; f_equal; lia
          | rewrite Q28; f_equal; lia
          | rewrite Q17; f_equal; lia
          | lia
          | match goal with |- ?G => idtac "NJS LEFT" G end ].

  Lemma cn17_step_H : forall c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < n -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xb84))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xb84))) M s6u_rom) /\ NJS c (pull1 c r) R1.
  Proof.
    intros c r R M HM HJ RI CI Hb Hh. open_njs HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 17%nat [true; true; true; true] (@nil (option expr)) npins nvb v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xb84))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTNH" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hn; lia).
    njs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.
  Lemma cn17_step_E : forall c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < n -> n <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xb84))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc88))) M s6u_rom) /\ NJE c (pull1 c r) R1.
  Proof.
    intros c r R M HM HJ RI CI Hb Hb8 Hh. open_njs HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 18%nat [true; true; true; false] (@nil (option expr)) npins nvb v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xb84))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTNE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hn; lia).
    njs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.
  Lemma cn17_dry : forall c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < n -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xb84))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom) /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros c r R M HM HRC HJ RI CI Hb Hh. open_njs HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones. open_retc HRC.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 11%nat [false] [RVal (EVar 56%nat); RVal (EVar 35%nat)] npins
      (nvb ++ [(56%nat, 2 ^ 64)]) v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xb84))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTND" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as G26'. symex_reg HR1 (19%bv : reg) as G18'. symex_reg HR1 (26%bv : reg) as G25'.
    symex_reg HR1 (13%bv : reg) as G13'. symex_reg HR1 (11%bv : reg) as G11'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr;
      first [ rewrite (Hfr (23%bv : reg) eq_refl); rewrite G24; rewrite Hh; reflexivity
            | exact G18'
            | rewrite G25'; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - In Hh; lia
            | rewrite G26'; apply zw_neg_mod
            | exact G13' | exact G11'
            | assumption
            | match goal with |- ?G => idtac "NDRY LEFT" G end ].
  Qed.

  Lemma cn16_step_H : forall c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < n -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xbdc))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xbdc))) M s6u_rom) /\ NJS c (pull1 c r) R1.
  Proof.
    intros c r R M HM HJ RI CI Hb Hh. open_njs HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 17%nat [true; true; true; true] (@nil (option expr)) npins nvb v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xbdc))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTNH" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hn; lia).
    njs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.
  Lemma cn16_step_E : forall c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < n -> n <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xbdc))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xcbc))) M s6u_rom) /\ NJE c (pull1 c r) R1.
  Proof.
    intros c r R M HM HJ RI CI Hb Hb8 Hh. open_njs HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 18%nat [true; true; true; false] (@nil (option expr)) npins nvb v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xbdc))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTNE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hn; lia).
    njs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.
  Lemma cn16_dry : forall c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < n -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xbdc))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom) /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros c r R M HM HRC HJ RI CI Hb Hh. open_njs HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones. open_retc HRC.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 11%nat [false] [RVal (EVar 56%nat); RVal (EVar 35%nat)] npins
      (nvb ++ [(56%nat, 2 ^ 64)]) v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xbdc))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTND" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as G26'. symex_reg HR1 (19%bv : reg) as G18'. symex_reg HR1 (26%bv : reg) as G25'.
    symex_reg HR1 (13%bv : reg) as G13'. symex_reg HR1 (11%bv : reg) as G11'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr;
      first [ rewrite (Hfr (23%bv : reg) eq_refl); rewrite G24; rewrite Hh; reflexivity
            | exact G18'
            | rewrite G25'; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - In Hh; lia
            | rewrite G26'; apply zw_neg_mod
            | exact G13' | exact G11'
            | assumption
            | match goal with |- ?G => idtac "NDRY LEFT" G end ].
  Qed.

  Lemma cn18_step_H : forall c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < n -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc34))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc34))) M s6u_rom) /\ NJS c (pull1 c r) R1.
  Proof.
    intros c r R M HM HJ RI CI Hb Hh. open_njs HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 17%nat [true; true; true; true] (@nil (option expr)) npins nvb v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc34))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTNH" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hn; lia).
    njs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.
  Lemma cn18_step_E : forall c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < n -> n <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc34))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd20))) M s6u_rom) /\ NJE c (pull1 c r) R1.
  Proof.
    intros c r R M HM HJ RI CI Hb Hb8 Hh. open_njs HJ. open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 18%nat [true; true; true; false] (@nil (option expr)) npins nvb v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc34))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTNE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hn; lia).
    njs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.
  Lemma cn18_dry : forall c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < n -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc34))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom) /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros c r R M HM HRC HJ RI CI Hb Hh. open_njs HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones. open_retc HRC.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    arm_symexP (@nil (Z * expr)) ilCN 11%nat [false] [RVal (EVar 56%nat); RVal (EVar 35%nat)] npins
      (nvb ++ [(56%nat, 2 ^ 64)]) v r
      [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); hb; n; chi; h0; n0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xc34))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTND" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as G26'. symex_reg HR1 (19%bv : reg) as G18'. symex_reg HR1 (26%bv : reg) as G25'.
    symex_reg HR1 (13%bv : reg) as G13'. symex_reg HR1 (11%bv : reg) as G11'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr;
      first [ rewrite (Hfr (23%bv : reg) eq_refl); rewrite G24; rewrite Hh; reflexivity
            | exact G18'
            | rewrite G25'; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - In Hh; lia
            | rewrite G26'; apply zw_neg_mod
            | exact G13' | exact G11'
            | assumption
            | match goal with |- ?G => idtac "NDRY LEFT" G end ].
  Qed.
End NeedLoops.
End FXG.
End InflA_Codelens2.
Export InflA_Codelens2.

Module InflA_Codelens3.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflNeed6.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflDec6.
Import InflArmLib6e.
Import InflA_ClS.InflA_CodelensS.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
Lemma le8_eqm : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> Z_to_le_bytes 8 a = Z_to_le_bytes 8 b.
Proof.
  intros a b H. rewrite <- (SymExec.Z_to_le_bytes_mod 8 a), <- (SymExec.Z_to_le_bytes_mod 8 b). change (8 * Z.of_nat 8) with 64. rewrite H. reflexivity.
Qed.
Lemma cell_nlens : forall M (a S : Z), cell s6u_segs M a 8 (- (S + 169)) -> cell s6u_segs M a 8 (18446744073709551447 - S).
Proof.
  intros M a S H. unfold cell in *. rewrite H. f_equal. apply le8_eqm.
  replace (18446744073709551447 - S) with (- (S + 169) + 1 * 2 ^ 64) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Definition ilCF : cfg := ilSx [(addr! (AddrU.f_inflate + 0xd64)); (addr! (AddrU.f_inflate + 0xd94)); (addr! (AddrU.f_inflate + 0xa0c)); (addr! (AddrU.f_inflate + 0xda4))] [].

Section Fill.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Lemma cl_fill : forall k s c r R M h tgt len,
    Z.of_nat k = tgt - h -> 0 < tgt - h -> 0 <= h -> tgt <= 320 -> 0 <= len < 65536 -> arr_len (is_lens s) = 320 ->
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    getr R 2 = zw (cv_sp v - 256) -> getr R 8 = zw (cv_S v) ->
    getr R 16 = zw h -> getr R 5 = zw (tgt - h) -> getr R 6 = zw len -> getr R 7 = zw 320 ->
    exists R' M',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd64))) M s6u_rom) (mkst R' (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd94))) M' s6u_rom)
      /\ LMEM v (mkW (iset_lens s (fillk (is_lens s) h k len)) c r) M'
      /\ getr R' 16 = zw tgt
      /\ (forall rg, reg_in rg [5; 16; 28; 29]%bv = false -> getr R' rg = getr R rg)
      /\ MFRAME v (ir_put r) (ir_put r) M M'
      /\ (forall w0, RETC v w0 M -> RETC v w0 M').
  Proof.
    induction k as [|k IH]; intros s c r R M h tgt len Hk Hpos Hh Htgt Hlen Halen HM Hput G2 G27 G16 G5 G6 G7; [lia|].
    open_ictx C. open_lmem HM. open_frame Mfr. unfold mapped in *.
    pose proof (cell_nlens _ _ _ Fnlens) as Fnl. clear Fnlens.
    destruct (Z.eq_dec (h + 1) tgt) as [Elast|Nlast].
    - (* [comment removed for export] *)
      assert (K0 : k = 0%nat) by lia. subst k.
      symex s6u_segs ilCF 12%nat [true; true; false] [RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
        [(2, EVar 32%nat); (8, EVar 33%nat); (16, EVar 34%nat); (5, ESub (EVar 35%nat) (EVar 34%nat)); (6, EVar 36%nat); (7, ELit 320)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 512); (35%nat, 512); (36%nat, 65536)]
        NoRegions [cv_sp v - 256; cv_S v; h; tgt; len] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd64))) M s6u_rom) R' HR' Hfr Hms.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTF1" G end.
      set (M1 := wbytes M (zw (cv_S v + h * 2 ^ 1 + 168)) (Z_to_le_bytes 2 len)) in *.
      assert (HM1 : LMEM v (mkW (iset_lens s (arr_set (is_lens s) h (wrap16 len))) c r) M1).
      { subst M1. replace (zw (cv_S v + h * 2 ^ 1 + 168)) with (zw (cv_S v + 168 + 2 * h)) by (f_equal; lia).
        apply (LMEM_store_lens v C s c r M h len len HM Hput); [lia | exact Halen | apply le2_wrap16]. }
      exists R', M1. split; [subst M1; by_run Hms|].
      split; [cbn [fillk]; exact HM1|].
      symex_reg HR' (16%bv : reg) as Q16. split; [rewrite Q16; rewrite ?szwrap32_small by lia; f_equal; lia|]. split; [fr_weak Hfr|].
      subst M1. split.
      { apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS Hh; lia | clear - CS Hh Htgt Hpos; cbn; lia | right; left; clear - Hh Htgt Hpos; cbn; lia]. }
      intros w0 H0. apply (RETC_other v C); [exact H0 | clear - CS Hh; lia | clear - CS Hh Htgt Hpos; cbn; lia | unfold sep in CfS; clear - CfS CS Hh Htgt Hpos; cbn; lia].
    - (* [comment removed for export] *)
      symex s6u_segs ilCF 12%nat [true; true; true] [RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
        [(2, EVar 32%nat); (8, EVar 33%nat); (16, EVar 34%nat); (5, ESub (EVar 35%nat) (EVar 34%nat)); (6, EVar 36%nat); (7, ELit 320)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 512); (35%nat, 512); (36%nat, 65536)]
        NoRegions [cv_sp v - 256; cv_S v; h; tgt; len] NoVals F0 F0'
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd64))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTF2" G end.
      set (M1 := wbytes M (zw (cv_S v + h * 2 ^ 1 + 168)) (Z_to_le_bytes 2 len)) in *.
      set (s1 := iset_lens s (arr_set (is_lens s) h (wrap16 len))).
      assert (HM1 : LMEM v (mkW s1 c r) M1).
      { subst M1 s1. replace (zw (cv_S v + h * 2 ^ 1 + 168)) with (zw (cv_S v + 168 + 2 * h)) by (f_equal; lia).
        apply (LMEM_store_lens v C s c r M h len len HM Hput); [lia | exact Halen | apply le2_wrap16]. }
      symex_reg HR1 (16%bv : reg) as Q16. rewrite ?szwrap32_small in Q16 by lia.
      symex_reg HR1 (5%bv : reg) as Q5. rewrite ?szwrap32_small in Q5 by lia.
      destruct (IH s1 c r R1 M1 (h + 1) tgt len ltac:(lia) ltac:(lia) ltac:(lia) Htgt Hlen ltac:(subst s1; cbn; rewrite arr_len_set; exact Halen) HM1 Hput
                  ltac:(rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2) ltac:(rewrite (Hfr1 (8%bv : reg) eq_refl); exact G27)
                  ltac:(rewrite Q16; f_equal; lia) ltac:(rewrite Q5; f_equal; lia) ltac:(rewrite (Hfr1 (6%bv : reg) eq_refl); exact G6) ltac:(rewrite (Hfr1 (7%bv : reg) eq_refl); exact G7))
        as (R' & M' & Hms2 & HM' & Q16' & Hfr' & MF' & RC').
      exists R', M'. split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      split; [subst s1; cbn [fillk]; replace (is_lens (iset_lens s (arr_set (is_lens s) h (wrap16 len)))) with (arr_set (is_lens s) h (wrap16 len)) in HM' by (destruct s; reflexivity);
              replace (iset_lens (iset_lens s (arr_set (is_lens s) h (wrap16 len))) (fillk (arr_set (is_lens s) h (wrap16 len)) (h + 1) k len))
                with (iset_lens s (fillk (arr_set (is_lens s) h (wrap16 len)) (h + 1) k len)) in HM' by (destruct s; reflexivity); exact HM'|].
      split; [exact Q16'|]. split.
      { intros rg Hrg. rewrite (Hfr' rg Hrg). apply Hfr1. exact Hrg. }
      subst M1. split.
      { apply (MFRAME_trans v (ir_put r) (ir_put r) (ir_put r) M (wbytes M (zw (cv_S v + h * 2 ^ 1 + 168)) (Z_to_le_bytes 2 len)) M'); [| exact MF'].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS Hh; lia | clear - CS Hh Htgt Hpos; cbn; lia | right; left; clear - Hh Htgt Hpos; cbn; lia]. }
      intros w0 H0. apply RC'. apply (RETC_other v C); [exact H0 | clear - CS Hh; lia | clear - CS Hh Htgt Hpos; cbn; lia | unfold sep in CfS; clear - CfS CS Hh Htgt Hpos; cbn; lia].
  Qed.
End Fill.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section BodyRegs.
  Variable v : icv.
  (* [comment removed for export] *)
  Definition BKc (s : inflate_state) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 11 = zw (is_nlen s + is_ndist s) /\ getr R 12 = zw (is_nlen s) /\ getr R 13 = zw (is_lenbits s)
    /\ getr R 15 = zw (Z.ones (is_lenbits s)) /\ getr R 14 = zw (ctab6 v (is_lencode s)).
  (* [comment removed for export] *)
  Definition KREG (s : inflate_state) (r : iregs) (len copy : Z) (R : bvmap 5 word) : Prop :=
    BKc s r R /\ getr R 16 = zw (is_have s) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 17 = zw (cv_I0 v + ir_next r) /\ getr R 6 = zw len /\ getr R 5 = zw copy.
  (* [comment removed for export] *)
  Definition WREG (s : inflate_state) (r : iregs) (R : bvmap 5 word) : Prop :=
    BKc s r R /\ getr R 16 = zw (is_have s) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 17 = zw (cv_I0 v + ir_next r) /\ getr R 31 = zw (ir_have r).

  (* [comment removed for export] *)
  Definition foot_pc (s : inflate_state) : Z := if is_have s <? is_nlen s + is_ndist s then (addr! (AddrU.f_inflate + 0xa0c)) else (addr! (AddrU.f_inflate + 0xda4)).

  (* [comment removed for export] *)
  Definition body_post (w : iw) (M : word -> option byte) (res : ares bool) (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | ARun true w' => pc' = foot_pc (w_s w') /\ WREG (w_s w') (w_r w') R' /\ LMEM v w' M' /\ RETC v w' M' /\ LX v w'
                      /\ same_blocks (w_s w) (w_s w') /\ MFRAME v (ir_put (w_r w)) (ir_put (w_r w')) M M'
    | ARun false w' => arm_post v w M (ARun tt w') R' M' pc' /\ is_mode (w_s w') = BAD
    | ALeave w' => arm_post v w M (ALeave w') R' M' pc'
    | ARet _ _ => False
    end.
End BodyRegs.

Section Tail.
  Variable v : icv.
  Hypothesis C : ictx v.

  Definition kpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (25, EVar 40%nat); (19, EVar 41%nat); (23, EVar 36%nat); (17, EAdd (EVar 43%nat) (EVar 44%nat));
     (11, EVar 46%nat); (12, EVar 47%nat); (13, EVar 48%nat); (15, EVar 49%nat); (14, EVar 50%nat);
     (16, EVar 45%nat); (6, EVar 51%nat); (5, EVar 52%nat)].
  Definition kvb : list (nat * Z) :=
    [(45%nat, 512); (46%nat, 2 ^ 32); (47%nat, 2 ^ 31); (48%nat, 16); (49%nat, 2 ^ 15); (50%nat, 2 ^ 63); (51%nat, 65536); (52%nat, 256)].

  (* [comment removed for export] *)
  Lemma cl_tail : forall s c r R M len copy,
    is_mode s = CODELENS -> KREG v s r len copy R ->
    0 <= is_have s <= is_nlen s + is_ndist s -> 0 <= is_nlen s /\ 0 <= is_ndist s /\ is_nlen s + is_ndist s <= 320 -> arr_len (is_lens s) = 320 ->
    1 <= copy <= 138 -> 0 <= len < 65536 -> 1 <= is_lenbits s <= 15 -> 0 < ctab6 v (is_lencode s) /\ ctab6 v (is_lencode s) + 4 < 2 ^ 63 ->
    RINV (cv_NI v) (cv_NO v) r -> LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd48))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ body_post v (mkW s c r) M (cb_fin s c r len copy) R' M' pc'.
  Proof.
    intros s c r R M len copy Hmode HK Hh0 Hnd Halen Hcopy Hlen Hlb HA RI HM HRC HX.
    destruct HK as ((HF & G9 & G11 & G12 & G13 & G15 & G14) & G16 & G22 & G18 & G24 & G17 & G6 & G5). open_fixc HF.
    pose proof G2 as P2. pose proof G27 as P27. pose proof G8 as P8. pose proof G9 as P9. pose proof G22 as P22. pose proof G18 as P18. pose proof G24 as P24.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. open_frame Mfr. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof HA as [HA0 HA1].
    pose proof (ones_range15 (is_lenbits s) Hlb) as Hones.
    unfold cb_fin.
    destruct (Z.ltb_spec (is_nlen s + is_ndist s) (is_have s + copy)) as [BAD'|OK].
    - (* [comment removed for export] *)
      arm_symexP (@nil (Z * expr)) ilCF 14%nat [false] [RVal (EVar 35%nat)] kpins kvb v r
        [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); len; copy] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd48))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTT1" G end.
      set (c' := icset_msg c MSG_invalid_bit_length_repeat) in *. set (s' := iset_mode s BAD) in *.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_20)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      assert (HM1 : LMEM v (mkW s c' r) M1) by (exact (LMEM_store_msg v C s c r M MSG_invalid_bit_length_repeat HM Hput)).
      assert (HM2 : LMEM v (mkW s' c' r) M2).
      { apply (LMEM_store_scalar v C s c' r _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_invalid_bit_length_repeat) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
      arm_disp C HM2 Hfr1 R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode s')). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms1|].
      cbn [body_post arm_post]. split; [| subst s'; reflexivity]. split; [subst s'; reflexivity|]. split; [| split; [subst s'; apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        * apply (LX_step0 v s c r s' c' r HX NH NB); subst s' c'; try reflexivity; [live_mode_tac | exact Xret | rewrite K11; unfold MSG_invalid_bit_length_repeat; lia | bk_side].
        * symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (13%bv : reg) as Q13. symex_reg HR1 (11%bv : reg) as Q11.
          unfold LREG_arm. split; [lfix_close2 Hfr2 Hfr1 HR1|]. split; [| intros _; exact G26'].
          unfold LVARS; cbn [w_r]. regs_via2 Hfr2 Hfr1; first [exact Q25 | match goal with |- ?G => idtac "T LV LEFT" G end].
      + cbn [w_r]. subst M2 M1.
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
    - (* [comment removed for export] *)
      rewrite abind_run. rewrite (lens_repeat_fill (Z.to_nat copy)) by lia. rewrite aret_eq.
      arm_symexP (@nil (Z * expr)) ilCF 8%nat [true; false] (@nil (option expr)) kpins kvb v r
        [is_have s; is_nlen s + is_ndist s; is_nlen s; is_lenbits s; Z.ones (is_lenbits s); ctab6 v (is_lencode s); len; copy] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd48))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTT2" G end.
      symex_reg HR1 (7%bv : reg) as Q7.
      destruct (cl_fill v C (Z.to_nat copy) s c r R1 M (is_have s) (is_have s + copy) len ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hlen Halen HM Hput
                  ltac:(rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2) ltac:(rewrite (Hfr1 (8%bv : reg) eq_refl); exact G27)
                  ltac:(rewrite (Hfr1 (16%bv : reg) eq_refl); exact G16) ltac:(rewrite (Hfr1 (5%bv : reg) eq_refl); rewrite G5; f_equal; lia) ltac:(rewrite (Hfr1 (6%bv : reg) eq_refl); exact G6) Q7)
        as (R2 & M2 & Hms2 & HM2 & Q16' & Hfr2 & MF2 & RC2).
      set (sL := iset_lens s (fillk (is_lens s) (is_have s) (Z.to_nat copy) len)) in *.
      clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W. open_lmem HM2. unfold mapped in *.
      assert (P16 : getr R2 16 = zw (is_have s + copy)) by exact Q16'.
      assert (P11 : getr R2 11 = zw (is_nlen s + is_ndist s)) by (rewrite (Hfr2 (11%bv : reg) eq_refl), (Hfr1 (11%bv : reg) eq_refl); exact G11).
      destruct (Z.ltb_spec (is_have s + copy) (is_nlen s + is_ndist s)) as [MORE|DONE].
      + arm_symexP (@nil (Z * expr)) ilCF 6%nat [true] (@nil (option expr))
          [(2, EVar 32%nat); (8, EVar 33%nat); (16, EVar 45%nat); (11, EVar 46%nat); (17, EAdd (EVar 43%nat) (EVar 44%nat)); (23, EVar 36%nat)]
          [(45%nat, 512); (46%nat, 2 ^ 32)] v r [is_have s + copy; is_nlen s + is_ndist s] NoVals F0
          (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd94))) M2 s6u_rom) R3 HR3 Hfr3 Hms3.
        all: try (lazymatch goal with |- getr _ ?n = zw _ => first [exact P16 | exact P11 | rewrite (Hfr2 n eq_refl), (Hfr1 n eq_refl); assumption] end).
        all: try arm_side.
        all: match goal with |- ?G => idtac "LEFTT3" G end.
        all: cycle 1.
        set (M3 := wbytes M2 (zw (cv_S v + 156)) (Z_to_le_bytes 4 (is_have s + copy))) in *.
        set (s3 := iset_have sL (is_have s + copy)) in *.
        assert (HM3 : LMEM v (mkW s3 c r) M3).
        { apply (LMEM_store_scalar v C sL c r _ M2 156 _ HM2); [lia | cbn; lia | exact Hput | | subst s3 sL; destruct s; reflexivity | subst s3 sL; destruct s; reflexivity | subst s3 sL; destruct s; reflexivity | subst s3 sL; destruct s; reflexivity].
          apply (is6_upd_have_h M2 (cv_S v) _ sL _ Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        exists R3, M3, (addr! (AddrU.f_inflate + 0xa0c)). split.
        { eapply msteps_trans; [| eapply msteps_trans; [exact Hms2 | subst M3; by_run Hms3]]. by_run Hms1. }
        cbn [body_post w_s w_r w_c]. split; [subst s3 sL; unfold foot_pc; destruct s; cbn in MORE |- *; replace (_ <? _) with true by (symmetry; apply Z.ltb_lt; exact MORE); reflexivity|].
        assert (HRC3 : RETC v (mkW s3 c r) M3).
        { subst M3. apply (RETC_other v C); [| clear - CS; lia | clear - CS; cbn; lia | unfold sep in CfS; clear - CfS CS; cbn; lia].
          apply (RETC_regs v (mkW s c r)); [exact (RC2 _ HRC) | reflexivity]. }
        assert (HX3 : LX v (mkW s3 c r)) by (apply (LX_step0 v s c r s3 c r HX NH NB); subst s3 sL; try (destruct s; reflexivity); [destruct s; cbn in Hmode |- *; rewrite Hmode; live_mode_tac | exact Xret | exact Xmsg | destruct s; cbn in Hmode |- *; bk_side]).
        split; [| split; [exact HM3 | split; [exact HRC3 | split; [exact HX3 | split; [subst s3 sL; destruct s; split; [reflexivity | split; reflexivity] |]]]]].
        * symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (31%bv : reg) as Q31.
          unfold WREG, BKc. subst s3 sL. cbn -[zw Z.add Z.mul Z.ones ctab6 getr cv_P0 cv_I0 cv_S cv_sp Z.sub Z.pow Z.opp].
          repeat match goal with |- _ /\ _ => split end;
            first [ exact Q25 | exact Q31
                  | lazymatch goal with |- LFIXc _ _ => unfold LFIXc, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
                        (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl), (Hfr2 n eq_refl), (Hfr1 n eq_refl); assumption end) end
                  | rewrite (Hfr3 (16%bv : reg) eq_refl); rewrite P16; destruct s; reflexivity
                  | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl), (Hfr2 n eq_refl), (Hfr1 n eq_refl); first [assumption | destruct s; assumption] end
                  | match goal with |- ?G => idtac "WREG LEFT" G end ].
        * subst M3. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M2); [exact MF2 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      + arm_symexP (@nil (Z * expr)) ilCF 6%nat [false] (@nil (option expr))
          [(2, EVar 32%nat); (8, EVar 33%nat); (16, EVar 45%nat); (11, EVar 46%nat); (17, EAdd (EVar 43%nat) (EVar 44%nat)); (23, EVar 36%nat)]
          [(45%nat, 512); (46%nat, 2 ^ 32)] v r [is_have s + copy; is_nlen s + is_ndist s] NoVals F0
          (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xd94))) M2 s6u_rom) R3 HR3 Hfr3 Hms3.
        all: try (lazymatch goal with |- getr _ ?n = zw _ => first [exact P16 | exact P11 | rewrite (Hfr2 n eq_refl), (Hfr1 n eq_refl); assumption] end).
        all: try arm_side.
        all: match goal with |- ?G => idtac "LEFTT4" G end.
        set (M3 := wbytes M2 (zw (cv_S v + 156)) (Z_to_le_bytes 4 (is_have s + copy))) in *.
        set (s3 := iset_have sL (is_have s + copy)) in *.
        assert (HM3 : LMEM v (mkW s3 c r) M3).
        { apply (LMEM_store_scalar v C sL c r _ M2 156 _ HM2); [lia | cbn; lia | exact Hput | | subst s3 sL; destruct s; reflexivity | subst s3 sL; destruct s; reflexivity | subst s3 sL; destruct s; reflexivity | subst s3 sL; destruct s; reflexivity].
          apply (is6_upd_have_h M2 (cv_S v) _ sL _ Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        exists R3, M3, (addr! (AddrU.f_inflate + 0xda4)). split.
        { eapply msteps_trans; [| eapply msteps_trans; [exact Hms2 | subst M3; by_run Hms3]]. by_run Hms1. }
        cbn [body_post w_s w_r w_c]. split; [subst s3 sL; unfold foot_pc; destruct s; cbn in DONE |- *; replace (_ <? _) with false by (symmetry; apply Z.ltb_ge; exact DONE); reflexivity|].
        assert (HRC3 : RETC v (mkW s3 c r) M3).
        { subst M3. apply (RETC_other v C); [| clear - CS; lia | clear - CS; cbn; lia | unfold sep in CfS; clear - CfS CS; cbn; lia].
          apply (RETC_regs v (mkW s c r)); [exact (RC2 _ HRC) | reflexivity]. }
        assert (HX3 : LX v (mkW s3 c r)) by (apply (LX_step0 v s c r s3 c r HX NH NB); subst s3 sL; try (destruct s; reflexivity); [destruct s; cbn in Hmode |- *; rewrite Hmode; live_mode_tac | exact Xret | exact Xmsg | destruct s; cbn in Hmode |- *; bk_side]).
        split; [| split; [exact HM3 | split; [exact HRC3 | split; [exact HX3 | split; [subst s3 sL; destruct s; split; [reflexivity | split; reflexivity] |]]]]].
        * symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (31%bv : reg) as Q31.
          unfold WREG, BKc. subst s3 sL. cbn -[zw Z.add Z.mul Z.ones ctab6 getr cv_P0 cv_I0 cv_S cv_sp Z.sub Z.pow Z.opp].
          repeat match goal with |- _ /\ _ => split end;
            first [ exact Q25 | exact Q31
                  | lazymatch goal with |- LFIXc _ _ => unfold LFIXc, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
                        (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl), (Hfr2 n eq_refl), (Hfr1 n eq_refl); assumption end) end
                  | rewrite (Hfr3 (16%bv : reg) eq_refl); rewrite P16; destruct s; reflexivity
                  | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl), (Hfr2 n eq_refl), (Hfr1 n eq_refl); first [assumption | destruct s; assumption] end
                  | match goal with |- ?G => idtac "WREG LEFT" G end ].
        * subst M3. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M2); [exact MF2 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
End Tail.
End FXG.
End InflA_Codelens3.
Export InflA_Codelens3.


