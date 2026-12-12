(* reloc14 4b9b9401ac22fb796790602cb6d83a56 *)
(* mmap-port            (C5p,           close-out staffing;        's census row C5p): inflateInit_ at zlib's own hooks
   on the PLAIN image, for uncompress2 (ZcHkStmtIP.inflateInit__zcP, INFINIT_ZC on P, with C5's two fixes: the premise
   prelro_cells0 and the post's stream with data_type = ZcU2DtU.dt_of junk2). The P twin of unit-d's                
   (envZC2 19603967), first cut by                   , walk segments from mmap-port's DP/Zi/ZiInitP (P's inflateInit_
   tests its arguments before it carves the frame and has no UBSan checks). The install branch is at +0xc4 as on U
   (inflateInit_+0x0: zcalloc / zcfree from .got         /        , opaque = 0); zcalloc is DP/Zc/ZcHookZaP's. NEW.
                    , zlib 1.4 (re-read against the plain 1.4 image, AddrP.f_inflateInit_ = longest_match+0x144;               
   P inflateInit_): DU/Zi/ZiInitZcU's 1.4 text under the twins' name map, with the plain build's own walk as in
   DP/Zi/ZiInitP: the install branch (+ 0xe4 / + 0xfc) takes zcalloc / zcfree by `auipc ; add` (no .got read: the
   premise prelro_cells0 is not used) and comes BEFORE the frame; zcalloc's ra is + 0x60; the memset zeroes
   [S + 8, S + 7176) only, the strm cell comes from the grant's first 8 bytes; `jal inflateReset` returns to + 0xc4
   and its inflateResetKeep part stores strm->data_type = 0, so the post is s4's 1.4 wording
   `srep_inf_h HK_ZC .. pv (zr_strm zr) ist` (DP/Zc/ZcHkStmtIP 36935e2d). *)
(*                      (      G10, r2): decimal addresses: 19 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 10 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols), 9 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z). *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP ZRepP RMalloc_ifaceP RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import HookRawP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP ZiStmtDP ZiStmt2DP.   (*      HookP ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiInitCellP H_reset2P H_ir2RunP H_uwrunP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiResetP ZiUpdP ZiInitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zc Require ZcHookZaP ZcHkStmtIP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcU2DtU.   (* dt_of, machine free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeqApi.   (* zs_with_dt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInitZcP () := KReplay.lz_vm "#%l9I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!v7W4!v4$P!v4%!s,%00I47Corelib4Init9Datatypes4list!vT`<!s,%Blocks5block!t<,7Numbers7BinNums1Z!tZ>6option00I45stdpp9bitvector;definitions2bv00K!t1=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1C:!xAVD17b2DP=R!w2%_iface5RHEAPC!vl;3app!t;\!|l'7LibRepP7lbl_relC!}`e8d_!y;$s!sr_5VmRep>!v+$inj_cells!vy_5DPImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!vOW3Lib4Step8rw!vDe:!z?&Rep6RERRNOK!#3_@2I!u&Z5Cells4cell00K!skf2!txB!}O`;!v6&Tree8rauxv_ok!wu[3Mem7mem_invC;!tc]3Tr28ArmStmtP=prelro!xq%0!ti[5Frame3stkC!#7I?;bv_unsignedC56Stdlib6ZArith6BinInt1Z2le!tV[8RunConst4ATOP!t0<3addC<!v`a2Sp8ZiStmtDP:ZI_STACK_!tB>pow!#:;=Z02!#;F15Logic2eq00!s{<6modulo!s~@1!wYA7Z_to_bv!~]j4RATP!x,[2FP4frm0!v$83and!#?wX!#9_19d_sched32!zA>t!t7i!#=,$n!z'o8ZI_TICKS!vD,5Lists7ListDef6Forall!vJh5d_cfg!so_7Arm!sw$ids_ok!#7Yf1!skg5!#8F;3nat!#8e=!sE$1!}c9or0!z{92ex00C4!z,&!wv%4List2In!#H2j8blk_addr!z+o;ZSTRM_SIZE'!twpsize!x6g4!tdW!#Lz%relim7zlength!#5WV6Common3Dsl8DslBytes4byte!ssf!#3I$sched_extI!zN@0!#Ie;6!uT&!sF13Nat3subC!#3J93map!vw\5Monad5implM!#Po<prod00I!vGV8Zlib!x0$zmodel<Inflate!vP$=i!s3%_!#UN%!t/g6ZIface4ZRet!#6U`7ZHooksD6zliftD!|`^!#W;':raw_m!s:$!sug8raw_free!u]hreq_zc!sqg2G!x9o6zhooks!#Y@X!x;5ghost00C!tof7!{3&>!{-&Init2_mC!|6s7ivar_16K!vsm5ZCall!#MHX!wn<strm0!utt9DEF_WBITSI!#Zg9?!s<2>Riscv!sE+=machin!#3m+!#HQ<N0!#Mn[6M!t|$2MS!sh[!#NX%mkR!w\n5zr_rc!uKb6ret_pc!#BF;!#a+&2!t6[8PropExec7seg_rom!#G6e:s!#IJ+!ste9s!#^2'!#=t;fst!#Km;4of_NI!#E+55NoDup!#gN]5Stdio9stdout_!#g0Z!#hA-5ps_so!#W^^2Sp7PSpPres5rpres!ss`Zc:ZcHkStmtIP5ziicX!z#[3Mem5wr_a!wp=3o!#eKX!#?p;_OK!xg+7Sorting;Permutation!s2/!#@AaLibInvD8inf_blk!w=bi6ZiRepP:srep_inf_h!#d9_ZRepP5HK_ZC!#iLk4bma!wuo7zr_str!#=[vs_headC!#Y#7not!#OqnCP_ZLIB_VERSION_STR'!t-f9!t-%2DP>P_INFLATEINIT_!#8F[!#a;&7ATOP_!#^]-!#TZ1!#fZ_>!#q'/PGRHEAP!#7u$_range_proof!t1_!#r60<r!t'-!#VJ'9micromega;ZifyClasses7rew_iff!#ap<of_n!#4_>max!sC=sub!tOB5mkrel!zV87iff_sym!t,34Znat5Nat2Z7inj_iff!x$9eq01!tMB6mkapp!#`o+5!t0$8PeanoNa!#R]+!tQ=;inj_sub_!v#6!sM-9is_nonneg!vL<8max_spec!u&69SatDivModCZ_mod!sr&!syC>pow_po!tI'!#\a74True!#gb=:pow!t6C7div_mo!#kr<3mul!sC=div!sC<=mod!u9$bound!sMAneg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vS=1!#4%Z9LiaTuning9zify_doneI!xd5:ZM!zs,!uf$!t2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sRN3!tOK4!sO67EnvRing3Pol01!#oO?!t6L5!sOK7!sO66VarMap1t!t>8!sD,1!sD@2I!sD?!xv75Tauto8GFormula08I!u;C7!sQ'0C!su;5eKind!#`2<uni!t\?4kind!u`8!t|37!sJF4K!uHL1!y@>5PExpr!sI8!st13Op2!yi/!us8!t8F2!sIE3!sIE5!v@F6!uJI3!sMI!t@G5!yQ<8B!sJ&!sH6!~h-CZ!sT$Checker_sou!z-?bool!$7&-!sF81!t@A=!t@0!sR6!|v&4f!{a5!#8S$5False!tV4!#Df+!x`F!{WG3!#M`a9ZiInitZcP8zc_split!sxb;!sx%CellP2sl!#\c[Cells8cells_at!sma:!sm%size!t^hwf!#U>^8byte!uKe;!tZ%!ss$!#FIA;!#IA%_rev!sQB9and_morph!#HG78!sl%f!#He9and_in!#PZ86or_ind!{x83and01!z8b>ZiCopyWalkPLem4hide!#cz`:munch!uf$!#3W<prod!#Cu\!t7%5!t7$!t{bwmono!wc%!t[a!so$!wSq;implM_getD'!#q:f4Prog1M!#],`8DslMonad2MD!#]u_!#q{&h!s,$K!sqg!#rn%1!#scf3zev!vHj5bind!vKh7replayD!$-P63rev!wWhzg_log!upcPrimD6modify!uqhzg_tick!tfh3ret!xIh4unrD!~Tq=!~T%prefix'!#sDnsbindC!#3Oj3blk!#yho!$&%$!#f%rDSIZEOF_!$,u/!u-n2SM!$%Vm5!#|f$!$$`o!$0h&Reset2!#}itiset_mode!t%t;!t%$window!t't?!t'-_!{2j!t/0<is_of_oracl!v:u6iv_lay!{0n8arr_mak!tzu4HEAD!txn:zs_!z3$sg!uvoMSG_NULL!szn7zc!#t0$!#G0;negb!#fH<eqb!#8Pnzfre!#5Sn4sret!topret0!$,qC!$4Xn;Z_MEM_ERROR!#IyZ4Step<evt_step_genK!$ihC!$U5AD!$U5%_obligation_1K!$i3?5Instr5instr08!sRHaluop0!s~B!$j3&4tree02!sSO1C!$7LX:fetch_word!#]'A2!t0Z8is_ecallI!vrM0!$mSADecodeC:d!s-$_any!#Ue8eq_ind_r!z,[!$5w'6v_addi!teA3Sem2w0!z,A9bv_!$`m$!$<FY>!$<F&result00K!sni!|5B6b!uy$!}o`D!$c`&_!}&'add!vrE5alu64!$sVH4sext!x]d8alu!x_%!sp[StepFast;sf_!#4]&!#3[M5!sRG;branch_cond!~_=!v>16bv_eqb!uNd8sf_cong1!spd<sf_!u?&p!$Ah[4Exec3evt!~f89False_i!#|t=6eqb_eq!#~f<eqb_neq!to[!$CY&w0_lit!wElT!y>T2!v@85proj!#n5+4Bool!s'$=negb_true_iff!sG6>!sG$f!w#%ff!{JN6!sRHmsize!{DK9bvmap_se!w$\3Mem3zxbI!#4DC4core00!$M4Zaccess_report!#;7<!smCov_read!#k-$K!tZh!#@3A!ur,!w[J4zext!#9S@:bv_extract!$%7=N!#@tL6BvBase@le!v8%_to_word!w,[memory_!vG%!skZ@!$;:$meets_vvar!#=Oi3!snj!$PU[5Image>!${j&_image!ssa:ro!x#&b!#?X_8!tc'!t]\Cells6c!#tv$!#3[]Azext!{K'!uR$!uO`@!w4+!~]$!#wTb7cell!sld5c!#zb^3Mem2wa!#;b[!#CC&9b_addsext!$V2<s!#xT:!#JP$!tR[7ZBridgeBinr64!%'O'!#>1^!sy'6zr_lit!#;zM4!#?Lc?sf_install_load!swhload8_direc!#A>d=sf_addr_ztobv!#Ok;trans!t;d6!t;$!#Fpd7s!$$3$!#AbM7!#9jY<write_to_mem!#<'Q=Z_to_!#<0&!uld@!yc-store!sxdAsf!sp%!ye'0!#6Q_>!%=>&!$Gp%!sr_D!%9<%!tn%_!#95`!sx$A!tl+!sy%!%;+\!uc2!y8$!#8F`8cell_up!vR\3TacA!uN%lb_of!wHa!st-u!st-!#8>:!$So5!#O]'9add_assoc!t[_5dfact!$4IA3inj!sI68ZifyInst7Inj_Z_Z!$VUDapp!$USBeq_if!$85_3le8!sf_:!%&T$_!sm_Tac?!|o&tx_introK!sr^4ib!#Y?$!$8J6f_equal!xu`ib!%Es^Tac9!ud+!sl_@!~Z+frame_h!ss_B!ss2!#@y]3Tac6wds_okI!w,_wdesc!%L&\!sj-1!uA_>!$<M$!#<p$w!#4|[!$:T$;!$;E$!#7S_3Tac;stk!ta&!xe\!$y,+v_auipc!#_<<shift!|C\4StepF!#g[6_r!#k+Dconca!#g2d7b!u[%!#C4M!#p9[!#=q'3!uS%7tactics<!#4+%_help!vl`=wa_of!vi'!sq`D!#?x3!#PO]!#IH/!sv%goa!#GIN3!tId7sf_btg!$rq_!$Q'/6!s-%9init_zc_A!$|~l@!%4k,__zcP".
(* LIA_LEAK: InflateIeqApi's kits set zify's division flag to false for every loader; back to the default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
(*                          speed (proof only; FOR G10, author          ),      step 1 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** an 8-byte relro datum, untouched since the image (            's ZdInitLibU.ro_C8_pristine / _pristine') *)
Lemma zc_bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in E; try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply bv_eq; exact E1| exact (IH _ E2)].
Qed.

Lemma zc_ro_C8 : forall (m : mem) a v, DP.Tr2.ArmStmtP.prelro_cells0 m ->
  option_map (map bv_unsigned) (image_bytes psegs a 8) = Some (map bv_unsigned (le8 v)) ->
  DP.RDriver_iface.PRELRO_LO <= a -> a + 8 <= DP.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. destruct (image_bytes psegs a 8) as [bs|] eqn:E; cbn in I; [|discriminate I].
  injection I as I. assert (E' : image_bytes psegs a 8 = Some (le8 v)) by (rewrite E; f_equal; apply zc_bytes_eq_unsigned; exact I).
  pose proof (P_zmisc.ro_CB_pristine m a 8 (le8 v) U E' L H) as (_ & B).
  split; [cbn; tauto|]. cbn [cells_bytes cbytes] in B |- *. exact B.
Qed.

(** two C4 cells with the same low 32 bits are the same cell *)
Lemma zc_C4_eqm : forall (m : mem) A (w w' : word), bv_unsigned w mod 2^32 = bv_unsigned w' mod 2^32 ->
  rw_cells psegs m A [C4 w] -> rw_cells psegs m A [C4 w'].
Proof.
  intros m A w w' E H. eapply rw_cells_recast; [exact H| cbn; tauto| |reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le4.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned w) 32) by (cbn; lia).
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned w') 32) by (cbn; lia). rewrite E. reflexivity.
Qed.

(** ** the z_stream as uncompress2 leaves it, field by field: the junk fields as cells of unknown value *)
Lemma zc_split : forall (m : mem) pv nin (j1 j2 : list byte),
  rw_cells psegs m pv [C8 nin; C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j2] ->
  rw_cells psegs m pv [C8 nin] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 12) [CB 4 (ZiInitCellP.sl j1 0 4)] /\ (exists v, rw_cells psegs m (pv + 16) [C8 v])
  /\ (exists v, rw_cells psegs m (pv + 24) [C8 v]) /\ (exists v, rw_cells psegs m (pv + 32) [C4 v])
  /\ rw_cells psegs m (pv + 36) [CB 4 (ZiInitCellP.sl j1 24 4)] /\ (exists v, rw_cells psegs m (pv + 40) [C8 v])
  /\ (exists v, rw_cells psegs m (pv + 48) [C8 v]) /\ (exists v, rw_cells psegs m (pv + 56) [C8 v])
  /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [CB 4 (ZiInitCellP.sl j2 0 4)]
  /\ rw_cells psegs m (pv + 92) [CB 4 (ZiInitCellP.sl j2 4 4)] /\ (exists v, rw_cells psegs m (pv + 96) [C8 v])
  /\ (exists v, rw_cells psegs m (pv + 104) [C8 v]).
Proof.
  intros m pv nin j1 j2 H.
  rewrite !rw_cells_cons2 in H. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  destruct H as (H0 & H8 & HJ1 & HZA & HZF & HOP & HJ2).
  repeat match goal with
  | H : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
  end.
  repeat match goal with
  | H : rw_cells _ _ (?a + ?x + ?y) _ |- _ =>
      is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) in H by lia
  end.
  assert (L1 : length j1 = 52%nat) by (destruct HJ1 as [[[W _] _] _]; exact W).
  assert (L2 : length j2 = 24%nat) by (destruct HJ2 as [[[W _] _] _]; exact W).
  rewrite <- L1 in HJ1. rewrite <- L2 in HJ2.
  Local Ltac pc H L b o n NM :=
    let P := fresh "P" in
    pose proof (ZiInitP.piece_cb _ _ b o n H ltac:(rewrite L; apply Nat.leb_le; vm_compute; reflexivity)) as P;
    let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P;
    rewrite <- Z.add_assoc in P; let s := eval vm_compute in (12 + z) in try change (12 + z) with s in P;
    let s2 := eval vm_compute in (88 + z) in try change (88 + z) with s2 in P; rename P into NM.
  pc HJ1 L1 j1 0%nat 4%nat C12. pc HJ1 L1 j1 4%nat 8%nat C16. pc HJ1 L1 j1 12%nat 8%nat C24.
  pc HJ1 L1 j1 20%nat 4%nat C32. pc HJ1 L1 j1 24%nat 4%nat C36. pc HJ1 L1 j1 28%nat 8%nat C40.
  pc HJ1 L1 j1 36%nat 8%nat C48. pc HJ1 L1 j1 44%nat 8%nat C56.
  pc HJ2 L2 j2 0%nat 4%nat C88. pc HJ2 L2 j2 4%nat 4%nat C92. pc HJ2 L2 j2 8%nat 8%nat C96. pc HJ2 L2 j2 16%nat 8%nat C104.
  split; [exact H0|]. split; [exact H8|]. split; [exact C12|].
  split; [exact (ZiInitP.cells8_c8 _ _ _ C16 eq_refl)|]. split; [exact (ZiInitP.cells8_c8 _ _ _ C24 eq_refl)|].
  split; [exact (ZiInitP.cells4_c4 _ _ _ C32 eq_refl)|]. split; [exact C36|].
  split; [exact (ZiInitP.cells8_c8 _ _ _ C40 eq_refl)|]. split; [exact (ZiInitP.cells8_c8 _ _ _ C48 eq_refl)|].
  split; [exact (ZiInitP.cells8_c8 _ _ _ C56 eq_refl)|].
  split; [exact HZA|]. split; [exact HZF|]. split; [exact HOP|].
  split; [exact C88|]. split; [exact C92|].
  split; [exact (ZiInitP.cells8_c8 _ _ _ C96 eq_refl)| exact (ZiInitP.cells8_c8 _ _ _ C104 eq_refl)].
Qed.

(** the data_type cell, in the form the post's stream states it *)
Lemma dt_cell : forall (m : mem) A (j2 : list byte),
  rw_cells psegs m A [CB 4 (ZiInitCellP.sl j2 0 4)] -> rw_cells psegs m A [C4 (Z_to_bv 64 (ZcU2DtU.dt_of j2))].
Proof.
  intros m A j2 H. pose proof (ZiInitP.cells4_val _ _ _ H eq_refl) as C.
  eapply zc_C4_eqm; [| exact C].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold ZcU2DtU.dt_of, ZiInitCellP.sl. rewrite skipn_O.
  generalize (bytes_le_to_Z (firstn 4 j2)). intros x.
  rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

(** a branch on two literals (            's ZdInitRawU.blit) *)
Ltac blit := lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv_concl_iota
  end.

Section InitZc.
  Context {rc : runConstT}.

  (** a z_stream cell across a hook call: the z_stream is a client block (or in the caller's frame), off zcalloc's tick *)
  Ltac zplc PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| lia]
    | left; cbn [fst snd]; simpl_sizes; lia ].
  Ltac zs_over_zc C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| zplc PLC
                                                    | simpl_sizes; intros a Ha HX; unfold ZcHookZaP.zc_X, PAEF_BLOCK in HX; lia].
  Hypothesis ZAD : ZcHookZaP.zc_zalloc_denied.
  Hypothesis ZAG : ZcHookZaP.zc_zalloc_granted.

  (*               speed (    (3) split): these three moved here from inside init__zcP's proof, since the split's
     lemmas on both sides of the + 0x7c cut use them *)
  Local Ltac zto1 C MU WM := eapply rw_cells_transport; [exact C| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia].
  Local Ltac tr5z C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
    cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
  Local Ltac tr7z C MU7 WM7 ARB := eapply rw_cells_transport; [exact C| exact MU7| exact WM7|
    unfold H_reset2P.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
  (*                          speed (    (3), proof only; FOR G10, author          ): init__zcP's walk split. This
     lemma is the granted branch from the inflateReset run (H_ir2RunP.ir_run_keep) to its end: the post, verbatim; its premises are the context entries that part names, in context order, under
     their context names (generated with             's                         from a Show dump; image addresses
     by AddrP / addr! names) *)
  Lemma init_zc_gr3 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (m1 : mem)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : hide ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (PVAB : pv + 112 <= ab)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (PVB2 : hide (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : hide (length junk2 = 24%nat))
      (K0 : rw_cells psegs m pv [C8 nin])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (ZiInitCellP.sl junk1 0 4)])
      (K24 : rw_cells psegs m (pv + 24) [C8 v24])
      (K32 : rw_cells psegs m (pv + 32) [C4 v32])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (ZiInitCellP.sl junk1 24 4)])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (ZiInitCellP.sl junk2 4 4)])
      (K104 : rw_cells psegs m (pv + 104) [C8 v104])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegs m m1)
      (ZOP : rw_cells psegs m1 (pv + 80) [C8 z64])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (ist1 : inflate_state := ZiInitP.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d)))
      (q1 : bptr)
      (pst3 : PState)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (S : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, S, req_zc 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (body1 : list byte)
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) ZcHookZaP.zc_X m1 m3)
      (EQ : req_zc 1 7176 = 7176)
      (RA1 : 0 < S)
      (RA2 : S mod 16 = 0)
      (RA3 : 0 <= 7176)
      (RA4 : S + 7176 <= ATOP)
      (RA5 : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ 0 < S /\ S + 7176 <= ATOP /\ (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_zcalloc)])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_zcfree)])
      (BODYh : hide (rw_cells psegs m3 S [CB 7176%nat body1]))
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (m6 : mem)
      (MI5 : mem_inv psegs m6)
      (FR5 : rw_cells psegs m6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs m6 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegs m6 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_zcalloc)])
      (ZZF5 : rw_cells psegs m6 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_zcfree)])
      (Z16m : rw_cells psegs m6 (pv + 16) [C8 v16])
      (Z40m : rw_cells psegs m6 (pv + 40) [C8 v40])
      (Z48m : rw_cells psegs m6 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegs m6 (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)])
      (Z96m : rw_cells psegs m6 (pv + 96) [C8 v96])
      (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5))
      (WM5h : hide (wmono psegs m3 m5))
      (ZBh : hide (rw_cells psegs m5 (S + 8) [CB 7168%nat (ZiInitP.zb 7168%nat)]))
      (Q12 : rw_cells psegs m6 (S + 12) [C4 z64])
      (Q24 : rw_cells psegs m6 (S + 24) [C8 z64])
      (Q32 : rw_cells psegs m6 (S + 32) [C4 z64])
      (Q48 : rw_cells psegs m6 (S + 48) [C8 z64])
      (Q56 : rw_cells psegs m6 (S + 56) [C8 z64])
      (Q72 : rw_cells psegs m6 (S + 72) [C8 z64])
      (Q80 : rw_cells psegs m6 (S + 80) [C4 z64])
      (C88 : rw_cells psegs m6 (S + 88) [C8 z64])
      (Q96 : rw_cells psegs m6 (S + 96) [C8 z64])
      (Q104 : rw_cells psegs m6 (S + 104) [C4 z64])
      (Q120 : rw_cells psegs m6 (S + 120) [C8 z64])
      (Q128 : rw_cells psegs m6 (S + 128) [C8 z64])
      (Q160 : rw_cells psegs m6 (S + 160) [C8 z64])
      (Q7160 : rw_cells psegs m6 (S + 7160) [C8 z64])
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); ( S + 16, S + 24); (S + 64, S + 72)] m5 m6)
      (WM6 : wmono psegs m5 m6)
      (C0 : rw_cells psegs m6 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegs m6 (S + 8) [C4 (Z_to_bv 64 16180)])
      (Z56m : rw_cells psegs m6 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C16a : rw_cells psegs m6 (S + 16) [C4 (Z_to_bv 64 5)])
      (C16b : rw_cells psegs m6 (S + 20) [C4 (Z_to_bv 64 5)])
      (C64a : rw_cells psegs m6 (S + 64) [C4 (Z_to_bv 64 15)])
      (C64b : rw_cells psegs m6 (S + 68) [C4 (Z_to_bv 64 15)]),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_zc 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_zc 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIP.ziicX pv) m m' /\ wr_at psegs m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some a5m) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0xc4)))) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3m) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 64424509455)) (TNode TEmpty (Some t3m) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4m) (TNode TEmpty (Some t5m) TEmpty))))) FR' (Z_to_bv 64 AddrP.f_inflateReset) fc' None m6 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v96 v104 LJ2 K0 K8 K12 K24 K32 K36 K92 K104 MU WM ZOP USP GB1 ist1 q1 pst3 FR' fc' m3 errv3 S FRM3 HP3 SO3 body1 AEF3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 BODYh t0m t1m t2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h ZBh Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 MU6 WM6 C0 CM Z56m C16a C16b C64a C64b.
      (* inflateReset:        's run re-cut on the 1.4 code (H_ir2RunP.ir_run_keep): reqbits = wbits, nothing freed *)
      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      eapply (H_ir2RunP.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL; lia) ltac:(clear - RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := 15) (wbits := 15) (rqw := 5) (za := (symaddr ((SymR2P.s_zcalloc + 0x0)%Z))) (zf := (symaddr ((SymR2P.s_zcfree + 0x0)%Z))) (mode := 16180) (p96 := v96).
      + unfold H_reset2P.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact C16b.
      + exact C64a.
      + exact C64b.
      + exact C88.
      + lia.
      + lia.
      + lia.
      + lia.
      + intros (NE & _). apply NE. reflexivity.
      + exists (Z_to_bv 64 5). exact C16a.
      + unfold H_ir2RunP.ir_old.
        split.
        { apply (ZiInitP.cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [exact (ZiInitP.cells4_c4 _ _ _ Z88m eq_refl)| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR7 : rw_cells psegs m7 A cs) by tr7z FR5 MU7 WM7 ARB end.
        apply implM_prefix'.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0xc4)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0xc4)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* + 0xc4: beqz a0 (taken, to + 0x138) ; li a3,0 ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a3 ; ret *)
        match type of PVB with ?T => change (hide T) in PVB end. match type of RA5 with ?T => change (hide T) in RA5 end. unfold hide in PVB2.   (*            PVB2 for PVB in the run *)
        zstep. bt B9. zstep. zstep. zstep. zstep. zstep. release_frame FR7 ST7 (bv_unsigned sp). zstep. zstep. zstep.
        unfold hide in PVB, RA5. match type of PVB2 with ?T => change (hide T) in PVB2 end.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        (* ---- the post ---- *)
        unfold hide in ZBh, ERR3h, MU5h, WM5h, BODYh. unfold RERRNO in ERR3h.
        assert (EI : ist1 = ZiInitP.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) by reflexivity.
        set (L1 := (q1, S, req_zc 1 7176) : block).
        destruct NEW7 as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                          & P16 & P40 & P48 & P88 & P96).
        (* the three steps since the hook (the memset, the init stores, inflateReset) as ONE write set *)
        assert (MU37 : munch [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                              (pv + 96, pv + 104); (S, S + 7176)] m3 m7).
        { eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
          eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU6]; intros x H; cbn [outside] in H |- *; lia|].
          eapply H_ir2RunP.munch_sub; [| exact MU7]. intros x H. unfold H_reset2P.ir_body_W. cbn [outside] in H |- *. lia. }
        assert (WM37 : wmono psegs m3 m7) by (eapply wmono_trans; [exact WM5h| eapply wmono_trans; [exact WM6| exact WM7]]).
        (* the write set lies in the grown heap's client blocks (or the frame below sp) *)
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL))
                         [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                          (pv + 96, pv + 104); (S, S + 7176)]).
        { constructor; [left; cbn [fst]; clear - ATL LOSP; lia|].
          do 4 (constructor; [zplc PLC|]).
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1; rewrite EQ; cbn [blk_addr blk_size fst snd]; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr5z ERR3h MU37 WM37 ARB).
        assert (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 (dd_tick d)).
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E5)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [tr5z E1 MU37 WM37 ARB|]. split; [tr5z E2 MU37 WM37 ARB|]. split; [tr5z E3 MU37 WM37 ARB|].
          exists rst. split; [exact RL3|].
          (*               speed, as          's ZiInitP: the CB 4096's size by change (tr5z's simpl_sizes ran cbn over
             the unary 4096: 14.6 s) *)
          eapply rw_cells_transport; [exact E5| exact MU37| exact WM37|].
          match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096%Z end.
          cbn [disjoint_from]. clear - ARB. unfold hide in ARB. lia. }
        (* the client addresses the run keeps: off the z_stream, the fresh block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ZcHkStmtIP.ziicX pv a ->
                        ~ (pv + 12 <= a < pv + 112) /\ ~ (S <= a < S + 7176) /\ ~ (bv_unsigned sp - 80 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 S (req_zc 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            rewrite EQ in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIP.ziicX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3. repeat split; try exact I; lia. }
        (* the z_stream's cells at m7 *)
        assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]).
        { assert (C : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_zc ZOP RP3 PLC. tr5z C MU37 WM37 ARB. }
        Local Ltac zs_m7z K m1 m3 MU WM RP3 PLC MU37 WM37 ARB :=
          match type of K with rw_cells _ _ ?A ?cs =>
            let C := fresh "C" in let C' := fresh "C" in
            assert (C : rw_cells psegs m1 A cs) by zto1 K MU WM;
            assert (C' : rw_cells psegs m3 A cs) by zs_over_zc C RP3 PLC;
            tr5z C' MU37 WM37 ARB
          end.
        assert (Y0 : rw_cells psegs m7 pv [C8 nin]) by zs_m7z K0 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y8 : rw_cells psegs m7 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m7z K8 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y24 : rw_cells psegs m7 (pv + 24) [C8 v24]) by zs_m7z K24 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y32 : rw_cells psegs m7 (pv + 32) [C4 v32]) by zs_m7z K32 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y104 : rw_cells psegs m7 (pv + 104) [C8 v104]) by zs_m7z K104 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y56 : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7z Z56m MU7 WM7 ARB.
        assert (Y64 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcalloc + 0x0)%Z)))]) by tr5z ZZA3 MU37 WM37 ARB.
        assert (Y72 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcfree + 0x0)%Z)))]) by tr5z ZZF3 MU37 WM37 ARB.
        (* the z_stream's 112 bytes are writable at m7, piece by piece *)
        assert (WZ7 : wr_at psegs m7 pv 112).
        { assert (Y12 : rw_cells psegs m7 (pv + 12) [CB 4 (ZiInitCellP.sl junk1 0 4)]) by zs_m7z K12 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y36 : rw_cells psegs m7 (pv + 36) [CB 4 (ZiInitCellP.sl junk1 24 4)]) by zs_m7z K36 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y92 : rw_cells psegs m7 (pv + 92) [CB 4 (ZiInitCellP.sl junk2 4 4)]) by zs_m7z K92 m1 m3 MU WM RP3 PLC MU37 WM37 ARB.
          apply ZiRepP.wr_at_strm_parts;
            [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
            | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
            | exact (proj2 OPQ7)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
        (* the state struct at m7: the init stores' cells, inflateReset's, and the memset's zeros elsewhere *)
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m7 (wa x) = m5 (wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx RA1 RA4 AH; lia).
          transitivity (m6 (wa x)).
          - apply MU7. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2P.ir_body_W. cbn [outside].
            clear - Hx PVS RA4 ATL LOSP. repeat split; try exact I; lia.
          - apply MU6. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
            clear - Hx PVS. repeat split; try exact I; lia. }
        assert (C0' : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)]) by tr7z C0 MU7 WM7 ARB.
        assert (N20 : rw_cells psegs m7 (S + 20) [C4 (Z_to_bv 64 5)]) by tr7z C16b MU7 WM7 ARB.
        assert (N64 : rw_cells psegs m7 (S + 64) [C4 (Z_to_bv 64 15)]) by tr7z C64a MU7 WM7 ARB.
        destruct (ZiInitP.init_rep m5 m7 S pv (Z.to_N (d_alloc_n d)) ZBh AG
                    ltac:(clear - RA1; lia) ltac:(clear - RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                    C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
        assert (WA5 : wr_at psegs m5 S 7176).
        { (* the plain memset leaves the first 8 bytes: the whole block is writable since the grant *)
          eapply wr_at_transport; [| exact WM5h].
          eapply rw_cells_wr_at; [exact BODYh|]. change (Z.of_nat (cells_size [CB 7176 body1])) with 7176. lia. }
        (* the post, conjunct by conjunct *)
        do 16 eexists. exists m7, errv3, [(Z.to_N (d_alloc_n d), (q1, req_zc 1 SIZEOF_inflate_state))], [L1].
        split; [reflexivity|]. split; [exact FRM3|].
        split; [rewrite d_alloc_n_sd; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZiStmtDP.ZI_TICKS; clear - AN0 AN1; lia|].
        split.
        { intros b0 Hb. cbn [map fst In] in Hb. destruct Hb as [<-|[]]. rewrite d_alloc_n_sd. cbn [zg_tick].
          rewrite m32_small by (clear - AN0 AN1; lia). rewrite Z2N.id by (clear - AN0; lia). clear - AN0 AN1. lia. }
        split; [cbn [map fst]; constructor; [intros []| constructor]|].
        split; [unfold L1; cbn; repeat split|].
        split; [eapply DP.RMalloc_iface.RHEAP_perm; [exact HP7| cbn [app]; apply Permutation.Permutation_middle]|].
        split; [exact SO3|].
        split; [unfold dd_tick in AEF7; exact AEF7|].
        split; [exact MI7|]. split; [exact ST7|]. split; [exact ERR7|]. split; [exact AUX7|].
        split.
        { eapply rpres_trans; [eapply rpres_trans|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|].
            constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIP.ziicX, ZiStmtDP.ZSTRM_SIZE'; left; clear - Ha; lia|].
            constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIP.ziicX, ZiStmtDP.ZSTRM_SIZE'; left; clear - Ha; lia|].
            constructor.
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7. }
        split; [exact WZ7|].
        cbn [zr_rc zr_strm zret0].
        split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
        rewrite EI.
        split; [unfold inf_blks; rewrite ZiInitP.init_st_self, ZiInitP.init_st_wblk; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
        split; [| apply ZiInitP.init_st_head].
        unfold ZiRepP.srep_inf_h, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x_hz.
        cbn [ZRepP.hk_za ZRepP.hk_zf ZRepP.hk_hdr ZRepP.HK_ZC].
        (* the twin is the model's own state: zlib 1.4 zeroes the grant, so neither reads its bytes *)
        exists (ZiInitP.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))). split; [split; [apply ZiInitP.seq_init| reflexivity]|].
        exists S, 0, 0. unfold ZiRepP.srep_inf_at_hz.
        split.
        { unfold ZRepP.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ7|].
          (* zlib 1.4: inflateResetKeep stores data_type := 0 (P88), so the post's stream is the model's own *)
          split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [exact P96|].
          split; [exists 0; split; [reflexivity| exact P48]|].
          split; [exists nin, (Z_to_bv 64 0), v24, v32, v104;
                  split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
          clear - PV0 PV8 PVB AH. repeat match goal with |- _ /\ _ => split end; lia. }
        split; [rewrite ZiInitP.init_st_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [exact IS3|].
        split.
        { unfold ZiRepP.isk_blocks_hz. rewrite ZiInitP.init_st_self, ZiInitP.init_st_wblk. split; [| exact eq_refl].
          unfold ZRepP.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
          unfold L1, ZiRepP.IS_SIZE, ISLayout.isl_SIZE. rewrite EQ. cbn [blk_addr blk_size fst snd]. clear - RA1. lia. }
        split.
        { unfold ZiRepP.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ7]].
          unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE.
          eapply wr_at_transport; [eapply wr_at_transport; [exact WA5| exact WM6]| exact WM7]. }
        split; [unfold ZiRepP.isk_apart, ZiRepP.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
        unfold ZiRepP.isk_inv, ZiRepP.IS_SIZE, ISLayout.isl_SIZE. rewrite ZiInitP.init_st_wblk, ZiInitP.init_st_wsize.
        split; [clear - RA2; lia|].
        split; [clear - RA1 RA5; lia|].
        split; [clear - RA4 AH; lia|].
        split; [split; intros _; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [left; reflexivity|].
        split; intros H; exfalso; apply H; reflexivity.
  Qed.

  (*                          speed (    (3), proof only; FOR G10, author          ): init__zcP's walk split. This
     lemma is the granted branch from + 0x7c (the init stores) to the inflateReset run, then init_zc_gr3, verbatim; its premises are the context entries that part names, in context order, under
     their context names (generated with             's                         from a Show dump; image addresses
     by AddrP / addr! names) *)
  Lemma init_zc_gr2 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (m1 : mem)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : hide ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (PVAB : pv + 112 <= ab)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (PVB2 : hide (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : hide (length junk2 = 24%nat))
      (K0 : rw_cells psegs m pv [C8 nin])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (ZiInitCellP.sl junk1 0 4)])
      (K24 : rw_cells psegs m (pv + 24) [C8 v24])
      (K32 : rw_cells psegs m (pv + 32) [C4 v32])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (ZiInitCellP.sl junk1 24 4)])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (ZiInitCellP.sl junk2 4 4)])
      (K104 : rw_cells psegs m (pv + 104) [C8 v104])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegs m m1)
      (ZOP : rw_cells psegs m1 (pv + 80) [C8 z64])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (ist1 : inflate_state := ZiInitP.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d)))
      (q1 : bptr)
      (pst3 : PState)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (S : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, S, req_zc 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (body1 : list byte)
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) ZcHookZaP.zc_X m1 m3)
      (EQ : req_zc 1 7176 = 7176)
      (RA1 : 0 < S)
      (RA2 : S mod 16 = 0)
      (RA3 : 0 <= 7176)
      (RA4 : S + 7176 <= ATOP)
      (RA5 : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ 0 < S /\ S + 7176 <= ATOP /\ (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_zcalloc)])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_zcfree)])
      (BODYh : hide (rw_cells psegs m3 S [CB 7176%nat body1]))
      (v0 : word)
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (MI5 : mem_inv psegs m5)
      (FR5 : rw_cells psegs m5 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs m5 lo (bv_unsigned sp - 32))
      (Z56m : rw_cells psegs m5 (pv + 56) [C8 v56])
      (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_zcalloc)])
      (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_zcfree)])
      (Z16m : rw_cells psegs m5 (pv + 16) [C8 v16])
      (Z40m : rw_cells psegs m5 (pv + 40) [C8 v40])
      (Z48m : rw_cells psegs m5 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegs m5 (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)])
      (Z96m : rw_cells psegs m5 (pv + 96) [C8 v96])
      (C0 : rw_cells psegs m5 S [C8 v0])
      (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5))
      (WM5h : hide (wmono psegs m3 m5))
      (ZBh : hide (rw_cells psegs m5 (S + 8) [CB 7168%nat (ZiInitP.zb 7168%nat)]))
      (CM : rw_cells psegs m5 (S + 8) [C4 z64])
      (Q12 : rw_cells psegs m5 (S + 12) [C4 z64])
      (C16 : rw_cells psegs m5 (S + 16) [C8 z64])
      (Q24 : rw_cells psegs m5 (S + 24) [C8 z64])
      (Q32 : rw_cells psegs m5 (S + 32) [C4 z64])
      (Q48 : rw_cells psegs m5 (S + 48) [C8 z64])
      (Q56 : rw_cells psegs m5 (S + 56) [C8 z64])
      (C64 : rw_cells psegs m5 (S + 64) [C8 z64])
      (Q72 : rw_cells psegs m5 (S + 72) [C8 z64])
      (Q80 : rw_cells psegs m5 (S + 80) [C4 z64])
      (C88 : rw_cells psegs m5 (S + 88) [C8 z64])
      (Q96 : rw_cells psegs m5 (S + 96) [C8 z64])
      (Q104 : rw_cells psegs m5 (S + 104) [C4 z64])
      (Q120 : rw_cells psegs m5 (S + 120) [C8 z64])
      (Q128 : rw_cells psegs m5 (S + 128) [C8 z64])
      (Q160 : rw_cells psegs m5 (S + 160) [C8 z64])
      (Q7160 : rw_cells psegs m5 (S + 7160) [C8 z64])
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); ( S + 16, S + 24); (S + 64, S + 72)] m5 m5)
      (WM6 : wmono psegs m5 m5),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_zc 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_zc 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIP.ziicX pv) m m' /\ wr_at psegs m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0x7c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (S + 8)) a1m a2m a3m a4m a5m a6m a7m s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0x7c))) fc' None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v56 v96 v104 LJ2 K0 K8 K12 K24 K32 K36 K92 K104 MU WM ZOP USP GB1 ist1 q1 pst3 FR' fc' m3 errv3 S FRM3 HP3 SO3 body1 AEF3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 BODYh v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MI5 FR5 ST5 Z56m ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m C0 MU5h WM5h ZBh CM Q12 C16 Q24 Q32 Q48 Q56 C64 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 MU6 WM6.
      (* + 0x7c: lui a0,4 ; mv a1,s1 ; ld a2,64(s1) = zalloc ; add a0,a0,-204 ; sd s1,0(s0) (strm) ; sw a0,8(s0)
         (mode := HEAD) ; sd s0,56(s1) (strm->state) ; beqz a2 (zalloc is set: the inlined inflateStateCheck passes) *)
      match type of PVB with ?T => change (hide T) in PVB end. match type of RA5 with ?T => change (hide T) in RA5 end. unfold hide in PVB2.   (*            PVB2 for PVB in the run *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      (* li a0,5 ; li a2,15 ; sll ; sll ; add ; add ; sd a0,16(s0) (wrap, reqwrap := 5) ; sd a2,64(s0) (reqbits,
         wbits := 15) ; mv a0,a1 ; jal inflateReset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold hide in PVB, RA5. match type of PVB2 with ?T => change (hide T) in PVB2 end.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      (* the two 8-byte stores as their int halves *)
      first [ match type of C16 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiReset2KitP.rw_cells_split8P _ _ v C16) as H16 end
            | match type of C16 with ?T => idtac "INITZC-C16" T end; fail ].
      apply rw_cells_cons2 in H16. destruct H16 as (C16a & C16b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C16b. replace (S + 16 + 4) with (S + 20) in C16b by lia.
      apply (ZiInitP.c4_low _ _ _ 5) in C16a; [| reflexivity]. apply (ZiInitP.c4_low _ _ _ 5) in C16b; [| reflexivity].
      first [ match type of C64 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiReset2KitP.rw_cells_split8P _ _ v C64) as H64 end
            | match type of C64 with ?T => idtac "INITZC-C64" T end; fail ].
      apply rw_cells_cons2 in H64. destruct H64 as (C64a & C64b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C64b. replace (S + 64 + 4) with (S + 68) in C64b by lia.
      apply (ZiInitP.c4_low _ _ _ 15) in C64a; [| reflexivity]. apply (ZiInitP.c4_low _ _ _ 15) in C64b; [| reflexivity].
      exact (init_zc_gr3 d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v96 v104 LJ2 K0 K8 K12 K24 K32 K36 K92 K104 MU WM ZOP USP GB1 q1 pst3 FR' fc' m3 errv3 S FRM3 HP3 SO3 body1 AEF3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 BODYh t0m t1m t2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h ZBh Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 MU6 WM6 C0 CM Z56m C16a C16b C64a C64b).
  Qed.

  (*                          speed (    (3), proof only; FOR G10, author          ): init__zcP's walk split. This
     lemma is the granted branch from the hook's return (the grant, the memset) to + 0x7c, then init_zc_gr2, verbatim; its premises are the context entries that part names, in context order, under
     their context names (generated with             's                         from a Show dump; image addresses
     by AddrP / addr! names) *)
  Lemma init_zc_gr :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (m1 : mem)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : hide ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (PVAB : pv + 112 <= ab)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (PVB2 : hide (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : hide (length junk2 = 24%nat))
      (ZKh : hide (rw_cells psegs m pv [C8 nin] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (ZiInitCellP.sl junk1 0 4)] /\ rw_cells psegs m (pv + 16) [C8 v16] /\ rw_cells psegs m (pv + 24) [C8 v24] /\ rw_cells psegs m (pv + 32) [C4 v32] /\ rw_cells psegs m (pv + 36) [CB 4 (ZiInitCellP.sl junk1 24 4)] /\ rw_cells psegs m (pv + 40) [C8 v40] /\ rw_cells psegs m (pv + 56) [C8 v56] /\ rw_cells psegs m (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)] /\ rw_cells psegs m (pv + 92) [CB 4 (ZiInitCellP.sl junk2 4 4)] /\ rw_cells psegs m (pv + 96) [C8 v96] /\ rw_cells psegs m (pv + 104) [C8 v104]))
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegs m m1)
      (Z48 : rw_cells psegs m1 (pv + 48) [C8 z64])
      (ZZA : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_zcalloc)])
      (ZOP : rw_cells psegs m1 (pv + 80) [C8 z64])
      (ZZF : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_zcfree)])
      (junk : list byte)
      (FR0 : rw_cells psegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0x60))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_zc 1 SIZEOF_inflate_state)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => fun s : zghost => Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_zc G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (fun p1 : inflate_state * zstrm * Z * zghost => (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p3 : () * zghost => ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIP.ziicX pv) m m' /\ wr_at psegs m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0x60)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_zcalloc)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrP.f_zcalloc) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v56 v96 v104 LJ2 ZKh MU WM Z48 ZZA ZOP ZZF junk FR0 USP HPR1 GB1.
      cbn [Prog.mbind fst snd].
      rewrite ZiInitP.ir2_init_m by reflexivity.
      cbn [Prog.mbind fst snd].
      (* inflateReset's result by reset_init, over the model's ZERO oracle (zlib 1.4's zmemzero) *)
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (ZiInitP.init_pre (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite ZiInitP.reset_init.
      set (ist1 := ZiInitP.init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & S
                  & E4 & FRM3 & HP3 & SO3 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block IS the state struct (no header), and its 7176 junk bytes *)
      assert (EQ : req_zc 1 7176 = 7176) by reflexivity.
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, S, req_zc 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range in RG1. rewrite EQ in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= S \/ S + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 S _ (bv_unsigned sp) a HP3); [| lia| rewrite EQ; lia].
        zplc PLC. }
      pose proof (@ATOP_hi rc) as AH.
      (* the placement facts, hidden: the context's other lia calls do not split their disjunctions *)
      pose proof (conj PVS (conj PVB (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0)))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      (* the z_stream's cells the walk reads and inflateReset overwrites, at m3 *)
      assert (K56' : rw_cells psegs m1 (pv + 56) [C8 v56]) by zto1 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 v56]) by zs_over_zc K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcalloc + 0x0)%Z)))]) by zs_over_zc ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcfree + 0x0)%Z)))]) by zs_over_zc ZZF RP3 PLC.
      assert (K16' : rw_cells psegs m1 (pv + 16) [C8 v16]) by zto1 K16 MU WM.
      assert (Z16 : rw_cells psegs m3 (pv + 16) [C8 v16]) by zs_over_zc K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegs m1 (pv + 40) [C8 v40]) by zto1 K40 MU WM.
      assert (Z40 : rw_cells psegs m3 (pv + 40) [C8 v40]) by zs_over_zc K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegs m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_zc Z48 RP3 PLC.
      assert (K88' : rw_cells psegs m1 (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)]) by zto1 K88 MU WM.
      assert (Z88 : rw_cells psegs m3 (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)]) by zs_over_zc K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegs m1 (pv + 96) [C8 v96]) by zto1 K96 MU WM.
      assert (Z96 : rw_cells psegs m3 (pv + 96) [C8 v96]) by zs_over_zc K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold ZcHookZaP.zc_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* the grant's own bytes: their length, the whole block (kept hidden, for the writability at the end), the first
         8 bytes (the strm cell, stored after the memset) and the 7168 bytes the plain memset zeroes *)
      assert (BODYS : rw_cells psegs m3 S [CB 7176 body1]) by exact BODY1.
      assert (LBODY : length body1 = 7176%nat) by (destruct BODYS as [[[W _] _] _]; exact W).
      assert (BODYh : hide (rw_cells psegs m3 S [CB 7176 body1])) by exact BODYS.
      rewrite <- LBODY in BODYS.
      pose proof (ZiInitP.piece_cb m3 S body1 0 8 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as P0.
      pose proof (ZiInitP.piece_cb m3 S body1 8 7168 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as PT.
      change (Z.of_nat 0) with 0 in P0. rewrite Z.add_0_r in P0. change (Z.of_nat 8) with 8 in PT.
      destruct (ZiInitP.cells8_c8 _ _ _ P0 eq_refl) as (v0 & C0m3). clear P0 BODYS LBODY.
      (* beqz a0 ; mv s0,a0 ; add a0,a0,8 ; li a2,7 ; sll a2,a2,10 ; li a1,0 ; jal memset (zlib 1.4's zmemzero; the
         plain build zeroes the state from its second field on: [S + 8, S + 7176)) *)
      match type of PVB with ?T => change (hide T) in PVB end. match type of RA5 with ?T => change (hide T) in RA5 end. unfold hide in PVB2.   (*            PVB2 for PVB in the run *)
      zstep. bf B7. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold hide in PVB, RA5. match type of PVB2 with ?T => change (hide T) in PVB2 end.
      eapply ZiInitP.memset_Z0 with (D := S + 8) (n := 7168) (junk := ZiInitCellP.sl body1 8 7168);
        [clear - RA1; lia| clear - RA4 AH; lia| lia| exact PT| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x7c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x7c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* what the walk needs across the memset: the frame, the stack, the z_stream's cells *)
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5z FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 v56]) by tr5z Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcalloc + 0x0)%Z)))]) by tr5z ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcfree + 0x0)%Z)))]) by tr5z ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegs m5 (pv + 16) [C8 v16]) by tr5z Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegs m5 (pv + 40) [C8 v40]) by tr5z Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegs m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5z Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegs m5 (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)]) by tr5z Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegs m5 (pv + 96) [C8 v96]) by tr5z Z96 MU5 WM5 ARB.
      assert (C0 : rw_cells psegs m5 S [C8 v0]) by tr5z C0m3 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96 C0m3.
      (* the memset's own facts, hidden from the stepper: it is to find one munch / wmono ending at m5 *)
      assert (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      (* the zero block (at S + 8), and the cells of it the walk stores into or inflateReset overwrites *)
      change (Z.to_nat 7168) with 7168%nat in ZB. change (repeat (Z_to_bv 8 0) 7168) with (ZiInitP.zb 7168) in ZB.
      assert (LZ : length (ZiInitP.zb 7168) = 7168%nat) by (unfold ZiInitP.zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 (S + 8) [CB (length (ZiInitP.zb 7168)) (ZiInitP.zb 7168)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegs m5 (S + 8) [CB 7168 (ZiInitP.zb 7168)])) by exact ZB. clear ZB.
      (* [o] is the offset in the zero block; the cell is named at S + (8 + o) *)
      Local Ltac zc8z ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (ZiInitP.cells8_val _ _ _ (ZiInitP.piece_cb _ (S + 8) (ZiInitP.zb 7168) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellP.sl (ZiInitP.zb 7168) o 8)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in
        let zo := eval vm_compute in (8 + Z.of_nat o) in
        (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.
      Local Ltac zc4z ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (ZiInitP.cells4_val _ _ _ (ZiInitP.piece_cb _ (S + 8) (ZiInitP.zb 7168) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellP.sl (ZiInitP.zb 7168) o 4)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in
        let zo := eval vm_compute in (8 + Z.of_nat o) in
        (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.
      zc4z ZBl LZ S 0%nat CM. zc4z ZBl LZ S 4%nat Q12. zc8z ZBl LZ S 8%nat C16.
      zc8z ZBl LZ S 16%nat Q24. zc4z ZBl LZ S 24%nat Q32. zc8z ZBl LZ S 40%nat Q48. zc8z ZBl LZ S 48%nat Q56.
      zc8z ZBl LZ S 56%nat C64. zc8z ZBl LZ S 64%nat Q72. zc4z ZBl LZ S 72%nat Q80. zc8z ZBl LZ S 80%nat C88.
      zc8z ZBl LZ S 88%nat Q96. zc4z ZBl LZ S 96%nat Q104. zc8z ZBl LZ S 112%nat Q120. zc8z ZBl LZ S 120%nat Q128.
      zc8z ZBl LZ S 152%nat Q160. zc8z ZBl LZ S 7152%nat Q7160.
      clear ZBl LZ.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      exact (init_zc_gr2 d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v56 v96 v104 LJ2 K0 K8 K12 K24 K32 K36 K92 K104 MU WM ZOP USP GB1 q1 pst3 FR' fc' m3 errv3 S FRM3 HP3 SO3 body1 AEF3 AUX3 RP3 EQ RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 BODYh v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MI5 FR5 ST5 Z56m ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m C0 MU5h WM5h ZBh CM Q12 C16 Q24 Q32 Q48 Q56 C64 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 MU6 WM6).
  Qed.

  (*                          speed (    (3), proof only; FOR G10, author          ): init__zcP's walk split. This
     lemma is the denied branch (Z_MEM_ERROR), verbatim; its premises are the context entries that part names, in context order, under
     their context names (generated with             's                         from a Show dump; image addresses
     by AddrP / addr! names) *)
  Lemma init_zc_den :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (m1 : mem)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : hide ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (PVAB : pv + 112 <= ab)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (PVB2 : hide (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : hide (length junk2 = 24%nat))
      (ZKh : hide (rw_cells psegs m pv [C8 nin] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (ZiInitCellP.sl junk1 0 4)] /\ rw_cells psegs m (pv + 16) [C8 v16] /\ rw_cells psegs m (pv + 24) [C8 v24] /\ rw_cells psegs m (pv + 32) [C4 v32] /\ rw_cells psegs m (pv + 36) [CB 4 (ZiInitCellP.sl junk1 24 4)] /\ rw_cells psegs m (pv + 40) [C8 v40] /\ rw_cells psegs m (pv + 56) [C8 v56] /\ rw_cells psegs m (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)] /\ rw_cells psegs m (pv + 92) [CB 4 (ZiInitCellP.sl junk2 4 4)] /\ rw_cells psegs m (pv + 96) [C8 v96] /\ rw_cells psegs m (pv + 104) [C8 v104]))
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegs m m1)
      (Z48 : rw_cells psegs m1 (pv + 48) [C8 z64])
      (ZZA : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_zcalloc)])
      (ZOP : rw_cells psegs m1 (pv + 80) [C8 z64])
      (ZZF : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_zcfree)])
      (FR0 : rw_cells psegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0x60))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => fun s : zghost => Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_zc G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (fun p1 : inflate_state * zstrm * Z * zghost => (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p3 : () * zghost => ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIP.ziicX pv) m m' /\ wr_at psegs m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0x60)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_zcalloc)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrP.f_zcalloc) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v56 v96 v104 LJ2 ZKh MU WM Z48 ZZA ZOP ZZF FR0 USP HPR1 GB1.
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & errv2 & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold ZcHookZaP.zc_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* beqz a0 (taken, to + 0x10c) ; li a3,-4 ; j ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a3 ; ret *)
      match type of PVB with ?T => change (hide T) in PVB end. unfold hide in PVB2.   (*            PVB2 for PVB in the run *)
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep. zstep.
      unfold hide in PVB. match type of PVB2 with ?T => change (hide T) in PVB2 end.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      (* the z_stream's 112 bytes at m2, piece by piece *)
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      Local Ltac zm2 K MU WM RP PLC :=
        match type of K with rw_cells _ _ ?A ?cs =>
          let C := fresh "C" in assert (C : rw_cells psegs _ A cs) by (eapply rw_cells_transport; [exact K| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]);
          eapply rpres_rw_cells; [exact RP| exact C| zplc PLC| simpl_sizes; intros a Ha HX; unfold ZcHookZaP.zc_X, PAEF_BLOCK in HX; lia]
        end.
      assert (WZ2 : wr_at psegs m2 pv 112).
      { assert (Y0 : rw_cells psegs m2 pv [C8 nin]) by zm2 K0 MU WM RP' PLC.
        assert (Y8 : rw_cells psegs m2 (pv + 8) [C4 (Z_to_bv 64 0)]) by zm2 K8 MU WM RP' PLC.
        assert (Y12 : rw_cells psegs m2 (pv + 12) [CB 4 (ZiInitCellP.sl junk1 0 4)]) by zm2 K12 MU WM RP' PLC.
        assert (Y16 : rw_cells psegs m2 (pv + 16) [C8 v16]) by zm2 K16 MU WM RP' PLC.
        assert (Y24 : rw_cells psegs m2 (pv + 24) [C8 v24]) by zm2 K24 MU WM RP' PLC.
        assert (Y32 : rw_cells psegs m2 (pv + 32) [C4 v32]) by zm2 K32 MU WM RP' PLC.
        assert (Y36 : rw_cells psegs m2 (pv + 36) [CB 4 (ZiInitCellP.sl junk1 24 4)]) by zm2 K36 MU WM RP' PLC.
        assert (Y40 : rw_cells psegs m2 (pv + 40) [C8 v40]) by zm2 K40 MU WM RP' PLC.
        assert (Y48 : rw_cells psegs m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_zc Z48 RP' PLC.
        assert (Y56 : rw_cells psegs m2 (pv + 56) [C8 v56]) by zm2 K56 MU WM RP' PLC.
        assert (Y64 : rw_cells psegs m2 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcalloc + 0x0)%Z)))]) by zs_over_zc ZZA RP' PLC.
        assert (Y72 : rw_cells psegs m2 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_zcfree + 0x0)%Z)))]) by zs_over_zc ZZF RP' PLC.
        assert (Y80 : rw_cells psegs m2 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_zc ZOP RP' PLC.
        assert (Y88 : rw_cells psegs m2 (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)]) by zm2 K88 MU WM RP' PLC.
        assert (Y92 : rw_cells psegs m2 (pv + 92) [CB 4 (ZiInitCellP.sl junk2 4 4)]) by zm2 K92 MU WM RP' PLC.
        assert (Y96 : rw_cells psegs m2 (pv + 96) [C8 v96]) by zm2 K96 MU WM RP' PLC.
        assert (Y104 : rw_cells psegs m2 (pv + 104) [C8 v104]) by zm2 K104 MU WM RP' PLC.
        apply ZiRepP.wr_at_strm_parts;
          [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 Y16)| exact (proj2 Y24)| exact (proj2 Y32)
          | exact (proj2 Y36)| exact (proj2 Y40)| exact (proj2 Y48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
          | exact (proj2 Y80)| exact (proj2 Y88)| exact (proj2 Y92)| exact (proj2 Y96)| exact (proj2 Y104)]. }
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZiStmtDP.ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in ALLOCINJ'; exact ALLOCINJ'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia|].
          constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIP.ziicX, ZiStmtDP.ZSTRM_SIZE'; left; lia|].
          constructor; [left; cbn [fst snd]; intros a Ha; unfold ZcHkStmtIP.ziicX, ZiStmtDP.ZSTRM_SIZE'; left; lia|].
          constructor.
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      split; [exact WZ2|].
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; reflexivity.
  Qed.

  (*                          speed (    (3), proof only; FOR G10, author          ): init__zcP's walk split. This
     lemma is from + 0x34 (the frame, the hook's PRE) through the zalloc hook's branch: init_zc_den / init_zc_gr, verbatim; its premises are the context entries that part names, in context order, under
     their context names (generated with             's                         from a Show dump; image addresses
     by AddrP / addr! names) *)
  Lemma init_zc_A :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (errv : word)
      (nin : word)
      (junk1 : list byte)
      (junk2 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (m1 : mem)
      (AR : rw_cells psegs m1 AddrP.d_tramp_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m1 (AddrP.d_tramp_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m1 (AddrP.d_tramp_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m1 AddrP.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m1)
      (ST : stk psegs m1 lo (bv_unsigned sp))
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : hide ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (PVAB : pv + 112 <= ab)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (PVB2 : hide (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (v16 : word)
      (v24 : word)
      (v32 : word)
      (v40 : word)
      (v56 : word)
      (v96 : word)
      (v104 : word)
      (LJ2 : hide (length junk2 = 24%nat))
      (ZKh : hide (rw_cells psegs m pv [C8 nin] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (ZiInitCellP.sl junk1 0 4)] /\ rw_cells psegs m (pv + 16) [C8 v16] /\ rw_cells psegs m (pv + 24) [C8 v24] /\ rw_cells psegs m (pv + 32) [C4 v32] /\ rw_cells psegs m (pv + 36) [CB 4 (ZiInitCellP.sl junk1 24 4)] /\ rw_cells psegs m (pv + 40) [C8 v40] /\ rw_cells psegs m (pv + 56) [C8 v56] /\ rw_cells psegs m (pv + 88) [CB 4 (ZiInitCellP.sl junk2 0 4)] /\ rw_cells psegs m (pv + 92) [CB 4 (ZiInitCellP.sl junk2 4 4)] /\ rw_cells psegs m (pv + 96) [C8 v96] /\ rw_cells psegs m (pv + 104) [C8 v104]))
      (ERRh : hide (rw_cells psegs m RERRNO [C4 errv]))
      (MU : munch [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM : wmono psegs m m1)
      (Z48 : rw_cells psegs m1 (pv + 48) [C8 z64])
      (ZZA : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 AddrP.f_zcalloc)])
      (ZOP : rw_cells psegs m1 (pv + 80) [C8 z64])
      (ZZF : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 AddrP.f_zcfree)]),
    evt psegs (fun ms' : machine_state => implM psegs (match sbind (zalloc (hooksD req_zc G0) 1 SIZEOF_inflate_state) (fun r : option (Prog.blk * (Z -> Z)) => match r with | Some (b, _) => sbind (Inflate.inflateReset2 ivar_16 (hooksD req_zc G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS) (fun '(s, z, ret) => if negb (ret =? Z_OK) then sbind (zfree (hooksD req_zc G0) b) (fun _ : () => ZIface.sret (None, zret0 z ret)) else ZIface.sret (Some s, zret0 z ret)) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtIP.ziicX pv) m m' /\ wr_at psegs m' pv 112 /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf_h ZRepP.HK_ZC m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 AddrP.f_zcfree)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrP.f_zcalloc)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 49)) (TNode TEmpty (Some t3) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrP.f_inflateInit_ + 0x34))) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP m1 AR NC EL rest RL EXT AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v56 v96 v104 LJ2 ZKh ERRh MU WM Z48 ZZA ZOP ZZF.
    (* + 0x34 (the frame comes after the hook tests on the plain build): addi sp,sp,-32 ; sd ra / s0 / s1 / s2 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    (* mv s1,a0 ; ld a0 = opaque ; lui a1,2 ; addw a2,a1,-1016 (= 7176) ; li a1,1 ; jalr a3 (zcalloc; ra = + 0x60) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* the memory after the prologue's and the install's stores, by name *)
    match type of MU with munch _ _ ?mm => first [constr_eq mm m1 | rename mm into m1] end.
    (* zcalloc's PRE at m1 *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; lia).
    unfold hide in ERRh.
    assert (ERR0 : rw_cells psegs m1 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; unfold RERRNO; simpl_sizes; lia]. }
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL))
                     [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)]).
    { constructor; [left; cbn [fst]; lia| constructor; [| constructor; [| constructor]]]; zplc PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m1) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI|].
      split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 32) with h by lia; exact ST end|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    clear RL.   (*               speed:    's nat equation, dead from here *)
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
    - (* the state's zalloc is refused: Z_MEM_ERROR *)
      exact (init_zc_den d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v56 v96 v104 LJ2 ZKh MU WM Z48 ZZA ZOP ZZF FR0 USP HPR1 GB1).
    - (* the state's zalloc is granted *)
      exact (init_zc_gr d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv nin junk1 junk2 HP m1 ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 CFG PV8 PV0 PLC PVAB AL PVB PVB2 v16 v24 v32 v40 v56 v96 v104 LJ2 ZKh MU WM Z48 ZZA ZOP ZZF junk FR0 USP HPR1 GB1).
  Qed.

  Theorem init__zcP : ZcHkStmtIP.inflateInit__zcP.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiInitZcP ()) [] "#N^Mp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p'2p'3p'4p'5g0000g001<S10g002ES11g003FS12O3S13g004IS14g005RS15g0062S16O1Q15Q16O1g007@S17g007^S18Q17O1pB1!t$%8@S19g008cS1:g009AS1;Q!s%1g009fS1<O1O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CQ18Q19Q1:Q!sK%DO1S1E!t@'S1FQ1C!s%tg00:KQ!u7$;7S1G!u-$!t~&HO1S1IQ1CO2S1J!tj'!u,$KO1S1LQ17!s%'!su%5Q1EO1S1MQ1Mg00;\S1Np,2rcfYg00<lS1OQ16fXfWO3fUO4g00=IS1Pg00>ZS1QQ10Q11Q12f[O4fXO2g00?fS1R!s<%g00A7S1Sg00B?S1Tg00CLS1UfWf\O7g00DWS1VQ1SfXg00E]S1Wg00FkS1Xg00GKS1Yg00HPS1Zf!xN%IUS1[Q1YO1O3!t]$J5S1\!u%&f9O3g00KFS1]Q1SfZ!t^$LJf[!sb$MaS1^Q1Sf\f=g00NcS1_Q1BfZO2!sq$OMS1`g00OiS1a!sy$O1f>O2Q!s<$PoS1bf?g00QLO2Q!sa%\O2!sF$!s5&]O2f?!s7$f@g00RcS1cg00S@S1d!wo/eQ1dQ1G!s%'!w~$fO1S1gO1S1hO1S1iO2S1j!u7$S^S1kQ!{=$T8S1l!t;&_O2!sm$!zZ$m!sP$TXS1nO3Q1kQ1Cf^g00U6S1oQ1Bg00U\O2!sB&7Q!sl+bO2Q1eO2Q1n!v[$VhS1pfF!vO$WhS1q!uT$ng00XCS1r!x_,jO4S1s!tE$YPS1tQ1sQ1cQ!uR&!z3$uO2S1v!vA+ng00YlS1w!sk,kO4O2Q1tQ1bQ!s>/l!wW$[9S1xO2!s}-G!s%-!vj&yO1S1zO1S1{O1S1|O2S1}!te$\N!{S'!u;&f0!t;$f0Q!wU&;Q!~-%~O1S20O1O2O2i201bpB0120g00\oS21!tf,mO4!vD$^8Q!{c/nO4!u50n!uM%!{@$jfIQ1XQ!{0$_CS22fGO1!s8%Q1ZQ!wd$Q1nO2S23O1S24!sT+`HS25g00aMS26Q!s%~!s%`g00alS27!wT$28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2A!sZ%BO1S2CO1!s$5S2D!s=7!s$GS2EfFO2!w/&22Q!v|%F!s7'!s/55Q2DfEO2Q!#3g+!s$/4!|H+fJ!yV$!uC$G!|H&!{&$nfK!z7$bKS2Hg00beS2IQ16!s%$qg00c?S2JQ16f0Q!#6W$qfpO3O3!z`%g00cVS2Kf0O1fM!|C&bfMg00dgS2LO2S2MQ1bQ!sI%g00f?S2Nf!zw$S2OO2O2O2!zy%O2!{\'!~D$kO2fL!sx+LQ2LO2fM!sW%Q1`Q2MfN!sY&!zs$oQ1T!zF+gP!zd$D!ul$<!|4$1!vC,S2PO4!s`0b!sc$dQ1!xb$QO2S2R!{W4!#3P,tO4!sy%!sI2w!sI6!wa-!tC7mO2S2S!xc,!#5R&hUS2Tg00i]S2Ug00jjS2VQ!~8/tO4!~^%!t404Q2IQ1M!s%$qQ1kg00l<S2Wg00l[S2XQ1Ef0O2S2Yg00m;S2Z!|PV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%EE!$`OD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$lS2[Q2XQ2UQ!%]v1uO4O1S2\O2!%lt$VQ1SfpQ1U!%d,,[Q1OQ1Eg00mRS2]Q17Q1E!%a2$O1S2^Q2\O4f0O3!%dS/4O2i214restpB012!%_+$2g00mnS2_Q14Q1Sg00o3S2`Q2`Q18g00oSS2aO1g0114S2bO2S2cQ13O2S2dg012FS2e!sa$!u7&g013QS2fg014`S2gQ2cg015mS2hg0178S2ig018?g019SS2j!t%$:`S2kg01<;S2lQ2jf0g01=T!u3$7O1Q1ng01>gO3S2mg01@9S2nO5i222hk!uB$2S2ofuO;ftQ2dQ14g01ATS2pQ2`Q!t~$p-0f2!uK%Q2aO1Q2bp-0f1Q2I!%vb%!s/~!s/AJQ1J!s/$LQ1L!s/$FQ1F!sJ15Q2`g01B[S2q!u<$0Q17O2S2rO2S2sO1S2tQ2t!sR&!%|Z-!%d>$Q2pfHg01C9S2ug01D;S2vp+01Kp+01Jp+01Ip+01HfCfBfAp+01Dp+01C!%ep&1E=S2wfD!%i9$xf@f?f>f=f<f;f:f|f{fzfyfxfwfvfuftfsf9f8f7f6OOf5g01FNS2y!t?$O1f4g01GTS2zQ1CO1S2{f3g01H6S2|Q1SO1O7!%k1%pf4!u8+13fFg01I?S2}!z+/JMS2~!s7+p+01QQ1OQ2sf1!%rZ-!s?$O4O3O5!%i$/FO4S30O5!t@&!%kR$w!s]3S31Q30!%kJ$30Q1bQ31Q1x!%k_&qQ2qQ2JQ2qf0Q2]Q2sQ2qg01KZS32!sB$rO2S33f2O4S34O3S35!t:9SO4g01L7S36f1O1!%vs$!s2%!u,0HO4O2S37O2!&$T$pB1120Q1qg01LU!tA$!tU&Q33f1!sT%8!tB$Pf1f0O2S39!s5$!&#-%I!%oP$p+01O!%o[%0p+01NO3O3f!%l4&kg01M1S3:g01N<S3;fIO1Q3;p+01PO1!vc&!&#<%Q1SQ1TQ1Uf3fFO7S3<!sD$]Q1Sf3O2S3=!s6$^!s6$f!%{/%!zN$O2S3>!%mO-3Q1W!%n6'f!%lj1S3?!sP$!&#E%3fk!tV$g01OBS3@!uO-!uG&Q3>g01POS3AfjO1p+01Lf!y/$qg01Q_S3B!tb%jQ2L!tU&!%rW$1RaS3CQ1}O1Q!{u'Q1t!s2&Q1}O2O2S3D!#3m$p-0fE!z}'7Q2wfEO1g01S>S3EO3S3F!t@%TN!wn$4g01U9f0O1O3S3G!sB%VFS3Hg01WWS3I!|H$X_S3J!{I&2!{I3RO4O3!x-&!uO$OO3O!s@$Nfkg01YmS3KfEO1f0O7!tf%g01[@f0O1Q1nO3S3L!{<+g01\YS3M!u6,DO1Q3EO3!#3^+tf!wR$2s!xl%k!#3~&f0!wi$6!wi$!v3$Ni232osi243istn10112300021112400!tE%!s$?i252NLpB0125O2i262n!%~@$6O2i275errv'!s7$7O2i282m!s4%8O2i293fc!s5%9O2i2:3FR!s5%:O2i2;3t6!s5%;O2i2<3t5!s5%<O2i2=3t4!s5%=O2i2>3t3!s5%>O2i2?3a7!s5%?O2i2@3a!sq&@O2i2A3a!sq&AO2i2B3a!sq&BO2i2C3a!sq&CO2i2D2a!%xg$DO2i2E2a1!s4$EO2i2F3t2!sQ%FO2i2G3t1!s5%GO2i2H3t0!s5%HO2i2I3resi2J2zrn200112I00012112312Ji2K1ri2L2d'!sE&K!sE'I12Li2M3ms!su%Mi2N3st!s3%N!s+$KQ2uQ2vfofnfmflfkfjfifhfg!#8|$fOO!%wx'1]!xj$O!%xz%2LO2S3Pfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTOOfS!sn+^RO2S3QfRQ2{fpQ!#8x+7fG!#3'%qQ1TQ!%{+0rQ!%zq@w!%zqDw!%zq@rQ!%zf3Q2T!#C_5w!%zWGQ2WQ2YQ2ZQ!#DO:xO4O1S3R!sq$!#DO&s!#DO7Q!#DJ'2^Q3R!#DB8!x@$!#D:%!uM,s!vWBx!vWEx!vWAs!vW<!uR&!vEay!vE%S!vE0t!vEFS!vECQ!#GR&Q2dQ!#F{0Q2fQ2gQ2cQ2hQ2iQ2ofyO;fx!#Ek$Q!#Ef~!#Ef~!#Ef3!#ECE!#3%$!#<d+p+01M!#<X$!#E9'Hp+01GQ!#D}2p+01!sF$@f~f}!#E3/!#E',Q!#D~$OO1f4Q2{f3Q!#DlBQ!#Dg,Q!#Db1U!#Db:U!#Db%!#DRAUO4S3T!#DR2T!#DR2!#C}:WO4Q!#Cx'!#C\5Q!#CB$!#C9;S!#C9-R!#C90Q3:Q!#C//T!#C/&!#Bo$!#Be0p!#Be+NO2S3U!sm%!#BA2o!sh&!#B<,S!tJ&Q3UQ3Afn!#B7$P!#B7%Q!#B2&n!#B2'!#A]33F!s+$G!s+$HQ3If4Q!#@y<V!#@y2S!#@y&RfoQ!#@t,!#@`'3N!#?\V!~X$5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&HO2!#=v6!#=k6!sV$M!s+$!#=]0sfrfqfp!#=e+!#=]%SO2Q3OQ3P!#=u&!#=M@OOfWQ3QfVQ2{ft!#=8/0!#6~%u!#9LAz!#9LDz!#9L@v!#<}J{!#<}i|!#9^$V!sq$!#9^&w!#9^EV!#9^C!uK+w!#;q<V!u9f}!u9%W!u90x!u9FW!u9A!#;oP}O;f|!#;o~!#;o~!#;og!#6?$p+01Q!#68$!#;o'Lp+01K!#;o7Ep!#ZJ'p+0!#7_$!#<'1!#;{4S!#;{hY!#;{:Y!#;{HYO4S3X!#;{2X!#;{J[!#;{aW!#;{-V!#;{AX!#;{>t!#;{+RO2S3Y!#;{8s!#;{4W!tJ&Q3YQ3Afr!#;{$T!#;{2r!#;{jZ!#;{2W!#;{&Vfs!#;{~!#;{~!#;{~!#;{:!#co+!#<'%!#;{%W!#;{'!#Rz1!#<'8OOf[Q3QfZQ2{fx!#;{7y!#:qJ~!#:qhp+01A!#8a$Z!st$!#8a&{!#8aEZ!#8aB!tZUB!tZ%[!tZ0|!tZF[!tZ?!#:;O!tU%!~f$A!#:A~!#:A~!#:Ag!#4]$p+01U!#4V$!#:A'Pp+01O!#:A7!#mp$p+01Gp+01Fp!#:U@!#:M4W!#:Mh]!#:M:]!#:MH]O4S3\!#:M2\!#:MJ_!#:Ma[!#:M-Z!#:MA\!#:M>x!#:M+VO2S3]!#:M8w!#:M4[!tJ&Q3]Q3Afv!#:M$X!#:M2v!#:Mj^!#:M2[!#:M&Zfw!#:M~!#:M~!#:M~!#:M:!#wF3!#:M%[!#:M'!#Oj1!#:U8OOf_Q3Qf^Q2{f|!#:M2!#7|ND!#7|$^!wF$!#7|&~!#7|E^!#7|8!tI-XQ1Ef1O2!tPBE!tP%_!tP/p+01@!tSF_O4f1!tS3!#9ISF!#9I$E!#9I~!#9I~!#9Ig!#3Y$p+01Y!#3R$!#9I'Tp+01S!#9I7!#b$$p!$$O5p!#9]5!#9I5[!#9Iha!#9I:a!#9IHaO4S3`!#9I2`!#9IJc!#9Ia_!#9I-^!#9IA`!#9I>|!#9I+ZO2S3a!#9I8{!#9I4_!tJ&Q3aQ3Afz!#9I$\!#9I2z!#9Ijb!#9I2_!#9I&^f{!#9I~!#9I~!#9I~!#9I9p!#kg6!#9L%_!#9L'!#M;1!#9T8OOfcQ3QfbQ2{p!#H2$!#9O0!#7~,3!#7~CG!#Lu'!#7{,C!#7{D!sp5H!sp$4f4!#882g01_n!'+h%!}M$dQ!'3%3!s%XG!s%:!sA>!s%%{!$>W'3b!s1,c!$>{8!s$SS3dQ!'/P'O2Q2HQ2!&{6+Q!&{1/p!#70'!&{7+!&zg%fdO!&z8&d!vQ4yO1S3e!t<%fO1S3gO1S3hO2S3iQ!&{:>!xL$O2fcO2S3j!t-&cQ!sa%kfdO2S3l!u'%!s\%3i!uC/S3m!sA$!s>%!x6=20!v+,n!s,%o!s,%pO1S3q!uQ&!xwJ!xA/!s/%!'-d$3rO1S3s!s2%tO!wZ@u!uR%!'0F%!v/1DO2!sD%w!uk+feO2S3x!s6%feQ1j!s]%3v!s`$!'4w'd!#4s-fF!xXA!#<g$!xX5e!xX+e!wP&y!x35!t$@!#=n$!t$5f!t$+f!t$&z!t$2!xX-z!zu3!s;%!wt'3uffO2S3{!va7FO2!t;%!sq&fg!s3'fg!v[,{!v[1f!v[/S3|f0!uV;!#@P$!uV5h!uV+h!uV&}!uV+!so,1!so,!#|H$!so11O1fi!so+i!so&~!',&%1O1Q2N!#>t$!s}$!vO+1bfj!sS%40!vY640!vY/jO2S4!#nh+`Q3>fj!s3+40fk!vO+k!vO+41!vO1j!vO/f0!uU&3!uU,!#VV$!uU14O1fl!uU+l!u$$!uR&4!uR%!#8P&2!s[,5O1fm!s[+m!s[/5!s[%5!s[%!v,0n!v,&2!v,72!v,/nO2S43!v,/Ufn!v,,2fo!v,+o!v,,3!v,1n!v,2!u1%7O1!sd%!ta$p!u1/8!u1%8!u1%g01a!':e'bfq!u3&4!u374!u3/qO2S45O!{m6QO2fq!u=,4fr!u=+r!u=,5!u=1q!u;,g01aQ!s>$p!#k9+p!#\4'O3p+01Sf9flf5O7g01c4!sT$Q2Kf9!uS%9!#EO&1tQ1nQ2Kf:!u?$1!#Hq$7Q1l!s;&Q1!xP$n!yC+1nQ2N!sU-`!vU&:!t$%!s?$S46!v>76!v>-!tB+!s$'!w&,s!w&&7!sj77!w&/s!xD,!u>'<!u>7=!u><=!u>4=!u>%!s?$S48!tR78!u>2=!u>4!tJ->!tJ<>!tJ4>!tJ%!s?$S49!tJ79!tJ2>!tJ,!v`,w!v`&:!sh7:!v`/w!v`,!u&-@!u&<A!u&4A!u&%!s?$S4;!t@7;!u&2A!u&5!t'$B!t'4B!t'%!s?$S4<!t'7<!t'2BO1!v,3{!v,&=!sf7=!v,/{!v,,!tc'D!tc4E!tc%E!tc%>!s{7>!tc2E!tc4Q2KfF!so%F!so%?!so7?!so2!sR$!sm-p+01@!uU&@!sg7@!sg-!sS$!uX0!tU$H!tU%H!u_%!si4!sK%I!sK%I!s?$!tb1!s:$O2g01dKS4A!#Jz/UO2S4B!#J}Ai!#J}$S4CO2S4DO!'M@%g01e2S4EQ4BO1S4Fg01eRS4G!$\j$eoS4HQ1dQ3nO1S4IQ4EQ4CO1S4J!uY$3S4Kg01fLS4LQ2W!{C$kQ2WO1Q4E!t/%O1!tw$Wg01g1!{g&4Ef1!sI$!$O[$!sZ%f1f0O3g01gN!$TX$O3i2O1ypB012Oi2P1x!s1$PS4MQ4BQ!tz$h1S4N!sy$FO2Q4D!tP$7Q!u6$Q4H!so&2i2Q1m!sd$Qi2R1n!s1$RS4OQ4IQ4J!vv$hKS4P!tz%!uA'7!v?%i1S4Q!uq$!s%%Og01iQS4RQ2[!sg$!tP%IO2S4SQ4CQ4J!s:'JO2OBO<fQO4Q!vI$j8S4T!wk<j!wk'U!#N_%n!t?$U!y#$!s^%1EfWO2S4V!sH0VO1!u;$j]S4W!ur%!th$E!t9<l!#P}%!t=$X!#>}+t!sd$XO2!wr'G!s7'S4YQ4X!#Pb$!|$$4XQ1n!sO,YQ1n!$RS$!wF+!tRBm!tR,O2!w2%k?S4Z!#=]+gO2S4[!#5~%!ud%[!s1+1mO2S4\!s4'!$Y@,iO2S4]!sG$O!#\K+000g01l0S4^Q1eQ1uO2S4_!ui&1eO2S4`!ss'uO2!s?'v!si1S4a!sK'!sY$bg01lXS4cg01m4S4d!t&%f1O3pB0000i2S2Ha!z1$SS4eQ4bQ4c!si'!t'/!sF$fQ!tl&!u:$gQ!ta,i!ta,j!ta3h!s|&!tL&i!tL,!tF'i!tF1j!tF3jQ4ZQ2KfT!#:5'!#7C$!s8$O2Q!w-/2KfV!sM&!tW1!u2'|O2S4k!u2-|!u2,}!u23l!u21|!u25m!u21}!u23nQ4Zp+01PQ!'Qg$`Q1n!s6$!u=,GO2S4o!u9+p+01R!s<$!u73!z;,2!|%$p!'\,%!z;%pO2Q4b!z0523O2S4q!y%&r!z34mXS4s!sT,2O2S4t!t$%!$\V'1e!$\x$4uO1S4v!|e'qQ1bg01n9S4wQ1eg01nVS4xQ!t<&O2Q4rO2O3!t:+o3S4y!sE'!wJ$q!u#64O2S4z!u#&{!we%4{!sy&!sr,ZS4|Q!sN&!x0$!ts$2S4}!#34&e!s}05O2S4~!s}%5!#gE%50!sZ$!s},20AS51Q!sN&Q4u!ub'!#x0+26O2S5!'`J,!sb,gS53Q!sA'!sb+!tS/7O2S54!sG%54!sb-1MS55g021iS56Q!sI&S57eQ57Q4sp+01X!yZ%!$a4+G!w\%58O1S59!s<%p!$8T$bQ4wQ2GQ4x!s7%!yf%!yu&!s5'!tM'Q4y!s=,!#Gr&GO2S5:!wh/p+01Z!s?&;!sO%5;!zh0Q4|!sK,Q1t!tq&2S5!$h7$!s7%!so$[!so&=!wO&=!wO0Q51!sK,Q58!wL+p+01\!t,&!wA+Q53!s>-!sT+!t7%]!s<$!s0$!sV,5Q56!sC,S5>eQ5>Q4sQ2Kfe!#3m&!{e,m!w/&?O1S5@!wE'KffO1!w1&1mQ4x!s9+m!w3&!s71!w5-!s?/!#4+&mO2S5A!{y02Kfg!sL&S5B!w9&B!#54/Q4|!sM/!ss$m!w;&C!{o'm!ss&h!ss+D!w=&D!w=3!sM/Q5?!{e,2Kfi!#J6-!wA+!s@0!sX+!t?%j!s>'!s2%!wG1!sG/S5EeQ5EQ!#49-CO2!s{&!w9'!sA+DO2S5F!wB05F!w>-!s3+!w:/!s;&Q!w'2!s{+EO2S5G!t]&H!w4&H!w44!sI&Q!v}2!sm+FO2S5I!sm&J!w-&J!w-4!sI&!w&0!sj+!zS$K!w37!s<'!w//!s]+HO2S5L!sG&L!w42!s?&S5MeQ5MQ!#Dt&!s%:Xg0235S5Ng023aS5Og024MS5PQ17g0256S5Q!{l$@O2S5RQ!s?$Q!s:&=O2S5S!s4'7O2S5TO3S5UO3g025_S5VO2Q1XQ!t,$6KS5WQ!t$'77S5X!s1&`!s-%8AS5Y!'d/%S5Z!s~'BO2S5[O3!tJ'X!s+$!sE+;O2S5\O3Q!tJ%]O3Q5O!t5+8_!s-%9H!sS$GO2!sN&^!uA1CO2S5_!s:'[!sC1>O2S5`!s4'<O2S5aO!'i,%Q5V!zL%XQ5NQ!uW'!si-\!s^'6Q27!uQ%b!s_%!tt&Q!tZ,!uQ+_!ue,!tZ2?O2!sN-aO3S5c!tZ:O!s`1AO2S5d!s:'`Q5U!sZ+Q1[Q5NO1!so+15!s6$g02:1S5e!sX$!s+,g02:OS5fQ17!%#;$2:mS5gQ17f8O2S5hO4f2!sW'!s=$6O2f5Q!sX&O4O4f1!sw/!s@'f:!s\0:O2f:!s\03!s\1!sL$9O2S5if!sk+O4!s[1O4g02;KS5j!s9$g02;iS5kg02<MS5l!s;'=8S5mg02=WS5nQ5ng02>7S5oQ5kQ!sL&Q5mQ!sB$Q5og02>WS5p!sB:?;S5q!sB;_S5r!ve%@JS5sQ17!}i&tg02@mS5uQ!s<&nO2S5v!u8$ATS5wO7O6S5xQ2zQ5nO1Q!t29Q!t,'B4S5y!so$!}a$zQ5ug02BWS5{!sG%C:S5|!vi$tQ!sP&!#pg$HO1S5}O1S5~O2O3!sC&3rO2S60O3O4Q!t[$8!tX,!vD8!s=<!vV8!uE@!v1&2GO2S61Q5uQ5v!tU'6S62!v2H!u['<O2S63!sk${!s=$!u{$61!u{-G!'pm$64O1S65O2S66!u~+5}O2S67!u~Mg02C]S68!ulV{!u,-fO2S69!s4';Q3rO1S6:O2O3S6;g02DAS6<!vH&3qO2S6=!tq&!vzG3uO2S6>Q6<Q69!uQ'7!xQD!t#?6;Q6<!u#,!#8'%6?!td'!t&_5vg02DhS6@!t},S6A!sza!v#%dO2S6B!v#$!ty'S6C!t$a!x7$63!t1'hO2S6DO3S6E!t6$;!v1g69!sr$3!v}iQ6@!sr,S6F!tia7!}j0S6G!sua0!su2H!wdf!~\,!zf&I!#7/&dQ3oO1S6JO2S6KO3!{<$z!tK+L!uBa?!w|$I!su+M!su'g02EOS6N!szVE!z|2OQ!#4,V!sm&!#3LH!#3A%!yH,PO7S6QO7O8!s$;g02F3!sy,oO2S6Rg02FUf0f2Q4Ng02GGS6Sg02GgS6TO2S6UQ1kQ!s9$HGf0f2O2Q6TO3dg02I3!wu$nf1O3O4S6Vi2T4__ffpB212Ti2U8__varmap!s8$Ui2V5__wit!s5$Vi2W4__x!%1t$Wi2X4__x!$%V$Xi2Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x7!s4$]i2^4__x8!s4$^i2_4__x9!s4$_i2`5__x1!#\f$`Q1!#I3?5?g02IRS6W!#Iw$S6X!#JK$f4!#MI'f:O2f5!#M7,58Q!sV,Y!sV&2!#VH'!sV$7!sV-!#m4&f8f9!#m&/f8!#EB$!sC$9!s^$!+8y&nf:!sL&df6!sJ+6!#|m&f<f=!sb&f=f7!s[+8O2S6Z!ta&>!#T:$6[Q6[!sg&=Q!}5%\!+>2%f=f>O2S6]!#rb+=!#6V%^!sI$!u2%6^!u+/!tH$!#^\0!s+h12W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`f0!#Oy/!uX$_!#OB$!#XV$k!#K}$2NfrO1Q2K!s,$!#XC$!sA&1lQ!sY'6_p+01m!#r?+!sM$f6fBfXfYfefwfifjp!%+L&Pp!$Iz&]p+01^OGi2a7__arith!{x$a!#t3/!$-c%6`!#sH56`!#t31!$,y%ei2b3H23!su$bi2c3H22!s3$ci2d3H21!s3$di2e3H20!s3$ei2f3H19!s3$fi2g3H18!s3$gi2h3H16!s3$hi2i3H15!s3$ii2j3H14!s3$ji2k3H1!tC%ki2l3H1!tC%li2m3H1!tC%mi2n3H1!tC%ni2o2H!tB%oi2p2H!tA%pi2q2H7!s2$qi2r2H!tL%ri2s2H!tK%si2t2H!tJ%ti2u2H!tI%ui2v2H!tH%vi2w2H!tG%wi2x2H!tF%xi2y1H!s1$yi2z7__sat!ue&zi2{!s7&!tg%{i2|!s7%!vI&|i2}!s7&!t%%}i2~!s7&!tF%~i30!s7&!tc$30i31!s7&!u$$31i32!s7&!uE$32i33!s7&!ub$33i34!s7&!v#$34i353z1!s3%5i363H!s3&6i375cstr!tn$37i384cstr!s4$8i393RL!sA%9i3:3QB4pB013:i3;3QB3!s3$;!#v6$n201100001012!s/$0!#5q$yi3<3QB2!sS$<!sSE=3QB1!sS$=!sSE>3QB!s3$3>!sS?212yO3i3?3P!t&&?i3@3P!sb&@!sb+0!t7;A4PBin!sT$A!sTEB2pb!sR$B!sR712P!sR+!%J2$qQ3wQ3xO!$#,'!#tJ&EO2!$>f&3yffO2Q!$;v$!sI-GO2S6a!$<h$`Q3}fiO2g02Io!sr&3~!~_63~!#6g-iO2S6bO2!tN5IO2!$;k$!sq&!$:[+fj!$50'6!#oJ$!$50'i!#3S$!sv$!$#d1<O2S6c!$#dAP!#zw%6dO2S6e!$#d&Q4EQ6cO1S6f!#y&26dO1S6g!#b=$S6hQ!$#H>4MQ6cQ6f!#|e%6fO2Q6eQ!#}v$6gO2Q!#}q6Q!#}l0Q!#}g+SQ6dQ6g!su'g!#}\%8O4Q6hQ!#}W=Q!u^'iO!#}5,6i!#}W0>O2S6j!sH0j!sH%!#}RHS!#}R,6k!#}R1!s7$!v|&G!s7'S6lQ6k!#}R,6kQ!#}R,6lQ!#}RRT!#}R1Q4ZQ3U!#d{%!uM$3U!#y,1!zA+PO2!#fo/!#@{%4gQ4hQ4iQ4jQ4_Q4aQ4eQ4fQ4kQ4lQ4mQ4nQ4Zfu!#<e%`Q1nfuO2Q!#w~,fw!#p9/!t#'!$#8,WO2S6m!#w{-6m!#w{91YO2S6!#}~%6o!s{3!#jc+1XO!#t=&!#w]&6n!#D3&eQ4xQ!sl&O2Q6o!#jN0!s@&!#wN23a!tE&pO2Q1tQ6p!#wA/Q4|!sI'Q!#w191[O2S6!#z1%6r!ue%6r!#jA3!sI&!#w+71\O2S6s!#w+2Q53Q!s<'!#w#61]O2S6!#z~%6t!#jA1!s?&S6ueQ6uQ4sf}!#gA%!#v\%f~!#vY-f~!xA&Q1l!s2+!v`-!s:&Q!#vE4@!#]E%v!va&v!y20!#vE%!sK%Q!#v:4A!sd&w!vX&w!#v:6!sK%!#v:2B!z`&!#v:2B!sT2!t7%C!s<$!s0$!#v:4!sC%S6xeQ6x!z20cO!#qo:1dO2S6y!#qo/6y!}$&Q1l!s3,!zG0!s;%!#qo:!wy%z!#dY$6!#~o%6{!}~0Q4|Q!sI&!#qo:!#_'$|!sm&}!vz&}!zT5|!#q814xQ!$2#'!zG0!s<'!#qb61hO2S6~!#Hk%~!zG3!s?%S70eQ70Q!#OU>!#lA1S!#lJ08O2S71!s:'b!#oJ$72!#lO,!#n]1!#mX'RO3Q!#pC/!#nM,!#mC'R!#mL,!s/%a!tN19O2S73Q7!#mX'!#nM/!#ms+!#mo&Q!#mj3!s+'hf9!#l7,4!s2-!#mh07O2f6!sD,S7!#mk5!s+%i!sx0!#nD,f3!#m=-Q!#m6%!#i@R!#kSHQ!#h<4!#k9/>O1S75O2O3Q!#j~f!#j,J6?!#iz<?!t\%!#i\M!t:BB!#^s/!#d{f?Q6D!#_r$!#^{+76!tta3!#^v07!#dsg!#ifJ!#dCD!#cna6IQ6<g02JIS78!to$!#cf$eO2S7!+t=$hO1O3S7:!ux+;!#e0lHO2S7<Q!#dp&!#hwizQ6<Q7<!sr3!#de977!s@<6!s@<;Q!#e[W>!yc0!u=G!sS+!s$+!#df7Q6RQ6VpB212T!s+$U!s+$VpB012W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_Q!#9p=!#b3'!$4r+f9O2f6!#=S,!#b#'3!#b#+9O2f8!sJ-!#aE$5!#Fs%bf4Q3h!#bz$Q1`f4!s/%tQ1n!#ai$!su$<!#a;$7=Q7=Q1`f:!#P,%`Q6\f9O2Q!#a2&f;f<O!$Tz,<!t'%=!s:'f=!#Pg'!#QT$!sT$`f>f<O!#Pf'!tw%!s+b!#a>U!#a801jO2S7>!#>p$!#CT$K!#`u&!s30Q!sK&p+01M!#a#0!%Q,%7>f6f<fWfQfRfnfofyfzf|f}OD!yC$!#`i&4]p!%}R$!v^+!s6$!va$!so$!s@'!s|%!vg0!s`+`!tP1J!vu,e!t;$!#b+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#ke$q!s+$r!s+$s!s+$!#kn$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#\j$1!s+$2!s+$!#^T$!#^8$!#^,$!#]`$8!s+$9O3i3C2F!#[&$Ci3D2F!#[%$D!#ZSBf0O1!sD-21100!#\9$!#S7&`Q3k!#YA6k!#YA-cO2S7?!#B&$qQ3j!s+$l!{@&d!wW+7?!wM0fc!wJ,O2!#R:-p-0p-!#EE-!#C#$!#B{2gQ17f2O2S7@f1!s5&3O2!#AaD!#so9!#6@96Og02JlS7A!sE7f5O6S7BO7!#7#XI!#t@07CQ!t5:6O6S7D!$$~/!u=;OQ7CO7!#7&Ni3E4__p!yX%Ei3F4__p!#cC$F!wS32!$ok,0!#k5$7Ef1O2S7Ff!#Y5'f2f0!#q$$!$_h,f1!#5M$!#pj%3f1!#5,/!#4I53E!s+$Ff0!tC,g!tC&G!$ui$!t<$h!#6=1gO2S7H!z,1g!z%+!t^%7G!{&%7HO2Q6a!sP/f3O!#ja$ai3G6__sat!}L%Gi3H!s6%!}V%HQ2HQ3mQ3wO2g02KPp+01Gfe!%@e%KO6!tb$!%,C&Gfe!%Sw'fcO!+{K-7I!%h<,!sR$Q1bfe!#6K%!sZ%4!sV/J!sV91dQ6:O1S7K!s^,5Q2:g02LbS7LfbQ27Q2:!%-80S7M!su%!%<\'!s~+HQ1bff!#Pf%!u2'0!u21NO4i3I1v!yH$I!wO%!sp=dQ1;!ts&OO1S7PO2Q7NO4!sdIu!tV+1Z!tV3Q!sk1!v:6!%&E$64O1S7RO1S7SO1S7T!vJ1Q!vE%D!vE4!vBC!t-'5}O1S7UO1S7VO1S7W!uXP!sl$!v9%XO1S7Y!sdR3fO1S7Z!s\6!v/7AO1S7[!uw,F!vo/\!y{<1;Q!vZ%]O1S7^O2Q!sSB!v#$_O1S7`!sSD!s%&f!%-R'7a!wh5a!{/7!s|Cg!su%bO1S7c!sz8:!xdY!wq%dO1S7e!w@3!yGE1;Q!%1S%7!x'$gO1S7h!sn2!s$C!up0Hff!}e,dO1!vA<!tY&2GO2Q!#3[3!sC&!#3S2Q7Lfc!wE=!uf5IQ1bfg!#3K$!{1E!sT&!~wJ!t&'uO2Q!~`<!u?'T!u?8D!u?S!~0J!sT'Y!sTP!}p@!u?'[!|S7!sC'^!sC?`!sC?aO2Q!#8Z&!sC4!|?6b!|?O!uW'!|/F!sQ'!{jQ!%S/SN!%S/$M!%S/~!%S/~!%S/gcp+0!#Mj$ap+01`!%S/+\p!$cD$!%S/5!%e}$p!%yT5p!&6Y6!%S/4c!%S/hi!%S/:i!%S/HiO4S7i!%S/17i!%S/Jk!%S/ag!%S/-fO!%S/@hO!%S/<p+01E!#TS+bO2S7j!sp%!%S21p+01DO!%S53g!tP&Q7jQ3!xl$C!#S1$d!%S81!sA$Q3h!t'&!%S;`j!%S;2g!%S;&f!tv$!%S>~!%S>~!%S>~!%S>=!%osK!%SV%gO!%xG&!#?q%!%P#1!%J|4?O!%JX<7kO2S7l!sx&!#Nd$m!&Aa3!%Th7OO!&8+&!#D10!%Q\7!sD'75!tE%n!tR/o!s/'p!s<+2S7qfj!%UZ%I!%{R6p+01Jfh!#Ah+f!#Jw0r!#;X1KQ1bfi!#Ak9!sC&!#Ak6f!#N;8s!#;x:LQ1bfj!#AnJ!sT&!#AnI!t&'!#An?!uB'T!uB8!#AnL!ti'W!u?PY!sTP!#An?!u?'!#An7!sC'^!sC?`!sC?!#Kf5e!#KfE!se'c!se8:!v}T!#B8E!sQ'!#B8Q!u+/!si&!{d9!t-'!{d6g!#JQNMQ1bfk!{aK!sT&!{aJ!t&'!{a@!u?'T!u?8D!u?S!{aJ!sT'Y!sTP!{a@!u?'!{a8!sC'^!sC?`!sC?aO2Q!#4p&!sC4!{?6f!{?O!uW'!{?F!sQ'!{?O!#JOSR!#JO$Q!#JO~!#JO~!#JOg!#DY$p+01ep+01d!#JO+`p+01_!#JO7!%w'$p!&1b5p!&E96!#JO4g!#JOhm!#JO:m!#JOHmO4S7t!#JO2t!#JOJo!#JOak!#JO-j!#JOAl!#JOAIQ6|!sc%!#JB5H!#JB4k!tC&Q6|!#JB%G!#JB$h!#JB5G!#JBjn!#JB2k!#JB&j!tv$!#JB~!#JB~!#JB~!#JB=!&$lK!#JB%kO2Q7lQ7mp!&O2>!#IT7OOfoQ7qfn!#HJ%M!#HJ:NQ1bfl!#?89OQ1bfm!#?87j!#Gv8u!#9E:PQ1bfn!#?;J!sT&!#?;I!t&'!#?;?!uB'T!uB8!#?;L!ti'W!u?PY!sTP!#?;?!u?'!#?;7!sC'^!sC?`!sC?!#Gv5i!#GvE!se'c!se8:!v}T!#?]E!sQ'!#?]O!u&/!sg'!{E6k!#GWNQQ1bfo!{BK!sT&!{BJ!t&'!{B@!u?'T!u?8D!u?S!{BJ!sT'Y!sTP!{B@!u?'!{B8!sC'^!sC?`!sC?aO2Q!#4Q&!sC4!zx6j!zxO!uW'!zxF!sQ'!zxM!#GUSV!#GU$U!#GU~!#GU~!#GUg!#Al$p+01ip+01h!#GU+dp+01c!#GU7]p!#kF'p!&?n0p!&RM6!#GU4k!#GUg21!#GU921!#GUG21O4S7v!#GU2v!#GUI23!#GUao!#GU-n!#GU@20!#GUAMQ7!'=S%!#GU5L!#GU4o!tC&Q7>!#GU%K!#GU$l!#GU5K!#GUi22!#GU2o!#GU&n!tv$!#GU~!#GU~!#GU~!#GU=!#t~7p!#Gi5!#GU%oO!#GU,!&\FG!#Gi7OOfsQ7qfr!#Ga%Q!#Ga:RQ1bfp!#>}7m!#GD8w!#92:TQ1bfr!#?$J!sT&!#?$I!t&'!#?$?SQ1bfq!#?$7n!#?$N!ti'W!u?PY!sTP!#?$?!u?'!#?$7!sC'^!sC?`!sC?aO2Q!x5'!sC4c!xw8:!v[T!#?$E!sQ'!#?$M!tA8UQ1bfs!z7K!sT&!z7J!t&'!z7@!u?'!z76o!z7O!ti'W!u?PY!sTP!z7@!u?'!z78!sC'^!sC?`!sC?a!}O8!#NUC!se'c!se8:!v}T!zYF!sQ'!zYK!#FYSZ!#FY$Y!#FY~!#FY~!#FYg!#@p$p+01mp+01l!#FY+hp+01g!#FY7!$3+$p!&YY'p!#Fm?!#FY5o!#FYh5!#FY:5!#FYH5O4S7x!#FY2x!#FYJ7!#FY`23!#FY,22!#FYA4!#FYAQ!$2Y+nO2S7y!#Ff;P!#Ff323!tP&Q7y!#Ff%OO1p+020!#Ff5O!#Ffj6!#Ff123!#Ff%22!tv$!#Ff~!#Ff~!#Ff~!#Ff=!$<zK!#Ff%sO!#Ff,!#guFp!#FzCOOfwQ7qfv!#Fr%U!#Fr12!#843WQ1bfu!#>w5!sQ5XQ1bfv!sQ3Q!#9^7YQ1bfw!#?HJ!sT&!#?H@!tM&!#?H6s!#?HN!ti'W!tiO!#?HI!sT'!#?H?!u?'!#?H7!sC'^!sC?`!sC?!#?H5r!#?HE!se'c!se8:!v}T!#?HE!sQ'!#?H{^!#?H$]!#?H~!#?H~!#?Hf!#9R%p+02!#9H%!#?H'!%U8&!#?H5!$#}$p!$Kb5p!#?\5!#?H423!#?Hh9!#?H:9!#?HH9O4S7z!#?H2z!#?HJ;!#?Ha7!#?H-6!#?HA8!#?HAUQ4t!#?;;T!#?;47!tC&Q4t!#?;%S!#?;$4!#?;5S!#?;j:!#?;27!#?;&6!tv$!#?;~!#?;~!#?;~!#?;=!$1fK!#?;%w!#?;-!#_[Fp!#?OOOOf{Q7qfz!#?G%Y!#?G-!|'%f0Q!#83-ZQ1bfx!#>t+Q!#9+7\Q1bfz!#>nJ!sT&!#>n@[Q1bfy!#>n7v!#>nN!ti'W!tiO!#>nI!sT'!#>n?!u?'!#>n7!sC'^!sC?`!sC?!#>n5u!#>nE!se'c!se8:!v}T!#>nE!sQ'!#>nK!t?8]Q1bf{!z%K!sT&!z%A!tg'!z%6w!z%O!ti'W!tiO!z%J!sT'!z%@!u?'!z%8!sC'^!sC?`!sC?!z%6v!z%F!se'c!se8:!v}T!z%F!sQ'!z%I!#EoSb!#Eo$a!#Eo~!#Eo~!#Eog7!#>S&25!#?|$!#Eo&20p+01o!#Eo7!#~?$p!$G&5p!$jg6!#Eo47!#Eoh=!#Eo:=!#EoH=O4S7{!#Eo2{!#EoJ?!#Eoa;!#Eo-:!#EoA<!#EoAYQ52!#Eo;X!#Eo4;!tC&Q52!#Eo%W!#Eo$8!#Eo5W!#Eoj>!#Eo2;!#Eo&!yo$X!#Eo~!#Eo~!#Eo~!#Eo=!$0$K!#Eo%{O!#Eo,Sp!#^dDp!#F'XO!sn$@Q7qf~!#E{%]!#^DC_Q1bf}!#>R5!sQ5`Q1bf~!sQ3Q!#9g7a!&up'!#>~@!sz'!#>~5{!#>~N!t>,!#?%I!sW-Y!sWS!#?/?!uH'!#?/7!sC'^!sC?`!sC?!#?/5z!#?/E!se'c!se8:!w-W!#?2E!sT-!#?5yf!#?5$e!#?5~!#?5~!#?5g;!#7q&29!#9B$!#?5'4p+023!#?57!#vs$p!$>b5p!$_M6!#?54;!#?5hA!#?5:A!#?5HAO4S7|!#?52|!#?5JC!#?5a?!#?5->!#?5A@!#?5A]!#vH'2:O2S7}!#?B;\!#?B4?!tP&Q7}!#?B%[!#?B$<!#?B5[!#?BjB!#?B2?!#?B&>!tv$!#?B~!#?B~!#?B~!#?B=!$$iK!#?B$p!'2n$!#?E+!#^nFp!#?YX!#?E$DQ7qp!%zY${p!#O/$!#^EAb!#8S%A!#>x+Q!#9R7d!sO&C!#>rAc!sN&B!#>u7~!#>uN!tA,!#>uI!sW-Y!sWS!#>u?!uK-!#>x7!sF-^!sFB`!sFB!#?%5}!#?%E!sh-c!sh8:!w=W!#?+E!sT-!#?+I!tC8e!sm&D!yuB!t=-!yu5p!&,'$!yxM!tD,!yxJ!sW-Y!sWS!yx@!uN-!yx8!sF-^!sFB`!sFBa!}M8!yxD!sh-c!sh8:!w=W!yxF!sT-!yxG!#E|Sj!#E|$i!#E|~!#E|~!#E|g?!#>S&2=!#?|$!#E|'8p+027!#E|6!#}O%p!$>,5p!$]t6!#E|4?!#E|hE!#E|:E!#E|HEO4S7~!#E|2~!#E|JG!#E|aC!#E|-B!#E|AD!#E|Aa!#E|+>O2S80!#E|;`!#E|4C!tP&Q80!#E|%_!#E|$@!#E|5_!#E|jF!#E|2C!#E|&B!tv$!#E|~!#E|~!#E|~!#E|=!$/EK!#E|+DO!#E|,!#^{Fp!#F8X!#E|$H!#E|%G!#E|%e!#^FCg!#8Q%F!#>\5!sT5h!sT&G!sT3Q!#:n-!sL,!#?09D!#?0Ni!st&H!#?0J!sW-Y!sWS!#?0?!uN-!#?07!sF-^!sFB`!sFBa!vV8C!#?3E!sk-c!sk;:!wCW!#?6E!sT-!#?6wn!#?6$m!#?6~!#?6~!#?6gC!#7e&2A!#96$!#?6'<p+02;!#?67!#vn$p!$=s5p!$VQ6!#?64C!#?6hI!#?6:I!#?6HIO4S8!,5U281!#?6JK!#?6aG!#?6-F!#?6AH!#?6Ae!#?6+BO2S8!#vP<d!#?64G!tP&Q8!#vP&!&5<$2D!#?65c!#?6jJ!#?62G!#?6&F!tv$!#?6~!#?6~!#?6~!#?6=!$$dK!#?6+H!#?6-!#^oFp!#?JX!#?6$L!#?6%K!#?6%i!#^4Cj!#8Q%I!#>`+Q!#:=-k!sF&J!#>Z:G!#>ZNl!st&K!#>ZJ!sW-Y!sWS!#>Z?!uN-!#>Z7!sF-^!sFB`!sFB!#>Z8F!#>ZE!sk-c!sk;:!wCW!#>ZE!sT-!#>ZG!u-/!sb-!yK9H!yKOm!st&L!yKK!sW-Y!sWS!yK@!uN-!yK8!sF-^!sFB`!sFBa!|{;!yKD!sk-c!sk;:!wCW!yKF!sT-!yKE!#D}R22O;p+021!#D}~!#D}~!#D}gG!#=T&2E!#>}$!#D}'@p+02?!#D}7!#|^$p!$=%5p!$\-6!#D}4G!#D}hM!#D}:M!#D}HMO4S83!#D}23!#D}JO!#D}aK!#D}-J!#D}AL!#D}AiQ5I!#Dp;h!#Dp4K!tC&Q5I!#Dp%g!#Dp$H!#Dp5g!#DpjN!#Dp2K!#Dp&J!tv$!#Dp~!#Dp~!#Dp~!#Dp=!$-GK!#Dp+LO!#Dp,!#]cFp!#E+X!#Dp$P!#Dp%O!#Dp%m!%;Z:n!#89%M!#=z:J!#=zM20!st&O!#=zI!sW/Y!sWS!#=z?o!sN&N!#=z9!sF-^!sFB`!sFBa!vV;!#=zC!sk-c!sk;:!wCW!#=zD!sT/!#=zE!t?81!si&P!x\K!sW-Y!sWS!x\?!uC/!x\7!sF/^!sFB`!sFB!x\9K!x\E!sk/c!sk;!x\M!v9-!x\F!sT-!x\C!#CVS6!#CV$5!#CV~!#CV~!#CVg!#=m$p+02Ip+02!,pS+2Dp+02C!#CV7!#z8$p!$AJ5p!$Ym6!#CV4K!#CVh!,p<:2Q!#CVHQO4S84!#CV24!#CVJS!#CVa!,nk-2N!#CVAP!#CVAmQ6_!#CV;l!#CV4O!tC&Q6_!#CV%k!#CV$L!#CV5k!#CVj!,lR22!,lR&2N!tv$!#CV~!#CV~!#CV~!#CV<!$'yL!#CV+PO!#CV,!#b'Fp!#CjX!#CV$T!#CV%S!#CV$21!#yXB23!#8@%R!#=35!sT54!sT&S!sT3Q!#9s75!sU&T!#=_J!sW-!#=_?!tV-!#=_7!sF-^!sFB`!sFB!#=_8O!#=_E!sk-c!sk;!#=_L!v9-!#=_E!sT-!#=_s:!#=_$9!#=_~!#=_~!#=_g!#7v$p+02Mp+02!,hy+2Hp+02!,hy72!#ZW,p!$9,0p!$X?6!#=_4!,i9h2!,i9:2!,i9H2UO4S85!#=_25!#=_J!,i9a2!,i9-2!,i9A2T!#=_@21!#x6+NO2S86!#=l:20!#=l4S!tP&Q86!#=l%o!#=l$P!#=l5o!#=lj!,iE22!,iE&2R!tv$!#=l~!#=l~!#=l~!#=l=!$&WK!#=l+T!#=l-!#[#Fp!#>$X!#=l$X!#=l%W!#=l%5!#x6B26!#8M%U!#=>+Q!#9L78!sO&W!#=8J!sW-!#=8?7!sN&V!#=89!sF-^!sFB`!sFB!#=88R!#=8E!sk-c!sk;!#=8L!v9-!#=8E!sT-!#=8C!t=89!sg&X!x%K!sW-!x%@!th-!x%8!sF-^!sFB`!sFB!x%9S!x%F!sk-c!sk;!x%M!v9-!x%F!sT-!x%A!#B9S>!#B9$=!#B9~!#B9~!#B9g!w&$Rp+02Qp+02!,oC+2Lp+02!,oC7!#uu%p!$<05p!$TT6!#B94!,oOh2!,oO:2!,oOH2YO4S87!#B927!#B9J!,oOa2!,oO-2!,oOA2X!#B9A5!#B9+RO2S88!#B9;4!#B94W!tP&Q88!#B9$23!#B9$T!#B9423!#B9j!,o[22!,o[&2V!tv$!#B9~!#B9~!#B9~!#B9=!$#kK!#B9+X!#B9-!#YbFp!#BMX!#B9$\!#B9%[!#B9%9!#Y#C;!#8K%Z!#<e5!sT5<!sT&[!sT3Q!#9~7=!sU&\!#=9A!s}-!#=97!sF-^!sFB`!sFB!#=98W!#=9E!sk-c!sk;!#=9L!v9-!#=9E!sT-!#=9q!,r;$2!,r;~!,r;~!,r;g!#7C%p+02Up+02!,r;+2Pp+02!,r;7!#oX%p!$4D5p!$RW6!#=94!,r;h2!,r;:2!,r;H2]O4S89!#=929!#=9J!,r;a2!,r;-2!,r;A2\!#=9A9!#=9+VO2S8:!#=9;8!#=94[!tP&Q8:!#=9%7!#=9$X!#=957!#=9j!,rG22!,rG&2Z!tv$!#=9~!#=9~!#=9~!#=9=!#yNK!#=9+\!#=9,!#Y/Gp!#=MX!#=9$`!#=9%_!#=9%=!#XLC>!#8K%]!#<c+Q!#9J7@!sO&_!#<]A?!sN&^!#<]9!sF-^!sFB`!sFB!#<]8Z!#<]E!sk-c!sk;!#<]L!v9-!#<]E!sT-!#<]A!t;8A!se&`!wNB!t5-!wN8!sF-^!sFB`!sFB!wN9[!wNF!sk-c!sk;!wNM!v9-!wNF!sT-!wN?!#A'S!,yu$2!,yu~!,yu~!,yug!#;5%p+02Yp+02!,yu+2Tp+02!,yu7!#r|%p!$1q5p!$N]6!#A'4!,yuh2!,yu:2!,yuH2aO4S8;!#A'2;!#A'J!,yua2!,yu-2!,yuA2`!#A'A=!#A'+ZO2S8<!#A';<!#A'4_!tP&Q8<!#A'%;!#A'$\!#A'5;!#A'j!,z%22!,z%&2^!tv$!#A'~!#A'~!#A'~!#A'=!#|rK!#A'+`!#A'-!#WyFp!#A?X!#A'$d!#A'%c!#A'%A!#W>CC!#8I%b!#<25!sT5D!sT&c!sT3Q!#:i-!sL-!#<^7!sF-^!sFB`!sFB!#<^8_!#<^E!sk-c!sk;!#<^LE!st&d!#<^G!sT-!#<^oJ!#<^$I!#<^~!#<^~!#<^g!#6h$p+02]p+02\!#<^+Xp+02W!#<^7!#mI$p!$0p5p!$Ge6!#<^4_!#<^he!#<^:e!#<^HeO4S8=!#<^2=!#<^Jg!#<^ac!#<^-b!#<^Ad!#<^AA!#<^+^O2S8!&wY;2@!#<^4c!tP&Q8!&wY%2?!#<^$`!#<^5?!#<^jf!#<^2c!#<^&b!tv$!#<^~!#<^~!#<^~!#<^=!#w?K!#<^+d!#<^-!#WFFp!#<rX!#<^$h!#<^%g!#<^%E!#VcCF!#8I%e!#<0+Q!#:5-G!sF&!'x$9!sF/^!sFB`!sFB!#<&8b!#<&E!sk-c!sk;!#<&LH!st&!'x_G!sT/!#<&?!t~/!sZ-!vs8!sF-^!sFB`!sFB!vs9c!vsF!sk-c!sk;!vsMI!st&h!vsH!sT-!vs=!#?uS!'|C$2!'|C~!'|C~!'|Cg!#:#%p+02ap+02!'|C+2\p+02!'|C7!#p,%p!$-T5p!$I{6!#?u4!'|Ch2!'|C:2!'|CH2iO4S8?!#?u2?!#?uJ!'|Ca2!'|C-2!'|CA2!'|CA2!'|C+2bO2S8@!#?u;!'|C42g!tP&Q8@!#?u%!'|C$2!'|C52!'|Cj2!'|C22!'|C&2f!tv$!#?u~!#?u~!#?u~!#?u=!#y{K!#?u+h!#?u-!#V8Fp!#@1X!#?u$l!#?u%k!#?u%!'{%:2J!#8>%!'u^92K!sF&!'l~9!sF/`!sFB!#;W8f!#;WE!sk-c!sk;!#;WLL!st&!'mZG!sT/!#;W=!t|/!sX-!vQ8!sF-`!sFB!vQ9g!vQF!sk-c!sk;!vQMM!st&l!vQH!sT-!vQ;!#?$S!'pt$2!'pt~!'pt~!'ptg!#92%p+02ep+02!'pt+2`p+02!'pt7!#n&%p!$0C5p!$Fj6!#?$4!'pth2!'pt:2!'ptH2mO4S8A!#?$2A!#?$J!'pta2!'pt-2!'ptA2!'ptA2I!#?$+fO2S8B!#?$;!'q%42k!tP&Q8B!#?$%!'q%$2!'q%52!'q%j2!'q%22!'q%&2j!tv$!#?$~!#?$~!#?$~!#?$=!#wxK!#?$+l!#?$-!#XZFp!#?<XOOp+020!#?$%o!#?$%!'q_:2N!#8<%!'lK92O!sF&!'d29!sF/!#;58j!#;5E!sk-c!sk;!#;5LP!st&!'dcG!sT/!#;5;!tz/!sV-!v/8!sF-!v/9k!v/F!sk-c!sk;!v/MQ!st%20!v/H!sT-!v/9!#><S!'g[$2!'g[~!'g[~!'g[g!#8F%p+02ip+02!'g[+2dp+02!'g[7!#o`%p!$,T5p!$Gm6!#><4!'g[h3!'g[:3!'g[H31O4S8C!#><2C!#><I33O4S8D!#>?_!'g^-2!'g^A3!'g^A2M!#>?+jO2S8E!#>?;!'gk4!{y%nO3Q8E!#>?%!'gk$2!'gk52!'gkj3!'gk22!'gk&2n!tv$!#>?~!#>?~!#>?~!#>?=!#yYK!#>?'20!#>?-!#V|Fp!#>SX!#>?$4!#>?$23!#>?%!'h=:2R!#8=%1!#:n9S!sF&2!#:n:!'[vE!sk/c!sk;!#:nLT!st&3!#:nG!sT-!#:n9!tx/!sT-!ue9o!ueF!sk-c!sk;!ueMU!st&4!ueH!sT-!ue7!#=SS!'^U$2!'^U~!'^U~!'^Ug!#7Z%p+02!}t$!'^U+2hp+02!'^U7!#m>%p!$-I5p!$D=6!#=S4!'^Uh3!'^U:3!'^UH35O4S8F!#=S2F!#=SJ7O4S8G!#=S^33!#=S,3!'^XA3!'^XA2!'^X+2nO2S8H!#=S;!'^X433!tP&Q8H!#=S%!'^X$3!'^X52!'^Xj3!'^X23!'^X&32!tv$!#=S~!#=S~!#=S~!#=S=!#w7K!#=S+4!#=S-!#UOFp!#=gX!#=S$8!#=S%7!#=S%U!#=S:V!#8;%5!#:L921!#:LEW!sk&6!#:L922!#:LNX!st&7!#:LG!sT-!#:L7!tv/!sR-!tv93!tvOY!st&8!tvH!sT-!tv5!#<BS!'[O$2!'[O~!'[O~!'[Og!#6I%p+03!#6?%!#<B'lp+02!'[O7!#jX%p!$&n5p!$Cy6!#<B33!'[Oh3!'[O:3!'[OH39O4S8I!#<B2I!#<BJ!'[Oa3!'[O-3!'[OA3!'[OA2U!#<?'32O2S8J!#<?;!'[\437!tP&Q8J!#<?%!'[\$3!'[\52!'[\j3!'[\23!'[\&36!tv$!#<?~!#<?~!#<?~!#<?=!#tNK!#<?+8!#<?-!#SOFp!#<SX!#<?$<!#<?%;!#<?%Y!#<?:Z!#86%9!#9Z:5!#9ZN\!st&;!#9ZG!sT-!#9Z5!t/8]!sY&<!t/H!sT-!t/3!#:aS!'PA$2!'PA~!'PA~!'PAg!#4k%p+035!#4a$!#:a&30p+02!'PA7!#f}%p!#~O5p!$>e6!#:a4!'PAh3!'PA:3!'PAH3=O4S8K!#:a2K!#:aJ!'PAa3!'PA-3:!#:aA!'PAA2Y!#:a+6O2S8L!#:a;!'PN4!t0%:O3Q8L!#:a%!'PN$3!'PN52!'PNj3!'PN23!'PN&3!y|$!'PN~!'PN~!'PN~!'PN=!#psL!#:a+<!#:a-!#P]Fp!#:uX!#:a$@!#:a%?!#:a%!'PTC2_!#8=%>!#8kG!,om%2?!sT3!sR6!'Ja%2@!#9?e!'JK$2!'JK~!'JK~!'JKg!#3I%p+039!#3?$!#9?'4p+03!'JK7!#bi%p!#yR5p!$8|6!#9?4!'JKh3!'JK:3!'JKH3AO4S8M!#9?2M!#9?J!'JKa3!'JK-3!'JKA3!'JKA2!'JK+3:O2S8N!#9?;!'JK43?!tP&Q8N!#9?%!'JK$3!'JK52!'JKj3!'JK23!'JK&3>!tv$!#9?~!#9?~!#9?~!#9?=!#l_K!#9?+!'JK-!#M]Gp!#9SX!#9?$!'JK%2!'JK%2!'JKC2!'JK%2A!#8i+!#5A+!sL+!'>g%2!'D@5!sT6!'=t%2!'=t3!#97S!'=^$2!'=^~!'=^~!'=^g!#3A%p+03=!#37$!#97'8p+03!'=^7!#_^%p!#u65p!$3w6!#974!'=^h3!'=^:3!'=^H3EO4S8O!#972O!#97J!'=^a3!'=^-3!'=^A3!'=^A2!'=^+3>O2S8P!#97;!'=^43C!tP&Q8P!#97%!'=^$3!'=^52!'=^j3!'=^23!'=^&3B!tv$!#97~!#97~!#97~!#97=!#iTK!#97+!'=^-!#L3Gp!#9KX!#97$!'=^%2!'=^%2!'=^2!#85-!'=X%2F!#85+Q1qg02N0S8Q!sK&h!st%!#_S%2p+02EO!0p&&!42]&Q25Q!#M6%!#`#+!4-{Ap+!/L\%!#`7'!s$-S8RO4!{w%!tS-4Eg02O7S8SQ8RO1O1O4Q1!-jZ+!tN&S8TQ2D!/xa$mQ!u?+j!vD$!u?0G!u?>F!u?P!41??qg02P@S8U!tK0H!tK>G!tKPF!vd=VO1g02QGS8W!u}&kp+02Jg02RLS8XQ8V!vd$!w0+lp+02KQ4EQ8S!t}0I!t}>H!t}PG!vJ<!x@8HO2!x=%!#A4&!vf2J!tg>I!tgPH!tg=Q!v^+np+02MQ8X!tS0K!tS>J!tSPI!v<>!wn-!$}R$!wn6L!tX>K!tXPJ!wnAg02SV!ws3KO2S8Y!wv$S8!/-|%!ts$YO1S8[Q7PO3S8\!-t+B8YQ8[!-s5%8[!xo$Q7P!s7&7PO2O<S8]Q4AQ1qQ4c!s+,!t]2LO2S8^Q2EO3S8_!sS3!s+%8ZQ4cO2S8`O2S8aO2S8bO2S8!s:$dO2S8e!#@4$!t62!uO&^O1S8fQ1dQ7fO1S8gO3S8h!t9:\!t9&iO2S8jO2S8kO2S8lO2S8mO2S8nO2S8og02TAS8pQ4cQ8e!s+$ng02TjS8qQ4cO1Q!sB&d!s+$mQ!s=-8_Q8cQ8hQ8l!w+D^Q8!-x2&8fO2S8rQ2EQ8!-wO&8gO2O<!t:'b!s+$kQ!tQ2a!s+$j!s=3`!s+$i!th0Z!s:$\!s+$]!s@'O6!s$/f2O4Q8o!-{[1p+01!vV$s!-{^@36O4S8tO1O2S8uO2S8vO!-{a,8sO1S8w!-w928uO1S8!#Ee$3S8y!vUDsQ8w!vA'wO2Q8v!-{a%8x!-{aU8uQ8x!su'x!-{a$p+!0f#$8y!-{d=!$<k$z!ud%{O!-{E,8{O1!-{g,p!&KF&|!sK0|O1S8}!sN2PO2S8~!sN0~O1S90!sN11gO2S91!sN/9!#Hr$!-|bH3;!-}p%92O1S93O2S94O!-|h0!s7$!x'&G!s7'S95Q94!#x0$qQ1`Q94!-|h-95!-|hR3<!tX'6O1S97!sa$!-|n$8!/b4%!uY%8L!-|n938O!-|n]p+02^!-I/%`!/v#$2^!-|t0p+02`!-vk/!t0'!-|w+3?O2S98!-|w-98!-|w93AO2S99!-dV$9:!s{3!-uk+3@O!-|w299Q!-|w-!sl&O2Q9:!-uV0!s@&!/uG:3BO2S9;!tR&<O2Q1tQ9<!-}+3!sI&!-}+:3CO2S9=!sm&!/A@$Q9>!-uV3!sI&!-}+73DO2S9?!sj&@!-uf1!s?&!-}/73EO2S9A!s`&BQ9A!-ui1!sB+CeQ9C!/u%$2!-Au%!/tk,2gQ!/tk02g!x]&!xl&!s5'!w#-!s=,!-}A42h!-{,$9D!vv&D!yT0!-}A$!sK&!-}A42!-$y$S9E!vm&E!-}A5!sK&!-}A12!,xv$S9F!-}D3!sA&!-}D12!/C;$S9G!s3$!-}G3!sF+HeQ9H!zZ0KO2S9!/mf&!-}J23LO2S9JQ!-}J-9J!}\&Q1l!s3,!zr0!s;%!-}J:3MO2S9!/nJ$S9!t0$M!v}$L!~]0!zu$!/np&!-}M83NO2S9N!sp&O!w-&O!zu5!sI%!/p>73OO2S9P!sj&Q!zu3P!s`2!tL/PO2S9R!s`&SQ9R!zu3!sB'TeQ9T!-_G3!s%/!-}`1cQ5T!/je3Q!-{n7gQ17f4O2f2!s2&5O2!-{<-!/i{%!/i[&74!/iK-!-{&~!-{&%5z!-{&566!-zrR!-q::!-`G89O6S9U!s[;!s@=!su::O6!srU!s@W!-~lFsQ!#I3&!-cF%9VQ9UO7!s$/!vlD!/bUC!/cyD!-ykD!/]XD!/]'+Q9V!-t{v3E!s+$F!}3?!/X067!/X011qf8!s'+9!s518!#L8'f1Q7PO3!/Wl$!s$,Q1`Q3df3O2Q!/W1'8Q1nO!0V-$bf7Q6J!-up$Q1`f7!s/%!sM$!xX$!tS&!s+J!-ssM!-fh-!#5n$E!#Eq'30O2S9WO1S9XQ8gO3Q4c!#66/RO2S9Y!#58%Zp!$\q$lQ!s9+[Q9Yp!$_A$!-fc&!t-/2oO2S9\O1S9]f6fSp!$@#&Wp!#aM&ep+02fO@!-g<$!tq52nO2S9^O1S9_!vF$!-s\~!-s\3i3J8!-hd$0!-r~$Ji3K!s8'!-s2$Ki3L!s8'!-s>$Li3M!s8'9!s8$Mi3N!s8&!/V1$3Ni3O!s8'!-ih$Oi3P!s8'!-tL$Pi3Q!s8'!-tX$Qi3R!s8'!/T/$Ri3S4z10!-tr$Si3T4H!s4'Ti3U5cstr!su%Ui3V!s5$!t>%!},$!-uF0i3W2W!tn%WO4i3X3_H!-uG$Xi3Y2_H!s2$Yi3Z1!}S$3Z!-u^&1!/Rr9!sF=Q!#V}1C!#]Q%g02UHS9!0Au'r!#KG-2nO4S9aO2S9bQ1tQ9aQ1vO!$Xl0ip!$su$!#[-,FO!-`4;2!'vL%2H!,|R8!sF-!,\75p!%ci$!$\HC!sk,1m!sk,2p+01@!tjH7P!s]-fw!sZH1u!sZ+1Zfo!t6IT!uZ;D!uZM!&oR$I!sF=Z!uC/S!tgI!$`e8D!wCP!$L99D!$L9<!sk7e!u4/7!u4/S9cO4!sZ8h!sZ/!1H|1O2!s$9S9dQ!{M%!{k2oO4!{]$g02UeS9e!#HO&!t;$!/'D$S9f!/#C59f!/e?02JO2S9g!t;%h!sm'!#8J%2iO2S9i!sM&!sC&9fp!#dJ&q!/+F$2!/+F+9g!sf$!/+<,2!/+<,S9j!vp0!#j{$!}^0H!xy>k!uV+!}^9!sF,!}^:!'e\7S9k!sn<!}a4B!tmH!}a1y!sZH!}a1q!t6IT!u];!}aD!sk-W!t{/e!tGIZO2S9l!s],U!s]IaO2S9m!u%6!'pcE!sn/!}{9F!}{F!sk-!}{09!}{1n!}{/!sZ-!}{04!}{IQ9hQ!#:k%!sm$K!}U&o!}U/S9p!}X'o!}X2KO2S9qO!#;%0!#t#%!|I/I!wJ>l!tJ+!|I9!sF,!|I:H!wgF!sk,!|F4C!v}1r!tM=!|I0z!uIH!|I1r!sZH!|I:H!|IF!sk-WO2Q7!uC>!#;+/V!tgIaO2Q!#4A3!sF-!{b9G!{bF!sk-!{b0:!tg3!sW6!{_05!#:\JsQ!{=+!sp%L!{b&t!{J2LO2S9uO2Q9e!sS,M!sS&v!09E$9w!sV,MO2S9x!uT0!#y`%!{x/K!w8>n!t3+!{x9!sF,!{x:!'`}E!sk-!{x4E!{x1y!tM=!{x0|!uIH!{x1t!sZH!{x:J!{xF!sk-!#9C/h!tGI!|40X!sZI!#D:8I!wZP!|Y:I!|YF!sk-!|Y0<!|Y;!sW-hO2Q9c!|E?zQ9wp!$?v&PO1Q!5Kt%g02VAS9{!s}+!sH%O!{[0M!tQ1S9|!u0/3!'br%2O!{^,S9}!sI:!{a:L!w,9S9~!sn:!{d4G!ts2:0!tP;!{d0~!s]31!t?;!{g0v!s]32!t<;T!uf;!{j7S:3!sn;!{m0j!tM34!s];!{p0Z!s]35!s];!{s9!'hp9S:6!sn;c!sn;!{v7S:7!sn;!{y0>!#5?/:8O4S:9!s]8!|#$nO4S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:Ep+01VQ9{Q9}Q:Dp+01R!s4$~Q:Cp+01NQ9{Q:0Q:Bp+01F!s4$1Q:Af}!s1$2Q:@fu!s1$3Q:?fq!s1$4Q:>fi!s1$5Q:=fY!s1$6Q:<fI!s1$7Q:;fE!s1$9Q::f=f8!#k9$!s$5pB212uS:FpB012wQ9xQ!s2'f0O!0=J$u!s+$vf0O5!sL'j!#Do%8!$2T':G!wC$`Q9o!z`$O!#NM,L!#NM+q!#NM3K!#3m&Q9sQ!sl,tp!#<D$!sl,M!sl,u!sl4L!sl,!tg$9vp!$%l%:H!si,N!si,x!si4!5E7&9zQ!sZ/O!/Uz32NO2!sd4N!tM/p!$|>$jO2S:I!sa0O!sa6OO!$Lv%9|Q:EO2Q!sZ2P!sZ6P!ub-!sL%QO2S:J!sO4QO!#3b02!s;$!#7G/O!#;$<32!{t&Q!#?|8!sF-!#7A9N!#;HD!sk-!#7>3I!tjH!#7;/p+01A!s]H!#7;0x!t9IT!u];D!u]M!#750l!tGI!#72/\!sZI!#7/8M!wZP!#7+9M!#?|D!sk/!#7%/@!#?|9!sW/!#IW/;!sW1O!#@89Q!{g6R!$RM$5p+02U!#@I+Q!#@D-!sC$T!{{0R!w#>!'d0%2T!#@A,:K!sI:!{~:Q!#;S:L!sn:!|%4L!#<}2M!tP;!|+3D!#;H0NO4S:O!tE;!|20{!tB3P!tB;T!ul;!#@G8Q!sn;!|80!#gW1S:R!s];!|;0_!s]3S!s];!|>9P!wr;T!sn;c!sn;!#@G8U!sn;!|D0C!u=3V!sZ8hO2Q!#@d$WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2S:a!|;$1[Q9{Q:KQ:ap+01W!s4$LQ:`p+01S!s4$MQ:_p+01K!s4$OQ:^p+01C!s4$PQ:]fz!s1$QQ:\fv!s1$RQ:[fn!s1$SQ:Zf^!s1$TQ:Yf!#A<$UQ:XfJ!s1$VQ:WfBf=!#@D?spB012r!s+$t!#@''!s<%u!s6+t!#@['5!#@[8p+01V!#@x%!1?y$yp+023O5g02V\S:bQ9dO1S:ceQ:cp+02AQ:b!w@+2j!2lC-p!#gX4O1g02WoQ1XQ2!0Wk%O2S:dg02Y8S:e!#~K%4HQ9i!||%9iO4Q1XQ:dQ!sE+!xL%J!'-4$9l!sG>[O2Q9mO4Q1[Q:!u/$f!$Nu$S:gp+02kO2g02YXS:hQ!s8&!s=%3g02Z\!uL&l!sL$[eS:i!s8'!s=%3g02\i!$l2$g02^CS:j!$lC%2jO2S:kg02_P!$m10cO5S:lQ2kQ2lQ2jg02`X!$m>$O2S:mQ2mQ2ng02acS:n!$g%-f0O4!2Mr/0O4!$CG-!sF%[g02c0S:oO1O4O6!t]+Q:lf0g02d:S:p!t`05nQ2cg02eE!$o&4g02fQQ:og02fi!5c5$O7Q5nQ!sj:h4!s=013!$jm-!tN$i@f2O1O5i3[1dpB013[O5!0vT$jL!vH2!/gt$0000O8!s-'i3\2a0i3]1ai3^1g!$c<$3\!$c<%3]13^S:qg02kU!w?6rQ!s%$i3_2bsi3`1ki3a4code!$fe$P00041113\2013_13`1013a1013`!t|%p!%O4'!$r#~!$r#~!$r#gGp+03Fp+03Ep+03!+RP+3@p+03!+RP7!%+c%p!%?85p!%S/6!$r#4!+RPh3!+RP:3!+RPH3MO4S:s!$r#1:s!$r#J!+RPa3!+RP-3!+RPA3!+RPA2i!$2l+FO2S:!--j;2!+R]43K!tP&Q:!--j%2!+R]$3!+R]52!+R]j3NO4S:u!$r&0!+R`&3J!ty$!$r&~!$r&~!$r&~!$r&3S:v!$r,+!%6_K!$r,+LO2S:w!$r0+!$rkFp!$rXXOOS:xp+02!+Ri%2!+Ri%2!+Ri,S:yg02l_Q2dQ:jQ:kQ:lg02n;S:zQ2j!z1$`g02oLS:{!#>i$!}/%O2S:|O1S:}Q2cg030YQ2jQ:mQ1!5v5$g031kO4S:~Q:}Q18Q:|g033QQ2jQ2cO2S;0f0Q2`Q!s}1Q!s=$!tJ%2`!s%$ag034_S;1O2S;2!#A5$;3!tD%62!#>P$Q:mg037Lg038gg03:Dg03;eg03=CQ2lO1!t2$n!#;W$f1O3Q2zQ:{O1O2g03>[!sE%!$[B%g03?o!s,$AEg03B[g03CoQ2mO!tQ$4Q2nO6Q;3Q2`Q!t_$Q!uB'2aQ;1Q;0f1Q6SQ;0g03EBS;5g03E`S;6f2Q3EO2O1!uX&!#>A%3F=!u:%f6O3Q5ng03GNS;7!vJ%Q:e!#;b,Q2z!s1$g03H^S;8f1!0,]$O!1S'%O5Q!s_9g03IoS;9Q2af1O2Q;8!0x<$O4O3n!00c$0020000i3b1pi3c1si3d1z!#>l%b!#>l&c13di3e2r2i3f3ret!sG&e!sG'b13fpB013eO5!sc22013^Q!uPAQ;8Q;4g03JQ!tl&1!}N'21!sr%!}A&;:Q!#Cu0p+032!#Cx0!s9'!$`D12!#F_%oO1O4S;;O6Q:qQ!#@y&!#@fE!sj$1p+031Q:vQ:yg03KhS;<Q1SQ2p!%4X/!|g'!xd&!|A$Q:~Q!u6%8D!t~33!t~53!t~/!t{W3O1S;=!u,$!#Bb~!#Bb~!#BbgHp!#Bg0!#Bb+!#Bg$!#Bb7!#BgP!#Bb5H!#Bb7S;>Q!#BeRN!#Be':u!#BU,S;!#?b$!#Aq6NO4S;@!#BX1;@!#BX'S;AQ!#B[@P!#B[>S;BQ!#B^DL!#B^-K!#B^&S;!$]w$!#Ba4MO1O3S;DQ!#Bd<j!#Bd+GO2S;EO4S;!#AK$!#Bg4iO3S;!#Ab$!#Bj,L!t\&Q;!&Af&h!~3%If3O5S;HQ!#Bm0hQ3hO4S;IQ!#BpdO!%5q2L!#Bm&K!u#$!#BmKS;JO2!s$CpB!#Bp~!#Bp~!#BpBf0O!12+$MS;KQ!#A$Ag03M2S;LQ1KQ1d!/lR0!s/2G!/nS6!/nb4;Q!2?R&S;M!/m2,;N!s3,!s9'O!s95Pg03MUS;QQ1KQ;PO2O3S;Rg03NHS;Sg0!|3$TQ;LQ1IQ1dQ3sO1S;UQ;Q!s7&!s{$2O3!sI'n!sA-N!sA-:!0:d$;V!s@$MO1S;WQ;QQ;VQ;W!tE%XO4S;YQ2QQ2ug03O`S;ZQ1CQ!s+@g03PM!3Q9$;[Q;9Q1C!#ET$2Q;[O4!s8,aO2S;\!s;2fO2S;]!sv'!sf-Y!sf&S;^!sV/jO2S;_!tT1!s\-]!s\+`!s;%Q7lO2S;a!sR6U!sR+bO4!t2/!sX$c!uf7!sd-_!sd+d!s;,dO2S;e!sT6W!sT+f!t8/hO2S;g!t2<[!s\+h!uD&1oQ1BQ5YQ3r!xI$2S;i!s_6S!s_+j!#cw$Q2{!x4=!s_-`!s_+k!s;,eO2S;l!sT6X!sT+mO4S;n!s@,iO2S;o!t5<\!s_+p!wm'mO2S;q!sR6T!sR+r!wm1kO2S;s!uGB^!sd+t!t8&:wO2!sO6V!sO+u!t3/gO2S;v!t,<Z!s\+w!s;,bO2S;x!sT6R!sT+y!#hX&S;zp!%{C+!/z,,GQ!/yJ+S;{O2S;|p!#O&9;}Q4NQ18Q1LO1S;~!t@$LQ;RO2S<0O2Q1kQ;~g03Q:S<1Q1SQ7qO2Q<0O3dQ4NQ6Sg03R<S<2O2S<3Q!1CW%3R\S<4Q;RO1Q<2!sR&!#Ow%3S\S<5!#NK$<6O1S<7Q;9Q<6Q:eQ!s?$Q;YQ2QO4O2S<!$fV%<7g03THS<9!s{&8O3dg03U9S<:!#3Q$UWS<;g03V_S<<g03WDS<=Q;VQ;XO2S<>O2Q1CQ1kg03WlS<?Q2pO1g03Y4S<@Q2pQ2u!{O=!s+%yQ;x!#44%vQ;wO4Q!y\,tQ;aQ;u!w`$<A!x$,mO2S<B!sL'nQ!{B,!{#&f0O2S<CQ!zc%!}#E!#5^$S<DQ;]Q!#59$!#5+'`Q;qQ!#4C&!#461!#3s%!#VN+MO2O2Q!#3]$!#3P'h!u0,cO2S<EQ!~g'S<FO4S<Gp+02Qg03Z<S<HQ1BQ7q!zA&2QO2S<IO3!zV%!z+%n!#F5,2Q!w08<AQ!v@<i!v60!tQ%J!tQ$Q!{<%!t68S<KO!1IV$0Q!y6$!|3'bQ1nQ<>!up$!x|$Q!xw&!th,!uX&!t,?Q!t,-4N!si2;}!t+%!t?+_!v:$3O2S<L!tJ&g03ZaS<M!t\+6g03\3S<NQ;TQ!z}$\[S<OQ;VQ1BQ;XO3O3g03]FS<PQ<<!{=&3!s^$^PS<Q!#PJ5!#Nr~!#Nr~!#Nr]!#M+2!#LI$!#Kk$!#K24!#J`$!#JG4!#J$-!#Io$!#ID$!#I2$!#LU$3C!01w0!s%F3p!#CJ2!s$3S<RO!3c^7<RO2O2S<SQ!#I#~!#I#~!#I#rQ!#;D&!#:z9Q!#Hw8;!s5L!s;'7dO1S<T!wk/UO!x4@O1S<VQ!#He$<VO2O3S<Wg03_]S<Xg03`IS<Y!#He+1fO1S<Z!#HJ+!t-$!#He8!tV$!#He+3sO1S<[!zH,!2^1&S<\Q;QQ<[Q<\!tO%]O4S<^!#Ho$!vZ+6S!#<%$a;S<_Q1BQ7lQ23O3S<`!#?<5!v=81GQ!0:6&S<aO1S<!#LA&<cO1S<d!v2,eO2S<f!t#4!wA-7oO1S<gO1S<hO1S<i!sc,jO2S<k!#bL0S<l!xj8O7Q4NQ!#@['<WO2S<m!#@[&Q!#@V$;|O2Q<mO3dQ!#@F&Q<4Q<W!#@A-!#@%4!vb$!#@%$!%CB%<7Q<9!s^&n!#?|$ahS<oQ1C!#9K,!#:R$!&rF$!#9J7!{=$O!wY%Q!wT+<<O3Q!#<U$;|Q<OQ<[Q1BQ<]O3!s?0I!#e`/101Q<lg03c2S<pQ<`Q;{Q<eQ<jQ2!y+%]!%I,%!w[%q!s4'jO2O9O4Q<`Q6S!#Cf$!#@,$r!v@'`f0O3S<s!s3$sg03d@S<t!#c@TG!#c@27O4Q8z!#c0`!+<W$36!#c,~!#c,~!#c,gL!#[N&3J!#\}$!#c,'!#~y$!#c,7!%rB,p!&+g5p!#cA0!#c,5L!#~ihR!#~i:RO4S<u!#~lF!sP$!/fH2<!/fHJ3T!#~laP!#c4-O!#~lAQ!#~lAnQ9!,R>;2m!#~_4P!tC&Q9!,R>%2l!{y%M!#~_5l!#~_'<S!#bm_S!#bm2P!#bm&O!#7>$!#~\~!#~\~!#~\~!#~\2!#@i,!#Q?DbQ;l!#Q?%_Q;`!#Vu-nO2S<w!#Mp&DQ;aQ;^!#XM/30O2S<x!s~7[Q<E!#Pm%yQ;gQ;hO4S<z!#PZ,dQ;iQ;f!#QaHe!sr&{Q;oQ;pO4!#ON,kQ;qQ;m!#Z70oO2S<|!st:!#T%$S<}!#R#2!$VP$!#T>4]!#T>%O4O4p+02T!#<L$f1Q<fQ!#?32p!+:K${p!$8z$!#4r+i3g2B!~^$3gf1!#;N'Q6TO3g03eAS<~Q!#;IU!#3~16!#ys46O4Q8t!#;Y`6!~^%!,J>~!,J>~!,J>g!#;T-p+03!,J>+3Dp+03!,J>7!#;TLp+03!,J>53!,J>h3!,J>:3!,J>H3QO4S=0!#;V1=0!#;VJ!,J>a3!,J>-3!,J>A3!,J>A2m!#w^+JO2S=1!#;c;!,JK43O!tP&Q=1!#;c%!,JK$3!,JK52k!#;c[<!$;11!,J;&3N!#<c%!#;S~!#;S~!#;S~!#;S^r!#9_&!#9\8a!#9\&!#9O1<}!#fD8i!#9+'!#:}2!#;O2q!#;O%Q!#<^'!sN&D!#:@2!$jF$!#f'4l!#f'%!#:@&SQ<fp+02R!#:#%0!#3@/!%y;%!1k]+7k!#b<%7lO2S=2O3S=3dS=4Q=3Q<:Q17Q=2Q17!#:S%;6f0Q<LO2S=5Q6T!#cI$3df1Q7kf0O6!sM+Q7k!sN&6!sN$!tH&1nO2S=!4?\%Q1nQ<LO3S=8dS=9Q=8!t@&<L!t@/!t%%2S=:!t@11n!t@4!t,%;!t@%!$Uq%q!u1,1!sn%<!sF&kQ17f2f1O3S==!#4B$S=>!s>&1f0O3S=?!sd,2f1O2S=@!sd$S=A!$>2%=A!sX&3f!v\$B!s>%g03e`!t@%f!1D$+0012!s-%!$8U$Q!s+$RS=C!t}&=>pB1!s>$1!s>$Df0!uO%!tu%E!w}-nO3S=F!%x|5hO2S=G!%x|%92O2S=HO!%xY,=GO1S=IQ95O3S=J!%xAB=GQ=!2rw&=IO2Q=H!%xA%93!%xAU92Q9!x}'93!%xA+dO4Q=JQ4TQ96O!%vY&97!%vy1jO2S=KO!%vy,=KO!%vyM>!1t],=L!%vs1!s7$!vE&G!s7'S=MQ=L!$c=$qQ1`Q=L!%vs-=M!%vsS?!1t]5!#:3'9O2S=!%ip%!uZ%=N!%vz:;O!%vzaa!$l2$1!%vz&a!%vz4c!%pL/!t0'Z!%tJ'!wn&;O2S=O!%vp/!%s\&=P!sd3s!%tA+!%vY'?!%vY+9@O2Q=P!%n]1?!%vQ49!2ch%9B!%v94A!%v97:!1rN%=Q!u1%=Q!%n53!sI&!%v+/;E!uc&!%m}/!s<'!%ut7HO2S=R!sG%=!%mz2!s?&S=SeQ=S!%uq%!%s[&!%uq,j!%uq+9FO!%ug&!%sS$!%ug3!%sj&!%ug,9G!v?&G!x40!%uZ%!28B%!%uZ4!0V]$S=T!vC&T!%uZ6!0W&%!%uZ1m!yh&!%uW2m!sT2!t7%!2mL$!s0$!%uT4!2mi%=UeQ=U!yK$!%ro&!%uG&9P!%u:+9!x@$l!%rZ&!yS2!%ro&!%u2,9S!v:&S!|R0!yS$!%ra$!%to;QO2S=V!%d`$=W!vC&W!y`4!sI&!%t5+9Z!%tW2Y!sH2!t4/SO2S=X!sG%=X!yX3!s?%S=YeQ=Yp-0Q!1Ti3!%s5$!%s/C!%re?!%nu$kO2S=Z!2M</!%lp'!%q392O6S=[!%m#@3Ep-0Q=Ff!7_,%!%iS$f0Q6Wf!w%$\!sR$aQ6W!1\$~!1\$73J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$!u`$!%e`0!s+$g!t--!s26!#Fu$3gQ!#Uw'<2O3Q!#Bj:=5!sF$!#B`8=6!sc&!#B59=:!sc1!#B'/=;!sc%!#Ax1=<!s=%3MQ==!7d&'=]!s7$?O!#X#&=@!sM$S=^!zp&=^!sH$B!7ew+3f@!#AQCO!s+$PS=!1hb&=!1dY$O!s+$PS=`Q=E!t#$FO1!$'%%<;Q<<Q!$1&%LQ;VQ3h!$>e%3hO!tc$aO2S=bO!$'B&1Cf0Q7m!$&j&S=c!sq&23!sH+Q<;f0Q!s[$!sP,!$+C5=!2:B$=cQ4NQ!$8e%!sG,<L!sG&S=dQ!$'>$!s6$6!t3&=d!t+$e!tB+Q23!tC,e!$'Y$faS=eO6Q!$'l&Q!$'g'=aO3O3S=fQ!$'e'!s9$!t,+fQ7mQ1CeO3Q!$'r7!#p|AK!#\I2=!$U>4=!$U>b=!#ST$<!#\Y~!#\Y~!#\YgRp+03Qp!#kR'!#\Y+!#\s$!#\Y7!#\t$p!&]1%3!$qN,p!#qR5!#\Y5R!#\YhX!#\Y:X!#\YHXO4S=g!#\Y2g!#\YJZ!#\YaV!#\Y-U!#\YAW!#\Y@34Q=V!#\L:33!#\L4V!tC&Q=V!#\L$!$`3&S!#\L432!#q1jY!#q12V!#\\&U!tv$!#\\~!#\\~!#\\~!#\\=S=h!#\\BhQ;s!#\\$<xQ<y!#pf-4O2S=i!sU1[Q;v!#nv$=jQ;aQ;d!#qB06O2S=k!t77[Q;o!s`&lQ<wQ<D!s^/2O2S=m!sX4!#rt$S=nQ;iQ;`!#\H$S=o!#q`B_!s^&pQ<|Q<}O4S=q!t;,3O2S=r!s[4]!s[&sQ;qQ;t!t9%t!s],5O2S=u!t@:g!sc&v!#^j2!28{$;kO4S=!$LI+31O2S=!#tc&<{Q;cQ;p!#^z-ZQ<kp!'G'${p!&sc$!$7q?!$7\4!$Yj?3g!$7F,=y!s3,!s9'z!s95{!$7l%={!#@M$|Q;SQ!$YI/eO1S=}!$7G+!sl$!$7b8!tB$2O3Q=aO4S=~!$72&!v/$!xP/=tQ!w<+=wQ!vS0q!vS-S>0!vV%!$7Q4!$68,>1O2S>2!vx8!$6#1=|O2S>3O!$6#0<kO2Q>3!$6#2=|!$6#@!uW$O4O2S>!&Rl%!$6#$!s^$>4!$6#$ggS>5!yT$CQ!$NCJp!yQ$[O4Q=xQ<{O4!vL-v!}Y$k!}Y17O2S>6!sI'qQ!{p+=s!|t$t!vm'7!|tC!#3?$S>8!#3B'!#35'=j!wc$dO4S>9O4S>:Q!~u2=l!|83W!|8$<DO4S>;Q!~l+=nQ<C!~[+!|'%[Q!x1%Z!x1&8!$91-i3h1tpB013h!#E@$f0O5!#E>%=hQ!y='!xs:!$A`K!s8D!}<'6:!z8%!3w9$>=!|a->>!|t3!s$3S>?!}+&>?!}+$>@Q<Xg03i1S>A!|f&7K!|f,!sy$!}%,!}D/!tI$!sA&!$A]'7!1p&$>B!$AX%>B!t5%CO4S>D!}L&!vR'!$<}$;5!$=$&mQ7mO3O1S>EQ!$@Z8GQ<hO1S>F!uG,GO2S>H!$@J1>I!}IG>@O2S>J!}I2>2O2Q>J!}I3>@!}IA!uT$!}I%K!}I/!s^$>K!su$!$@E0!zO%!|#/!{>/!zs2;q!zs3!$@}$!zr8pB!$@},>E!$@Y%>2!$@r+>C!$@r,>2!$@r6>IQ<pQ>EQ>1Q<eQ>G!$@m%>CQ!$@b'>G!$@b%>E!vE$!$@X&>Ef0O3S>L!s3$L!$+0V8M!#NU2A!#NU4A!#NUbA!#E]$@!#NU~!#NU~!#NUg!#Hl$p+03Tp+03S!#NU+!#~T$!#NU7!$}G2p!#Ni?!#NU5V!#NUh\!#NU:\O4S>M!#NXF!sP$N!#NX1>N!#NXJ^!#NXaZ!#NX-Y!#NXA[!#NXA8!#e<+UO2S>O!#Ne;7!#Ne4Z!tP&Q>O!#Ne%!$58%W!#Ne56!#Nej]!#Ne2Z!#Ne&Y!tv$!$+C~!$+C~!$+C~!$+C`dQ<|!#Cl%iQ=j!#CV-8O2S>P!#9z&8Q;aQ<y!#Cy0:O2S>Q!s~7[Q<B!#CL%RQ=mQ=nO4S>S!#:s+=lQ;iQ<DO!$@pF<w!sr&TQ=rQ=sO4Q!#E@+pQ;qQ<}!th19O2S>U!st9!#FV%S>V!#DX2ZO2O2!#Fk5q!#Fk%!#<`&^Q!$@p,!#?Y2p!'Z=${p+03;!$@p0i2B1pB113i!$@p'>E!$'/$!$@kg@!$@k4@!#;q4@!#;qb@!~i%?!#;q~!#;q~!#;qg!#;l,p+03R!#;q+Np+03M!#;q7!#;lKp+03>!#;q5U!#;qh[!#;q:[!#cHH!|M$W!#;n2W!#;nJ]!#;naY!#;n-X!#;nAZ!#;nA!&rr,TO2S>X!#;n;6!#;n4Y!tP&Q>X!#;n%5!|'%V!#;n55!#;n[>M!#;^0Y!#;^&X!tf$!#;^~!#;^~!#;^~!#;^`t!#9j&!#9g8a!#9g&!#9Z1>V!#X|8i!#97'!#;02!#;Z2q!#;Z%Q!#<i'!sN&8!#:K2YO2O2!#Xm'>9!#:=+]!$@m%\!#9|%:!$@m5!3DK$k!s1%!$@m&mO2S>YO3S>ZdS>[Q>Z!#|D%>Y!#|D+;5Q;6f0f0O2O1S>\!$?W,S>]f1Q3h!$?Z-5Q;6Q3!4I[%>^O1S>_!$>\$>`g03icS>aQ>`!#;U&^!#|F$>b!#|F%>bQ>`!#|A'j>S>cQ>^!{R$4Q>bQ=_Q=`f0!t0%f1O3S>d!3sj+!tF%3S>eO1!$>C421O2S>f!'8AAD!'1u%>gO2S>hO!$>c,>fO1S>i!$:r2>gO1S>!3Bn$3S>k!$>{B>fQ>i!#SN&iO2Q>h!$>{%>j!$>{U>gQ>j!su'j!$>{+mO4Q>k!'8>>EO4S>l!ud%m!$>~->mO!'8>23O2S>n!sK0n!$?KNG!$?K,>o!$?K1!s7$1!$?K,>oO2S>pQ>o!$?K,>o!$?K->p!$?KSH!$?K59;!$3T%O!$?6/9?!$?+`j!$?+1j!$?+-=TO!$>z4I!$>z/IO2S>q!$>z0K!$;g$>!4,U1Q4sQ9J!$>z2KQ!'6U/!sb%O2Q>r!$8U1K!$?&41lQ9N!t;&sO2Q1tQ>s!$?54N!$?579P!s`&t!uD%>t!$8S3!sI&!$?5/9R!$?56!s<'!$?5-=V!$?$%V!$8N2!s?%S>ueQ>u!$?$$32!$?$33!2q=+!$=7$33!$>H%!$<p$!s5+!$?20!s=&!'5s434!$='$>!346%>!3466!sK&!$??435!sd&!346%>!3466!sK&!$??136!$??8!s>'!$??037!$??&37!$??3!sC&S>xeQ>!346/3WO2S>y!$?L1!sD+XO2S>zQ!'5m->!33$$!vm$!s3,!z2/!s;&!'5m;YO2S>!34%$S>!48i%>|!$?y3!sI&!$?y;ZO2S>}!sm&~!v}&~!zL4!sI&!'5j8[O2S?0!sG%!zY1!s<'!$@67\O2S?!4'<%?!4'82!s?&S?2eQ?2!$@6^!3rFU6DQ5uQ6D!'3v&!3+>+!$@%H>e!3]x'!$@20Q!$@%~!$@%~!$@%;i!t--i!s8/!#Eu$3iQ!#U&'<2O3Q!#Ax:>\!$?>,S?3!#Aj2>_!#A;$?4Q>aQ?4!s='^!#An$?5!yT&?5Q?4!s2%g03j_S?6!#AR+?5Q=CQ=DQ>dQ>eQ!%i,VO!#VK2EO4Q>l!#V;`EO1S?7p!%%Y$!#V>~!#V>~!#V>e!#e8$p!#O&&W!#V>+!#VN$!#V>7!%,K2p!#kE?!#V>5Z!#V>h`!#V>:`!#V>H`O4S?8!#V>1?8!#V>Jb!#V>a^!#V>-]!#V>A_!#V>A<Q>{!#V1;;!#V14^!tC&Q>{!#V1%:!#V1$[!#V15:!#jyjaO4S?9!#VD0^!#VD&]!ty$!#VDkS?!#Uo&!%F\~!%F\~!%F\K!#VD?<yQ=r!#VD$>PQ>8O4S?;!#hr+<O2S?<!s^1[!#kV&S?=Q;aQ=j!#iN0>O2S?>!t@7[Q=!%'@%??Q=kQ=lO4Q!#kc'>RQ;iQ=nO4O4S?@!#k8C=m!sr&AQ>6Q=pO4S?B!tU,;O2S?!#WA'TQ;qQ=sO4S?!$<'/=O2S?E!t/9<!t{'F!#W~2^!z6$=v!#YT->VQ;qQ<{!#X2$S?GO4S?Hp+02bQ>!s-$a!#X:%?!$0>D!$/x1!s+$7b!$/A,?I!$/T3?J!$/T%?JO2O3S?Kg03kAS?Lg03kmQ<2!$/>%!%J@-!sn$!sT$M!sD3<Z!$/W&;V!$9u%!s/$!sU%NO5S?O!%km'lYS?P!sz$CQ?Mg03mI!sv$!9#h$G!2}3$?QO1S?R!t-$DQ?R!sp%SO1S?TQ?HO5!vL%!$9{4!$/i+O2S?U!vk8!$/U1?KO2S?VO!$/U1HO2Q?V!$/U2?K!$/U@!u_$O4O2S?WO!$/U,!s^$?W!su$!$W_&7l!$W_%?NO2S?XO!%[e3?!%cC$nIS?YQ1FO2S?Z!sD-g03o2S?[Q?ZO1S?\Q<?!s1&]Q18Q1M!s7$\O1S?^g0409S?_!&R_%@f0!4DD'4S?`Q<@Q?\g041>S?aQ?ZQ:eQ!tC$g042ES?bQ!w|042nS?c!w|$Bg043YS?d!s1%4BS?eQ1Dg044`S?ff0O1O4O3S?g!}Z=!s+$=nQ=u!#3h%QQ>RO4S?hQ!#3#'??Q;a!~h$!}M/@O2S?i!~V:!#4^$S?j!#4a+kQ!#4T'?=Q;!#xv$O4S?l!#3MDi!su&mQ>UQ>VO4S?nQ!~r+?FQ;q!~I$S?o!tq/?O2S?p!st0?A!#3/2`!#3/$pO4Q?CQ?DO4S?q!th%rO5S?sp+02d!$4H&HQ!%cy&cQ2{!{u$!$2S$!&S<$CQ2WO2S?tQ:e!s4%f1!x],Q1[g045`S?uO1O3S?vO3O2Q6SQ!y=$6eS?wQ1S!y8-3g047mS?x!yd&yg0495S?z!s6&{!$9^1?|!#Ge+21113_01!yx$ZQ!zl$Q?Zf0f1i3j<access_valuei3k?!s6%ed_ranges!sn$3]!$ab$13j13kO2S?}Q?z!{Q&~Q?x!s1%@0i3l6repor!6>h%K00031113l0000Q2`!{9%!|Q'f0!$9l+?YQ1Jf1f4i3m1ci3n6c_regsi3o7c_f!s1%p4c_pci3q6c_fcsri3r!sM$svn0113m00015013n13o13p13q13r!t%+3!sKCCf1f2!sKCLf1f1!sKC8Q1CO1f1f0!sP>f0!$CW0s6resul!&;#&s!#>w%3m128S@1Q?z!#4#$?x!s-$!w%2s!w%$!vn,!#34+Q?T!|e=!s+$<{!|k'!|h+@2!|h1a!|h$O4Q!|X+?BQ!#=L/iQ=s!|?$@3!~%5!~V3q!~V$S@!sx$!#?i0??!}R3_!}R%!#?j3q!#?j&@5O4S@6O4!#:7$cQ!#9p$!5FY%3@!w-/S@7!$gx:7kQ?X!t:$!#8V3!#8F/Q?\Q!#81'?^Q!#7e&Q!#7`0Q?bQ!#3>&!t_%!#330!~V&!}c8?}Q?~Q@0!|V8!xzJ!u_,g04:=!#9p%?Q7kQ1XQ1EQ?SQ1[Q1EO1O3S@8p!%GU$!4<P'4;JQ1SQ7kQ@8O3!4<U$!#\;D!3_8B<Q=Z!$u%&!#[V9!#`C%7kO2f!4'3$a!4r:%7[O2S@9!4r:+7[!#`O$1n!9KO%!sH%!'xt1S@;!4rE/7[!4rE3@<!4rE/!sh0!sF$=!uqb{Q17Q=Z!4E'+!9C4%3Q6<Q!3`^$79Q1BO3S@>!v?G!zn$!sn+!u$$!vL'pB213G!s+$H!sR,!'`a&Q@8!#ne$!sZ$eO8g04<S!y53!&lz$!#9w$!sX$S@?!&gO+S@@O4!|N$8Q1MO1S@!#<@$Mg04=YS@BQ@?!t1%A!|XN!#8_$!|W9!#4~-!#@XCsQ=k!#4~$?CQ>T!#4e/AQ;aQ=p!#@U0AO2S@!#40'!#?<1i!#5R%!#@0D!#Au$S@D!#Ax'@E!#Ax0qQ=lO4S@FO4Q!#An1?j!#5O2aO2O2Q>8O4Q?<Q@!$8C%!#5;$e!#3Z%d!#3Z'B!#?g$!#?\,Q7l!#?]/Q!#?X$!#?U+Q?w!~A$!sM,3Q?yQ!#?72!#4Oy!#:K:?r!uY%!#65-!wk$!#7n0GO3i3t1opB013t!#7s%?TQ1!%}z8!t3-f0!t2IQ@GO!%~25@7O2Q!#HL&Q?d!s+$eQ1DQ?fQ@8!#H>$g04>^Q?SO1O6Q!#In+!wY0g04?l!s@,kQ@@Q27Q@?!}/+7lf!tI$18!}/$!y7$YQ@?O2S@H!#LO$!sA&g04A:S@I!sj%O2Q@HO3eQ4NQ2W!4hO+Q!$$C%!s6%g04B@S@J!}c%!sT%1Cg04CDS@K!#3=,!sb$O1S@!%<^&CQ7lQ@LO3eO<O6i3u5ROimgpB213u!#<@+=2!#<@&<M!#<M'6!#Gl%7l!$|;+?N!&$|$4DCS@MQ7l!#NV%3O6!%#P;!#QV$!s/$O2O3S@NO2S@O!#=U'!#HX$1CO2S@P!{z&1Cf!/;h%Q1_!wx$SO2O2S@QO4!sI+!sG&?RO2S@RQ@!}~$S!xx'S@T!%$@2!t,-!%$I$!tT$!sz$!s^,!%$N5@!%JB$@TQ4NQ@PQ@SO!%$N0!sG%S@U!%$N%!s6$6!tA3@U!t:,e!t^5Q23!t_2eQ<<Q!%$e9@!wP$S@V!%$e+!s9$!tD5V!sw$S@WQ@SQ@P!%$vY!#ed1F!$Dd4F!$Dd4F!$DdbF!#dT$!-wm~!-wm~!-wmb!#<,@!#:n';9Q1Cf6O!&H&-f<!&?=&@X!s8&AO2S@Y!s]2p!%B1%@Z!sT&!&HW-3YO2S@\!t>8p!+4~%@!$tY%@^!t5&@O2S@_!sT6DO2S@`!sT&a!#=o0[O2S@b!uU?:!uF+c!s],SO2S@d!t:6FO2S@!%iZ%@!&H+'fCO2S@!&H%;3JO2S@h!s\&i!sZ&>O2S@j!t]38!t]+k!#?ZG!s\%;!s\+l!tD,TO2S@m!t]6GO2S@n!sW&!#Xz/XO2S@p!u><KO2S@q!s_&r!tJ&?O2S@s!t`39!t`+t!wX1ZO2S@u!uC>p!+9r%@!$|s%@!$yH%Q2xO2S@!&Fi53EO2S@y!sU&z!w\+BO2S@{!t3<IO2S@!#j@%@!%mx%f=O2S@~!uD37!uD'A0!#Bc%4!#u]'!/#~h3!/#~+?9!#uMFaO4SA!0lQ2A!0lQJ3cO4SA2!#uP_!/#q-3!/#qA3!/#qA3=Q>!1KU;3!/#d43_!tC&Q>!1KU%3!/#d$3!/#d53;!#uPj!/#d23!/#d&!#w0$<!%12~!%12~!%12~!%12>A3!~g6!#\j2!~[$!75C%!#C>%f0!vA+0!#H3$2!#]7,!#\p&@6!$KJ$!#[W;!%,=E;!#rQ9!s%-?QO1O1SA4!#r>%A5!#rQ3A6!s957!#rd%A7O2O3SA8!%,@/!${5-!sd$!%,88!t:$2O3Q@NO4SA9!%,8/!vsD@RO2SA:!#jT$A;!v\1!sd/!#`N1A:!#yC&?>Q@5O4O4SA<!w1%!${f5!${i$gO1SA=O1SA!$~O'SA?O2SA@!#`<9!#s-/A8O2SAA!#s-1?UO2QAA!#s-2A8!#s-@!vG$O4O2SAB!#s--!s^$ABO3dQ>5Q@PQ@P!%,{>!#p-29!#MU$EN!zp$C!6;:%!#pB%?iQ!#oL6!#Vl2!w_$32!sh1!{A+!#nS$!#Qp$!vV%!#Qp7p!%+H$@WQ@S!%+H,A3Q!wm'!w;:!%+HH!s/8G!s81;Q!%+;%A!9~},SA!9~sCSAE!|#'E!|#%FQ<XQ!%+6'!#{[-!st$!|#,!|B0CO!%+61A4O1SAG!%+1%AG!t'%HO4SAI!|E&!v;'!%+11!#Ok$3O1SAJ!%+16GQ!{9/KO2SAL!#qI1AM!{JHFO2SAN!{J2A@O2QAN!{J4F!{JBI!{J+O!{J0FO1QAO!%+%;!{G>A:!{3H!#3P&!zk-!%+E$!zj<!%+E'AJ!#Ut%A@!%+E+AH!%+E,A@!%+E6AMQ<pQAJQA?Q<eQAK!%+E%AH!%+E+AK!%+E%AJQ!%+E-AJf0O3SAP!s3$P!$obeJ!#Q|4J!#Q|4J!#Q|bJ!&y4%!#Q|~!#Q|~!#Q|y@XQ@YQ@!&r$-3]O2SA!$xl1!#J%,PO2SAR!#IY%SQ@_Q@[!#K}0_O2SA!#vG0!#P?-WO2SAUQ@iO4Q!#Oo=NO2SAV!t6&WQ@jQ!#OM@@lQ@pQ@r!tX/\O2SAX!t1<OO2SAY!t1&ZQ@sQ!#N@2^O2SA[!v]7!sm-!&vP&SA\Q@xQ@}O4Q!#Mb'@wQ@~Q!#Lz5!/8Bh3!/8B:3eO4SA]!#M5F!sP$^!#M52^!#M5J!/8Ea3!/8E-3!/8EA3!/8EA3!/8E+!x&%!0X>;3!/8E43c!tP&QA!0X>%3!/8E$3!/8E53?!#M?j!/8E23!/8E&3b!tv$!$s+~!$s+~!$s+~!$s+_=vQ>P!}h$Q?EQ?FO4Q!#u#+mQA:Q>V!~e1CO2SA`!~e9!#v=%SAa!#v@&SAb!#vC0i!#vC%!#]8C>6!sr&cQ?<Q?=!#uP-?j!th$8O4SAd!tk/BO2SAe!sq0@!&5y3cO2O2Q>R!#KN%FO!$s|'gQ!%/;,!#Bk2p!+tE${p!$UN$!#4V+i3v2B2pB113v!%/;'AJ!%/;mI!#>W4I!#>W4I!#>WbI!~@%H!#>W~!#>W~!#>W~!#<<$!#</'AZQ@_Q@o!{/$!#;\1!#=w-VO2SAf!#;N%!#=w&@w!#=YG!#>W'!#hW&AW!#=-,!#?}1ASQ@xQ@[!#<^/^!#<^9^!#<^hd!#<^:d!$Y9HdO4SA!%ls2A!%lsKf!#<[ab!#<[-a!#<[Ac!#<[A@!#<[+]O2SAh!#<[;?!#<[4b!tP&QAh!#<[%>!}A%_!#<[5>!#<[[A]!#<K0b!#<K&a!tf$!#<K~!#<K~!#<K~!#<K`j!#:d&!#:a-AdO4Q!#:C'!$1`2i!#S1%!~v5!#<81A:!$3U&@!tD1?m!#;72!&$>$>V!#={%o!#;7+f!%05%e!#:v%C!~n0!#R^$?R!$'D%7Q?R!%05%!#a8$iO3SAjdSAkQAj!$m;%AiQ>]f1Q?R!%/h3?R!$%S$AlO1SAm!$lx$AnQ>aQAn!#;}&l!$mN$Ao!$m7%AoQAn!s2&>cQAl!$m2%Ao!%/^'!s~$f1O3SAp!%/^+!t<%3SAq!%/^7:O2SAr!%/^AM!%/^%AsO2SAtO!%/^,ArO1SAu!%',2AsO1SAv!{l$3SAw!%/^BArQAu!#Vg&uO2QAt!%/^%Av!%/^UAsQAv!su'v!%/^'26O4QAw!%/^>NO4SAx!ud%y!%/9-AyO!%/^2<O2SAz!sK0zO!%/^MP!%/^,A{!%/^1!s7$1!%/^,A{O2SA|QA{!%/^,A{!%/^-A|!%/^SQO4SA}O!%/a3!,5C%>qQ4\Q9M!$CV-!%/QL!%&6&1!%/Q%33!%/Q->wO!%/Q3>X!%/Q->XO!,?<9VO2SA!632%B0!sn3sQ>O!%/[1A~!%/[/!sb&O2QB0!%$O0!s@&!%/[2>y!t;&1O2Q1tQB1!%/[3!sI&!%/[2>!66$%B!v|$`QB2!%$54z!%/[4>{!%/[6!s<'!%/[->}!s:%>}!%#s1!s?&SB3eQB3!%/[%;!%/[4<!%/[2<!%/[0!s5%SB4O!%/^2<!%/^:=!sY&5O2SB6!vO$5!%/a6=!%/a:>!sg&7!vS&7!%/a6>!%/a7?!%/a9?!%/a7@!%/a'@!%/a4!5?,%B8eQB8!%/a/`O2SB9!%/a:aO2SB:!%/a/B:!%/a,!s3+!z8/!s;&!%/a;bO2SB!%:1$SB<O2SB=!vw$<!%/d3!sL&!%/d;cO2SB!4{J$SB!:w<$QB?!zU4!sI&!%/d8dO2SB@!%/d6!s<'!%/d7!zN$A!sG%B!,FA2!s?&SBBeQBB!%/d~!%/d5!$P%$?RO2SBCQ5uQBC!%/oZAq!%/o~!%/o~!%/oSv!t--v!s8/!#E;$3vQ!#U^'<2O3Q!#AZ1?3!#AZ2Am!#A0$BDQ>aQBD!s='l!#A^$BE!yH&BEQBD!s2&?6!#AG+BE!%/S%ApQAq!$AJV;@!#Vc2NO4QAx!#VS`N!'+E%!#VS~!#VS~!#VS~QAS!#]T-aO2SBF!sS1[Q@!$zf%BGQ@_Q@!'&@1cO2SBH!t%1cQ@bQAW!#mj@!~N$I!t%&J!#W7HXQAZ!tK/`O2SBK!u#4d!s|&L!#m]6bO2SB!%#]7!tk-!'c='BNQ@xQ@w!#W}-A\!#W}9!/f&h3!/f&:3!/f&H3iO4SB!-&l2B!-&lK!/f&a3!/f&-3!/f&A3!/f&A3EQB;!#Wp;!/eu43g!tC&QB;!#Wp%!/eu$3!/eu53C!#mMj!/eu23!/eu&3f!tv$!#X$~!#X$~!#X$~!#X$>!}S6!s+->VQ?<!#W}$@CQ?mO4Q@y!~%3!#ml%SBPQA:Q?FO4SBQO4Q@n!~Y9>Q!sV&RQ?pQ?AO4Q!#m|'AaQ;iQ>TO!#mNF?C!so&SQ?iQ?jO4SBTQ@!sr+c!t^$=!#Y0$e!t[:U!sj&U!#YA2gO2SBVO2Q??!#Zd/DQ;qQ>R!#4A&SBWp+02kQALp!%XH${p!#jx$!$5FQ!&:e7!$5F,7_O1SBXO1O1SBY!$2j%BZ!$5:8!s$,SB[!$5D%B[O2O3SB\Q<XQ!'UC-5}O1SB]!$51+!s|$!$>M8!tO$!sm$^Q!&:_-1;!5OC$!t@$_!$5Y%B_!sQ%`O4SBa!$5Y%!vN'!'Pc-BV!'U9$B!%1i4;Q!'T],BcO2SBd!$>A6GQA=O1SBe!sS,fO2SBg!$5~1Bh!wm8!$5~1B\O2SBiO!$5~1LO2QBi!$5~2B\!$5~@!uq$O4O2SBjO!$5~,!s^$Bj!$5~G!s+/>RQ?!'AH$QAeQ@D!{E/BU!{[$?!{[%Z!s<'!{}1;i!{}&!|qE!~\%SBk!~_/!~=7BR!|O3hO2SBlO2!~A6q!~A+!#b{$l!$7d$!/q:%3I!$7d;!yE+!'W&,AL!$7o+B`O3SBm!sB0!$7r4BhQ<pQBbQAKQBcQBf!$7r%B`!#_7%BcO2!s1'f!$7z%Bb!$7z/!tX&!']2$f0O3!tp$!sA-!u~+jO2SBn!sN,!#xsU<v!#H~2R!#xc4RO4SBo!#I9`R!#=Y$Q!#I9~!#I9~!#I9~QBG!#F\-eO2SB!$]`3@p!|?&qQ@_QAS!#G80gO2SB!&XB0@cQATQBJ!#I97Af!st&s!#I+GBKQBL!t>/dO2SBt!s|4!#;:&u!#I+6fO2SBv!v%7[Q@!'x6%BwQ@xQA\!#Hz-BN!#Hz9!/o|h3!/o|:3mO4SBx!#H}F!sP$y!#H}2y!#H}J!/p#a3!/p#-3!/p#A3!/p#A3!/p#+!wx%z!#I2;!/p#43k!tP&QBz!#I2%!/p#$3!/p#53G!#I2j!/p#23!/p#&3j!tv$!#z4~!#z4~!#z4~!#z4_?FQ?!%;}%@yQBPO4Q@!'EF&BkQA:Q?!'E\$@q!~N9?>!~N&{QA`QAaO4SB|!#>8+BRQ;iQ?A!#?1H!#5p&}Q@`QAc!#@-/S!t[$jO4SB~O4Q@h!sj:!'[O%C0!#?S2kO2SC1O2!#AE4;q!#AE%!#?S&o!$7a'BdQ!#DN2p!'3,${p+03L!$7a0w2B3pB113w!'Yh+!#>$0iO2!#FF$C2!$7y^=0!#>+2QO4QA}!#=q`Q!~@%P!#=q~!#=q~!#=q~!#;}$!#;p'BuQ@_QAZ!{<$!#;R1@cQA[!#;A%!#=F&BN!#_;H!#=~%!#`S'Bs!#<o,!#?21BqQ@x!#al$!#<Q+G!#<Q9f!#<Qhl!#<Q:l!#^MHlO4SC!2Bd2C!2BdJ3n!#<Naj!#<N-i!#<NAk!#<NAHQBA!#<A;G!#<A4j!tC&QBA!#<A%!%+1%g!#<A5F!#<A[Bx!#<10j!#<1&i!tf$!#<1~!#<1~!#<1~!#<1`=!#:W&!#:T-!#:C6C0!#T<7;i!#9u'!~w3!#<91A:!#<9%!#=;+!sB&!+KC%QBnO2!#_l1BPQ;qQ?F!#;#-nQBdp!'GH${p+03K!~s0!'Xe=1!#:m0lO2O2SC4f0O2SC5!'Xz@!sb%C1!#{r$2SC!'ZD$g04EkSC7Q17QC4!t</f!7:V$SC8!t#/0!tG$g04FG!s0'GZ!s0$!$7@5?O2SC9!$7@2BoO1O2SC:O2SC;!$70-C9O1SC<!$2W2C:O1SC!6_c$3SC>!$70BC9QC<!#Uu%C<O2QC;!$70%C=!$70UC:QC=!su'=!$70+;O4QC>!$70>!6LX%SC?!$6`-C?!$7,3AO2SC@!sK0@!$7,NU!t7'AO1SCBO2SCC!$731!s7$!$73-CCO2SCDQCC!$73,CC!$73-CD!$73SVO4SC!7W^$CFO1SC!$1<%!$79$!'M|%!u\%9RO!'X4,9[O!$5Y1!$7I9@9Q@;Q@<Q@=!$7U5:!$7U1:!$7U-B4!t23ZQ?0!$7U-?0!$7U1Ah!$4/$CH!sa3sQ?1!$7H2h!$7H0h!$7H&CH!$7H1h!$7H7A_!t;&IO2SCJQ1tQCI!$7K3!sL&!-OJ;_O2SC!&B+%C!;rv%CL!$0%3!sI&!$7X/B9!$7X6!s<'!$7X-B:!s:%B:!$/g2!s?%SCMeQCM!$7X%B!$7X4C!$7X2C!$7X0!s5'!$7U1C!$7U:!-Nr$SCNO2!vV$N!$7R6D!$7R:E!sd&!,Vn%CO!$7R6E!$7R7F!$7R9F!$7R7G!$7R'G!$7R4!sC%SCPeQCP!$7R/gO2SCQ!$7R:hO2SCR!$7R/CR!$7R,!s3+!zB/!s;&!$7R;iO2SC!'Xx$SCT!vt&T!$7O3!sI&!$7O;jO2SC!6YP$SCV!v}&V!zL5U!$7O=kO2SCW!$7O6!s<'!$7O7lO2SC!'YE%C!'YE2!s?&SCYeQCY!#8W&!-N^073Q72!-N^C!-N8%!s6'7@f2!6J:O!&@^?E!6@,8!-H6:!7&E`7<!t<$:!6ACI!%f%E!6C'+!-LaB6@Q!%c='!6@G&!-J:F!x$&7F!#;-$f1O2SCZQ1`f3!,bh-1n!6/f$tf3Q@:!z:,!s+2!-G{'!#Kk$!'NM$p!,?U&!$[;%!6ql$!6u3'np!$w~%C[Q1t!s3$!t1&!$;f~!$;fii3x!-D|&!-D`$xi3y!s8'!-Fn$!t$%!$<2;O2O2SC\!#EB,!#D=$!#Dk$]!#Y_$=CQ=D!#Dk$n!'u1&C^!#8\'!s;$O3SC_!#Dt5BO2SC`!#Dt%CAO2SCa!#Dd/`O1SCbQCDO3SCc!#DLC`QCb!#CU&bO2QCa!#DL&B!#DLVAQCB!su'B!#DL+>O4QCcQ4TQCF!#C_'CG!#D#$8T!#Cr-8T!#CrNX!$Sy,Cd!#Cl2dO!#Cl1dO2SCeQCd!#Cl-d!#Cl/e!#ClSY!&\Y5!'i/&!uM%=XO!'tq0>O!#91/!#97&!$T6K;!#C_1;!#C_$B6!sv1Z!#Bt'!#CW%!vx$bQCJ!sN1s!#Bb+!#CD'_!#CD0_!#CD'I!#CD1_!#CD4!#BG$tQCL!#C63!#BG'!#C60!#B4%SC!853%Cf!$L+49!#C%5:!#C%7:!#C%5!'wV%B;!#C%2!-m^%CgeQCg!#C%%C!#C%4D!#C%2!-j6&QCN!#Bw3D!#Bw4!#B+$tQCO!#Bj6E!#Bj:!#Ao$SCh!v6&h!#Bj6F!#Bj7G!#Bj9G!#Bj7H!#Bj'H!#Bj4!sC%SCieQCiQ4s!#Af+!#B]&CS!#BP0!'s\&QCT!#BH1S!#BH4!#AA$tQCV!#B04U!#B07!#@y%SC!6Q|%Cj!#A{4W!#A{4!#A7&!#An1X!#An=!t4$!5gD$SClQC!-m~1Q!sB+meQCm!-_V&!6I~8!#AY7!-i7$1O2SCnf1!#Ac-!s4/!6JHC!7CK`!6_D%7!'u5I3O6SCo!#?|H!$SI$!#9x$17!#Y?$3QCZf!vf&!s++!#?U%!'uY%p+03PfQp+03!,f3&!$Sl~!$Sl~!$Sl4w!t--w!s8/O2!vQ$wQ!#>}$C2!$Sl$!#^E:C!'uZ1!#]~/C!'uZ%!#]f4C8!s]/!#]\$Q!#@D,C]!tE&_Q=`QC^Q3MQC_O1!%nPeV!%'y4VO4QCE!#s6`V!#i5$U!#s6~!#s6~!#s6~QBq!$/Y-iO2SC!$2%3AX!#zK%qQ@_QBGO!$05/kO2SC!$2%3BHQBs!$2%7@!&'A%C!$2%ItQB!,10-!#Tr$!$2%3@b!s|&!$2%7jO2SC!$2%9A!$HT%CwQ@xQBN!#tV/!%B\:!0cih4!0ci:41!#tVG41O4SC!5+k2C!5+kJ43O4SCy!#tY_!0ci-3!0ciA4!0ciA3MQCU!#tY;!0c\43o!tC&QCU!#tY%!0c\$3!0c\53K!$1ti4!0c\23!0c\&3n!tv$!%hh~!%hh~!%hh~!%hh>Cz!}O7!s+-?mQ!%yk%Q@|QBkO4Q@!,<i3!$2>&A:QBPO4SC{O4SC|QAY!~U:!%yQ%C}Q@nQBRO4SC~!$2^+B{Q;iQAaO!$20FA!%{Y%D0Q@ZQBSO4SD1Q@!,F=&B}QA:QAc!sp$AV!sj9@C!sj&2!$202oO2SD3O2QBU!#wS-C0Q;qQ@!'Ly%SD!#v2$33QBgp!'%#${p!$/M$!$T-B!$Sk1!s/2!sA/~!$Pb'D!%k@%SD!%k6,SD7!s3,!s9'8!$S|%D8O2O3SD9Q?Lg04HaSD:Q6!%kK&!,L$-!sl$!sR$;!sD&!$TB-D!%kN%SD<!&3e%7[!&3e%7!$U/$D=O5SD>!%kg5!x~/!x\3!w;$23O2SD?!xg0D!v}$@!v{%!%bo4!$So+O2SDA!wB8O7SDB!$S^/D9O2SD!#sq%!$S^'BgO2QDC!$S^2D9!$S^@!ub$O4O2SDDO!$S^,!s^$DDO3dg04IMSDEQ1S!tb'!to%!$P+$D3!&3]+D=O3SDFO3SDGQ2>Q1M!&<#,BQ!&]>&pB013_SDH!&6[%!&W[$!&D77D;f0!|M=!s+$@DQ!&#<%Q@hQC0!|7/D2!~3$U!{M%IQAR!s?'!|r1;i!|r&!#?4;a!#3F-C{O4!~|3C!+n|230O2O2!~}$!yD1q!y9+SDJ!&Cp%34!vm&Bg!&\d&33!&C{'Q!9;d'!%oO&DBO2SDKg04J^SDL!&?E%!1&e%2o!&M8$DMQ7\Q27Q23QDGf!%5O$!&?J/2FO2SDNO2SDOg04KoSDPQDGQDMQ1bQDMQ!&>V'g04M>SDQ!v[$G!{2'!,@S&D!{b$R!|T%!&:|&DMO2Q@MQD3Q;V!y2$Q<M!tm,O6g04M\SDS!s:'Q7[Q27!#`v%!sI$5O5O:g04NdSDTQDKO1O;!#JL%CzQ!|g'!|H:!$al?!#4p4!#4d7A!#4;+!,8'DD!,8'&D!,8'$DWg04OmSDXQD:!#4=6!,7v:uO!&lY+7Y!#4P&Y!s{%YO4SDZ!#4P%!#3b:!s%4<a!tu,[O1SD\!s6,]O2SD^!vb'g04PYSD_!vj%!&DP$!ym+YO2SD`!y,,SDaO1g04Q]SDb!~Q$nO2SDcO3SDd!#4q-e!#4q0WO2SDf!#4q1DAO2QDf!#4q3!,6xA!v'$!#4q$g!#4q/WO1QDg!#4q$RZSDh!#4qFYO3O3SDiQ2>Q!uI&!{I$<<O2O2SDjQDdQ1F!#4c5!~l/!#3r=D?!#3r/DJ!#<k$!~_'DA!~_2f0!~\5eO2SDkg04SlSD!&J{&PQD`Q9!5?S$2p!-ro%Dip+01B!~Y6!sI'!}h$!&J`%>O2SDmQDPQDiQD`QDaQ!~Q&i!~Q,DR!zJ%!~F+`!~F0Y!~F/YO2O6Q!~A+YQ7Y!~A-Y!~A&;QDTQDkO1O;g04U?SDn!uJ1!u:$O!#KQ'n!tB%1`!t]$!zM$8SQ9r!{7$!&X@$O2g04VKSDo!sp&Q!{1/30!{1&pQ!&Lh-DqQ!0-9$fQ55g04W]SDr!sf+DpQ:N!v|,DO1Q@JQ2FO1SDs!-DY$!w+:!:6[$Dt!z\%!sH'@I!sv%O2QDt!&O,+@J!s\-1O2O:O7!:0j$Q!}K%QQDqQ@B!tH&uO3!ub$XlSDv!tz&!1%Z%31!u\&wQ9y!u/,EO1!u]%1D!u#;!$2{$Dx!u#4!sn$O2QDx!u#6!;E&$2Q55O;!-D{$!u$&R!wB&Dw!w5/QDuO3QDwg04Z8SDy!ts'FO3O4g04[?SDz!u@&2!u@&{!sg$>O1SD|!sr'Q!&^2'DuO2SD}O1SD~f2Q6UO6!#p'&bQ!sb&!tK%2g04\MSE!-dH%33!t-%E1Q!s~-D~f3!sk,bQ1bQE1!sk,QD~!z'&g04][SE!+U\$!sv$4Q1bQ7Y!#6#,E3O2!z>,4!t>&4!sH/5g04^7SE6!sH'!sC+!v/%^ZSE!+q[&E5QE4O3!w~%!-G[/d!#:u3!#;%:GQ7RO1O1SE8O1SE9O!#:u7O1SE:!#<4&!s}D!s%$65O1SE;!sv=!&,J$E=O4O2SE>Q18!-IN$E?Q<:!#48$!s+$H!w@,!vV%!#3;$SE@!vV/A!8e~&2QE!7z7%E=QEAO2SE!#QP&RQ4A!ss36!ss&C!ss/D!xE$SEE!xH$!xh-!$<d%!xc+SEFQ4!==#'`Q17f!&h6$P!s4%Q17Q8qQ1!+su%O!8#Y$!+Y6&EGQEE!t%-!sc-nO1SEHO2SEI!s>/D~O1SEJ!#|,$!#{|'!s%,b!sk0!s19b!sS&4NQ17g04_\!s7%g04`?Q1b!ty&!#9f&!+u^&EKQEDQEI!tH`EKQECQE!#5{$7QECO2!|x+EHg04`cSEL!#~Q0EQ4E!sx:2W!so&!xj'!vw'MQ27Q1nQ=7O<SENOBQD~QE!8if&E!+61%17!s=%O3eSEOOBQ@:Q@:!sK&!xh%!sK$!s=$!sK$PO<f2O4QEF!ya'n!yz$!#3h+E@!#s4%SEQ!y1>EG!sV$nQ=7QEA!s_&EH!xGbEK!sm$@!u^'@!v}0QENOBO<f4O4QEQ!/y\%!u/'p+038!{r&RO2SES!{]&ERQD|O2SET!{X&U!#aN$!sG/2G!#<`'SEVQ8pQESQEU!sJ0!w}/GO1SEWO2SEX!#6:&aHSEY!s]$SQ4Np-0QES!wG$!s1%QESO3eO3!vqAETQEX!v`dRQER!v`'!v%$ZQD|QEWQ!zXNEMQ2>Q2G!sn&2GO2O<SE[!y{+EPO<O6f8O4QEV!$0[+8^!%^^A_!$J`%E\O2SE]!$0n'8!7u13E\O1SE!9Tq%SE_!/{}H8rQE]!$0v%E^O!$0vTE\QE^!v]'^!$0v+HO4QE_!$ND>`!uQ'`!$1'-E`O!$ND%D}O1SE!8o=&!#7H$b!$N]/OO2SEc!sd0cO1SEdO!$1lKc!tS'eO1SEfO2SEg!$1r1EgO!$1r0EgO2SEhQEg!$1r,Eg!$1r-Eh!$1rSd!tX'iO1SEjO!$1x+A_!$1x-A_O!$1x0!%V&%O!$1xH!$Ne@H!$2+1HO!,#m23J!$,K/!t<'ZQCS!$2>-CSO!$No0CW!$/C$Ek!sa3sQCU!$2Q1CWQ!$2Q-!sb&O2QEk!$+11W!$2Q41lQC!%`z$SElO2Q1tQEl!$2\4X!$2\7Ck!s`&!w7&Em!$+<4k!$2\4!$'j'nO2SE!7x'%Eo!$+L1!s?&!,$58oO2SE!7w6$SEqQEp!$+L1!sB+reQEr!$2|%P!$2|4QQ!$2|1Q!$2|&!x-%!s5%SEs!$313!-{c%!$O&4!#8@$SEt!vl&t!xq0!$3>%!#8e%!$3>4S!sd&u!vp&u!$3>6S!$2h1!u1%!-tH$SEv!$3A4T!sW2!t:%U!sW&w!s3$!$3D4!sF'xeQE!'h?/45O2SE!'h?:46O2SE!'h?0E!'h?-E!'h?6E!'h?@47O2SE!'h?%E!'h?%E!'h?4E!'h?@48O2SE!'h?%E!'h?%E!'h?4E!'h?=49O2SF!'h%$SF1!zu2F!'hB=4:O2SF!,4k$SF3QF2!zu2!sB+4eQF4!/lv$!s%+!ss$!$4O1Cn!7W1pCoQ6Q!7Vi<!$3]94!/sy<7B!s@<D!7X^;P!t7;7O6!/s>+SF5!$OC+!8[_\!s+-!8VZ'!#b%%F6Q5vO3SF7Q61O3SF8Q!8[c'E!x:$9!$P$G!sX&=O2SF:Q6<QF7!$P3,!$71GB013Fi3z4__p!$2_$zi3{4__p!#mD${i3|4__p5!s4$|SF;!yT62HQ1qf1!7WE&E!7_I-0O2SF<!}Y%qf!s'$3Q1qf4Q1qQF<f5O!#|$'SF=!#Q01f!#Y?$!#cc$F!%mJ%F?!#P|-F>!#;N/!$9''!s+$F!s+$z!s+${!s+$|SF@f!8<A$!/'_,3]!sv$p!'ag$!$?&%!#Hn$]!+-M$FA!sC$!s@&!}-'<O2SFB!sg,QFA!/W^-p!'_W%2iO!8E{$a!#S`5\!uY/!$E?%!uV/CO!$S3~!$S3l!s+$!sh$!$Rs5!/p[7}3HB!/p\$}i3~4dHa!s4%~i404dHl!s4$4!8RH+QEDQD|!#Vk1DO2SFDO2e!#Eh$g04anSFEQ23O1O2SFFg04bnSFG!=]]$FHO6!sw&EE!so%F!si$IeQE7QFIO1SFJeQFJg04d5SFKQEAQD~p+037g04eASFLQ;9!~+'SFM!s4'ZO2SFNQ2z!}e%!s-'E>O5SFOf4f3Q9{!#Eq&AQE!&Jl%!#7t%b!t6%O2SFP!#Yj+Z!#36$QQ!0I4-!u5%FP!u5%EBO2SFRO2SFSO2SFTO2f2Q9{QFQQFTQDQ!t,,!yr$!#RU$!|X%U!t8+!#^t$!s<%VO2SFWg04fDSF!$\2&!sk$f0!sI$!~j$hSFY!u>%f2O6Q!#_k$FWQFUQ!#_/$7!sx&3O4O6Q9{Q4cQFSQ55!s2'RQ5!#k'$!s$$g04faSFZ!sa%EAQFPQFOO4eO7g04gcSF[!wQ-!sA$g04hiSF!/#N%3Y!#RT%!#\C+F]QDup+038QFO!#Sw+`O2SF^Q7\f0fv!#^7:p+039!sR&_!z6%!s>/!xj$!#qG-Fa!#3=&QFa!#^W+F_O2!#^I4F]!xZ&b!#^+2R!#^+2Fc!#T-@Fb!sa,EHO2SFdQ!#]DcEKQF]QFd!#U-hEZ!#X`2!#[a%!#[G,EP!#Xt%Fc!#[,+!vr+n!vS$`!#5|%eO2SFf!#[0IFa!sb&!v;%g!v6d`QF!%S1&F`!#[34SFhO<f6O4QFf!#[65:!yQ&iO2SF!9kc%QFi!#[6$Fk!xb&lO2Q1qQ!sG/2!#[6,FmQ8pQFjQFl!sJ0EWO2SF!'M7$QEY!sH$j!#Zy%F!%Yu$!s1%QFj!#ZyEFkQFn!vNdiQF!+@A&!ul%o!#Zy&!#Z83:O4QFm!#Z8,|!#Z8AaO4O1SFpO2SFqO2SFr!#Z;+}!#UK2FqO1SF!9\c$3SFt!#Z;C|!sk$!u0$8}O2QFr!#ZC%Fs!#ZCUFqQFs!v#'s!#ZC+JO4QFt!#ZC>b!u\%uO2SFv!#Y`-FvO1SFwO2QEaQ!#Z61QO2SFx!sT0xO!$dyMe!#XY%FyO1SFzO2SF!&9z2F!&9z2F{O2SF|QF!&9z-F!&9z/F!&9zTf!tX'}O1SF~O2SG0O2SG1!tG$Z!#Yr&!u_&B9!#Z9$B=!#DC'0!#Z%[!/|<%1!#Z%&J!#Z%4LQ2!#Z%8W!#Z%/WO2SG!#Z+,Em!#Yy5X!#Yy2kQ!#Yy/k!#Yy'm!#Yy1k!#Yy7!#XS&G3O2SG4Q1tQG3!#Y|3!#X`'!#Y|,E!#I8%Eq!#Qz4p!#Yq<4!w_$5!up&!#Qw/!s<'!#Yn641O2SG6!t{&7QG6!#Qw1!sB+8eQG8!#Yn%!#X;&!#Yn,!$bT&!#Yn'!#Wy$O2QEu!#Ya3!#X=&!#Ya3!#X@%G9O2!vQ$9!xQ0!#Ya%!#XJ&!#Ya,E!+Bg%E!+Bg7!#XE$!#YT2V!yx&!#YQ2V!sT2!th%W!th&:!s3$!#YQ4!sF';eQG;Q4s!#W^+!#YD&E}Q!#Y7/}!#Y7&E~!#Y/1}!#Y/7!#WG&G!0Xv%G!&9U4!#WQ'!#Xz,F!~n$`QF3!yf4!#WC%!#Xb8;O2SG=!~>&!yf1=!#X_4F!9H&$SG>QFB!#XR2!sB'?eQG?!sW$!#XC<!#UNb!#UH+`O2O3SG@!#U@$GA!#TU/!swA!#Um$G@!#U&'!#U$@Q!#T8%!#Dy%f0!#F;$G!%2~$SGC!s>,YO2SG!9JY$SG!0YQ%1bQG!%1`%GFQGB!wk&12W!$U?$_O!8o+$a!#GK2!3OT$SG!$mv&!s>-!#R7'GH!t3,!#iU%GG!#R7~!#R7~!#R7A!s+$}!s+$~p!#Qx1F^!#Jh$F]!v-+F]!s9&^!v-$QFFQ!#Q[,!sZ%!$5~$7\O1O1SGI!sg-Fb!s_'!$1q1YQ@KQF]!$1d&F^!260$!#MC'ZQFa!#M3%9!#M3+9Q7^O2SGJQ7\f1f{!#M3>:!sR&K!#M3'Fi!#L~,G!>/\'QGL!#L~+GKO!#L~6a!#L~$GM!#L~-Fe!#Lv,GN!#F'@GM!sY$g!#LkhaQFgQFh!#Kn95O4QGN!#Kn+!ub+!#Kn$i!{[&OO2SGP!#KnIGL!sb&EHO2SGQ!#HFhFo!#Kf3GRO<f7O4QGP!#Kf5;!~|&SO2SGT!x/'S!#Kf$GU!wR&VO2Q1qQ!sG/2!#Kf,GWQ8pQGTQGV!sJ0EWO2SGX!#Kf'GTQGT!#Kf%GTO!#Kf&!s=$!#KfEGUQG!$#acGSQGS!#He%!ul%Y!#Kf;;O4QGW!#Kf+E!8u3&FvO2SGZ!#KC'Ed!#F[/F!9}>$3SG[!#K;BEc!sc$!#}a$dO2QGZ!#K;&w!#K;VvQF!0xo&!tT$!#K;%KO4QG[Q4TQEe!#JB'Ef!#Jh7RO2SG\!#Jh-G\O1SG]!#Jk'G0!#J81G!-sp%17QG1QG0!#J,,G0!#J,-G1!#J,Sg!#J,%G^O1SG_O2SG`O2SGaQ!#J,%:!#J,/:O!#}@,B?!#HD2!#J5W!8OQ&!#J5&K!#J54M!#Db/!t<'Z!#IZ'!sR%C!&]X%G4!sN1s!#IH+!#J&&EnQ!#J&'EoO2QG3!#C71!8s55EqO2SGbQ1tQEq!#Io4p!#Io41l!#Hx&SGc!tv%Gc!#C:3!#IC34x!#Hr+d!#C026!#Ip=2O2SGe!s`&fQGe!#Ip2!sB'geQG!%0^&!#I0&!#Ip,TQ!#Ip'EvO2QG9!#If3!#I$&!#If,!#I$$tQEw!#IY6U!#IY4!xK%!#Hk$SG!%0T%G!%0T7!#I82!#If$!#Hp&i!#Ii4W!sW2!t:%!9mL$SGj!s3$!#Ii4!sF'keQGkQ4s!#I/+!#Ii&F0!yP'mQF1O2QG<!yP1!#I#'!#8\,!#I#$tQF3!#IV42!#IV41l!#H_&SG!:?/%Gl!yM5=!#Ia4!#Hf'm!yM2!s?&!#{88=O2SG!9k;%GoQGn!yM3!sB'peQGp!sd$!#Id~!#Id&^!#84$q!#Id%r!#IdTq!#Id\^O2SGs!x}&tQ!#IO&GFQGs!#ID2`!#ID:!3mj$SGu!#ID1_!#ID-vO!#Ca'!+np$QGu!#ID~!#ID~!#ID]GJ!#I1%!#li/!s9$GJ!#ID9GJQ!#I7$!sZ&GM!sR'!#I71ZQ@KQFa!#I7&GJ!#I71[QGL!#I7%:!#I7+:!$gh$GwQ7\f2p+01A!#I:>;!sU&x!#I:'GS!#I:-y!xW,y!#I:,x!#I:6GL!#I:%z!#I:-GO!#I:-{!#CWAz!sY$Q!#I:gGLQGQQGR!#I:96O4QG{!#I:,!ub'n!u}&!#4k$SG|!#I7Jy!s_&!$J1f!#El$GYQ!$J%48O4QG|!#I15<!#I1%}O2SG~!wF'}!#I1$H0!wI%H1O!#I1$!sG-!#I1-H2Q8pQG~QH1!sJ0EWO2SH3!#I1+~QG~!#I1&~O!#I1'~QG~!#I1EH0QH3!vCd}QG!#kg&!ul$H4!#I1;<O4QH!9?H,8~!#I1%EeO2SH5!#I1'90QEhO3SH6!#m6C~Q9!+1v$7Q90O2QH5!$HS&f!#HyUEeQE!1FA&Ef!#Hy+LO4QH6Q4TQE!9>9+Ej!#Hy7SO2SH7!#Hy-H7O1SH8!#Hy+`!#Hy2`O!#H['aQG`!#Hy-`!#Hy/a!#HySh!%R%5!&t'&!tp%B;O!$G/1@!#?V/!#?\&!#HuWL!#Hu1L!#Hu4N!#Hu:k!#Hu/k!#Hu%b!sN1s!#HC+!#Hu'pQ!#ky-!#H1%O2QEq!#H}1p!#H}4!#H@$tQGc!#Hz3!#H@'!#Hz,G!&{D%G!&{D3!#HB44x!#Gq'H9!#Ho2e!#Ho=3O2SH!%n6%H;QH!%nR2!sB+<eQH<!#Ho%T!#Ho4UQ!#ka1!#H+$O2QEw!#Hy3!#HH&!#Hy,!#H;$tQGh!wy0!#Hy%!#H;&!#Hy,G!#9{%G:!#Hl6W!#Hl7!#Gs%H=!#Hl4X!#Hl7!$/Z%H>!s3$!#Hl4!sF'?eQH?Q4s!#H:+!#Hl'2Q!#kW-!#H'%O2QF!#OF1!#HE'!#8G,!#H:$tQGl!#Ht3!#H:'!#Ht,G!1E+%G!1E+4!#H<34x!#Gk'H!1Dw2!s?&!#Hi8>O2SH!&}@%HBQH!&}\2!sB+CeQH!-Y_$!#Hi~!#Hi&!%2F$HD!#Hi$HE!#HiSHD!#Hi\[O2SH!%Yr%HG!#Hi-HFO!#Hi1a!#Hi:`!sn&H!#Hi1`!#Hi,HI!#4c%bQHI!sN%HHO!#Hi~!#Hi~!#Hi]w!#HV%!#hT/!s9%wO!#Hi9w!#Hi$!sZ'Gz!sR'!#Hi1[Q@KQGL!#Hi'wQ7\O4g04j6SHJ!#Hn%\QGy!#Hn%;QFOQE:!+T$,!:{t6Fp!&40$N!#<p$!+T;'HKf3p+02IQ6U!tW2\!tW$y!tW'E:QHK!#JB-]!#CC%!#IH+H!#JR&<!#JR$!$s}%!$r7%H!0jj$SHN!0C0'!$~j%!;LM$FuO2O!1&=/SHOf!u+$S!#K,8HN!#EU%P!zn,=!#E~$HQ!tf/R!zv,R!#K0+HNO!#K05H!#K0%HS!$;D1G!9Id$!#K8,HT!#E^AS!sa,EHO2SHU!#KCgHLQHU!#F^hH4Q!$;DH8O4QHT!#L@+!vr+n!vS$!-_B$SHVO2SHW!#LCIHR!sb&!v;%!#k4cHQQHQ!#Fc%HQO!$;D4HYO<f:O4QHW!#LQ5>!yQ&ZO2SH!9sE%QHZ!yz&\!xb&]O2Q1qQ!sG/!#LQ/^Q8pQH[QH]!sJ0!#LQ$_!#LQ'H[QH[!#LQ%H[O!#LQ&!s=$!#LQF\QH_!vNdZQHZ!vN'!ul$`!#LQ;>O4QH^!#LQ+G\!#n\&yO2SH!%w~+G]QF|O3SHb!#LQBG\QG!/DH&G]O2QH!%wv&Fz!#LQUFyQFz!#nL&z!#LQ+NO4QHbQ4TQF}!#L''F~!#LQ7UO2SH!$mF/Hc!$:6Ni!%x1,H!%x12H!%x12HdO2SHeQH!%x1-H!%x1/H!%x1Tj!tR/fO2SHgQ!#M4%@!#M4/@!#M42z!#M4l!#Li$QC[!#M&2P!#M&9E!:\_/E!:\_/G7!sV3s!#Ky+!#M2&G6Q!#M2'GdO2!s\$!#Fa-!#K|'!#M&-!v>$hQ1tQGf!#M,4e!#M,4H;!ts%H;!#Fd3H:!#M,4!#F7'4O2SHi!uZ&!#Fn/!s<'!#M7-E!'NM%Ey!#F^1!s?&SHjeQHj!#M#%V!#M#4!$p,&2GQGiO2QG:!#Lu3W!#Lu5jO!#Ih$j!#Lu6X!#Lu4H!#Ij%H>!#Lu6Y!#Lu7!:Z_&!#Lr2Z!#Lr7!:ZD$!s0$!#Lo4!:[-%HkeQHk!y+$=!#Lo2B!y+'mQGmO2QG>!#Lg1B!#Lg5o!u}&o!#Lg4n!#Lg4HB!u{&B!y%5A!#Lg4!y%+?O2SH!#Mr$!y%3l!#Lq=@O2SHm!#B&%nQHm!#Lq2!sB'oeQHo!$jng!$hCnsQ17QHMO2SHpQ5tO3SH!#o8%H!#o8THq!$gzW!s+$z!s+${!s+$|!vE6!$fo-H!#4~$SHsQF!{Y&F?!#Do'1!$f]I!$fZ5!#{L$p!'q?$!$fZ/!;@b%Ht!sC$!s@&!xr'BO2SHu!sg,QHt!$fZ2cp+02o!$fZ1HsQ!#GP'b!#O@-!#q'+H!#q'%!uS%!#O@~!#O@~!#O@VHPQH!#O8+H!#O8%!u~&!#O84H!22t&H!0/T$2!sd+HS!s\'!#Mi1]Q@KQH!#OB'HNQHO!#Mi-^QHR!#MY%=!#MY%HM!/u?$Hw!0dj'!%MK&r!%,~3!</s5A!#Mj1O3SHxf5p+02X!#Ml9!#R<$SHy!#F9%!#M_,z!v=,z!#M_,w!#M_7R!#M_%{!#M_-HV!#MW-!#oeAH{!sY$X!#MLhRQHXQHY!#LO99O4QH|!#LO,!ub'!#LO$Z!#8&%SH}!#LLJz!s_&!#qif!#Hy$H`Q!#qi4;O4QH}!#L>5?!#L>%~O2SI!;0b&H~!xL%I1!wI%I!$uS$Q!sG/!#L>-I3Q8pQI0QI2!sJ0EWO2SI4!#L>'I0QI0!#L>%I!$6_$!s1%QI0!#L>EI1QI4!vCd~QH~!#L>&~O2!#L;;?O4QI3!#L;+H7!#L;&}O2SI!#qf+H8QG1O3SI!#qfCH!sS$!tJ&8O2QI!#qf&F~!#L;V}QF!uA'F~!#L;+OO4QI6Q4TQG^!#Km'G_!#L;7VO2SI!#qf/I7!#L;,Hf!#Kf2!%^y%17QHgQHf!#K[-f!#K[/g!#K[Sk!#qc6A!#KU/A!#KU1!&XD%!#KUg!1A&%!t&$!s6$O!#qc,Es!#KU4!$[m'!w#%5!#KU$Hh!sN1s!#Js+!#KM'eQ!#KM'H9O2QGf!#KM1e!#KM4!#Js$tQH;!#KJ3!#Js'!$;M0!#JS%SI!1sY$QI8!#ER4i!#KU4!#Jv&!#EE0!s<'!#KH/!'r5%Ez!#KH2!'rq%I9eQI9!#KH%W!#KH4XQ!#KH'H=O2QGj!#KH3X!#KH4!#Jo$tQH>!#KH6Y!#KH4!#JD$!:~x%I!#9^%I!#qL7Z!#KU7[!#KU9[!#KU7\!#KU'\!#KU4!sC%SI;eQI;Q4s!#J{+!#KU&G!$A^'mQH@O2QG!:5m1!#J~'!#7t,HBO2SI<!v5$!:}64!#K%'!$;70!#Ja%SI!;%:%I!;%:3!#K+44x!#J[&!#KV2m!#KV=AO2SI!'qG%I?QI>!yG2!sB+@eQI@!#KV~!#KVVHp!#KY%2QO2O3SIA!#KS$IB!#KSSIA!#KS~!#KS,!$D>$SIC!#KS/w!#KSc!#K+$p!+SL$!#KS/d!#KS$ID!sC$!s@&!xo'CO2SIE!sg,QID!#KS2dp+030!#KS1I!$a'%p+03c!#@:$IF!#KV$I!#7T&bQI!$`I%!uV%!#KV~!#KV~!#KVWyQ!#nx0!#KV$!#sh:Hw!#KV&x!#KV&!sd&H{!s\'!#KV1^Q@KQHR!#KV'wQHxO4Q!#sm'_QHz!#KV%>QFOQHMQ2Pf6p+02]!#s74_!st$z!st+M!<j|$Dz!#EK$!#F9'D~f?!%je1H~!#K++O2Q!%j`'!7Wj$SIH!sf2@!%j`1IH!sf,!#J~+Q!%j[-AQ!%jK0A!t%&I!#LN,IJ!%2=%A!%jF1Q!%jA'IJQIIO3O1QE>Q!%h$C!7;1$SIK!t3/L!%h$7ILO2SIMO!%h$<!7Bx$SIN!ss/!$@P$SIP!#t\1INQ!#t\1I!%auAIP!sa,EHO2SIR!#N6gIOQIR!skdNQIN!#G6%INO!#r93!#O;92O4QIQ!#O;+I!$d:/IK!#O;&IS!#O;IIL!s_&!#O;fI!s%$!uK&KO!%e1:IS!#OC5E!x{&TO2SIU!xf&IT!#OC%V!xa&WO!#OC$!sG-!#OC/XQ8pQIUQIW!sJ0!#OC$Y!#OC+UQIU!#OC&UO!#OC'UQIU!#OCFVQIY!vKdTQIT!vK'!ul$Z!#OF;EO4QIX!#OF+!#M%'!vQ$[!%1-A!;U9%SI\O2SI]!&n0-I[O1SI^!#Ld2I\O1SI!<8i%SI`!#P;BI[QI!%cY&I^O2QI!%dP&I_!#P;UI\QI_!su'_!#P;+UO4QI`!%13>!;VH%SIa!#P5/a!#4K$!#P`3!v/$b!sQ0bO!#uuL40!#tI,Ic!#Q51!s7$!w0&G!s7'SIdQIc!#Q@,Ic!#Q@-Id!#Q@R41!#Q@5!&dm&G!#Q8,Cl!#Q0gU!#Q01U!#Q0-G:!#Q04!#N7&!sH%EzO!%cl0E!+@f%Ie!sa3!%&-$!#QC/!%&-+e!%&-&!$Cv$IeO!%&-3!#QK2!%&-%!t;$fO2Q1tQI!#uz4!sI&!#QV2F!2]f$SI!:fK%Ig!#KE3F2!#QV4G=!#QV6G=!#QV4F!/fF$!%&%8!tH$heQIh!#QV%]!#QV4^Q!$Cy1!2aS$O!%cL&!s5'!#Qj1^!#Qj4!sV%_!#Hc%!;\]%I!%@c$!#Qw1!sK%!#Qw5!2bU$SI!#HD%Ij!#Qw6`!#QI1!u-%!/k_&!#Qw2a!sT2!t7%b!s<$!s0$!#Qw4!sC%SIkeQIkQ4sQHu!#Qw1IEQ!$D?-IE!#QF%Q1l!s3,!yp/!s;&!%c%;DO2SI!#Qb&!s'$n!v]$m!#RG3!sL&!%c+;EO2SI!#wX$SIp!vf&p!z54!sI&!#w98FO2SIq!#Ra6!s<'!#Ra7!vS$!8x1%Ir!#R^2!s?%SIseQIsQF;Q!%ZD7!xh%p!'gt$!#N;/!:{E%It!sC$O!#N;0IO2SIu!sg,QI!#rh3jp+036!%ZD=i!#rh,I!#r]%!#Ep-vO!$C&~!$C&~!$C&\IO!#N,$!u~/OO2SIw!#N;4I!%WT%IwO2SIxeQE7QIxO1SIyeQIyQFKQIL!%U3%DQ!%X}2ILQIK!%X}1I!$?'%Iz!#Jg+!%X}$I{Q!%X}4Iz!tO&MO2SI|O2SI}O2SI~!%X}&I{QI~!%X}+I!$V{&bQI!$x}$SJ!#N1&DQFVO2SJ1Q!%Xm'FY!ts%!%XZ,J1QJ0!#MC%D!%XZ5I}Q!%XZ'I|!%XZ/Q!%XU$D!sz$z!%XU&QF[!vC1O4!vA$!2}u34cO2SJ2O2SJ3O2SJ!&er$!vZ'ITQITO3SJ5!vn/p!#GW$ZO2SJ6QJ6O3SJ7Q!sk%8O2SJ9!sk0!sW+[O2SJ:QJ:O3SJ;!sG6aO2SJ<QJ<O3SJ=!sx&>O2SJ?!tw&@O2!u}&J3!v1,J2!s2,4cQ55Q55O4SJAO4O4SJBQ9{QJ9QJ@!s/$5QJ8QIZ!s2$7QJ!+$O&J6O2Q!sY%!sA$?Q4c!s/$;QJ>!sJ':!tN%!tk$!s:'<!s^,55!%]7'kESJC!uN%!1^114HQB!8-m%B@O!1^P3ITQJ6!s=5J:QJ<O4Q!1^U&Q1Xg04lHSJDg04mLSJE!%b-3!s-2!s{%JDQJEQFMQ!%b_4!sG/!%c0%!wz$F!s4'!wg$G!s]7[QJD!,tA%3SJHO3SJIeQJIg04nPSJJ!u{7A!u{&AO!1aM83F!#NT$JK!s6,ZO2!sT>[O2!s3,a!sQ$!1a}'JLp!+B+&gQ1bQJ!#VD-JM!#Z7%FQFOQJHf1f0fkQ6UO<Q:hQ!sb&!#Z8%gQ@KQJM!#Z8%O3g04o[SJN!#[,%h!s'$!&KQ/G!#8a$!#Z3+1SJOQDufkO6Q!1c1&3h!t-&hQ!sC$!t%%50eSJP!sH&ip+03JQCQ!t%,H!t%2SJQ!uA&HQFO!&oB$<O:!&pV$!t/&i!u7$Q!u7&!sz'O4!sE&j!u20I!u24!#]#$1F!{g$Ff0O2SJR!~&$Ff0!sj&k!sj0J!sj9!,n#f4!1HG44!1HG44!1HG/!&~eU4!/g7$41!&~e~!&~e~!&~e~!s8'!+P}+44!+P}&J!+T>-4EO2SJ!-9|1!s\-!,jR'JUQ!,m8640!sG+!,5Z04GO2SJW!ti1!,+c+4?O2SJX!sw62!sw+YO!+U3>4!,pK&SJZ!'$#G!s_+@O2SJ[!sx63!sx+\!u@/DO2SJ]!tV<!,i7'J^!'$Y54FO2SJ_!ta6!sj/!,lA'J`Q!,kM641!sG+a!'$~-!sO55!sO+b!'%A84!1g,h4!1g,:4!1g,H4MO4SJc!'%A1Jc!'%AJOO4SJd!'%A^4!1g0-4!1g0A4!1g0A3iQIq!'%A;!1f{44K!tC&QIq!'%A%!1f{$4!1f{53g!'%AjNO4SJe!'%D/4!1f{&4J!#;1$!+VF~!+VF~!+VF~!+VF[ASQBK!&u~$Bp!'6{$!'6n'CqQA:QBGO4SJfO4Q!'6S1!~:+A[!~0&g!'6d'!+B%'CsQD?QBJO!'%,GT!so&h!'6d&SJiQ!'6Z'Cu!t^$L!sp$!'6<1C!,xx&!&vg'KO2O2!'6=$!+,?'BwQ;qQA\!#3z&SJjp+03OQ!&oO$NQ2{f1!+Uvb!&s,&!+Ua'JkO1!s$ASJl!&s'%JlO2O3SJm!+Ua/!'$[-!st$2O3QB^QB`O4SJn!&rU%!uC'!+NO-23!+5N$Jo!'#P51GQ<c!tT/pO2SJq!sP6!&rw,JrO2!+Th1Js!v\5!+Te1JmO2SJ!&ib%!&r:+^O2QJt!&r:2Jm!&r:@!uh$O4O2SJu!sx%!&r:$!s^$Ju!+TeSA\QBF!{k&vQBwO4SJv!yx,Cw!z6$NO4SJw!'=\-lO2SJ!#;T&!zh2D?!zh&SJy!{_D!}9&SJz!}<'SJ{QCpQ!}-7Jg!{Q3LO2SJ|O2!}25;q!}2+SJ}O4SJ~p+03P!$yC$OQ2{f2!+U%A23Q<<O3SK0!&t:&^Q!+Tv,D^!+Tv6JsQ<pQJoQD]QJpQJr!+Tv2JpO!#Rm'r!1+u&!1H%$51mSK1QJqg0536Q<=Q1:Q7UO1SK2Q;LQK!@uv$yO1SK3Q;QQK2QK3!|E$K4O2Q7KO2SK5O2SK6!vE$!0>8%!{f8!}s,!&}}37!&}r/SK7O!}l3K8O2SK9O!-=u&K:!-=@2K5!u`$O2QK!&a}$CQK9O2!sG01!w,$J!<_k%SK;g053VSK<QJpQK5!0>u,K;QK9!0>u+K6!s5&!wP%JqQ<OQ1KQ1Bg054jQ1KQK2Q;VQK4Q1oQ!-lG&5O3SK=O3SK>g055RSK?QJqQK4!t8/>QK9!0?$\Cy!#Mw23!#Mw43!#Mwb!6\z$42!#Mw~!#Mw~!#Mw~QJbO4Q!#IN'J`Q@_QJ!-;$04HO2SK@!sc1cQJ[QJ!+A{/J^!#L-PAO2SKAQJSO4Q!#Ny'JU!#KC,!#N61!s+&!#JD,:!#JD&KBQ@xQ!#N%$!tF'JZ!#JX9H!#JXh!1nx+Je!#JHFNO4SK!51N2K!51NJ4PO4SK!51N_4!1nr-4K!#JHAM!#JHAjQIr!#JH;i!#JH4L!tC&QIr!#JH%!1nY$4I!#JH5h!#JHjOO4SKE!#JH0!1nV&4K!ty$!'Lf~!'Lf~!'Lf~!'Lf>KFQ!#>]%QJq!#>^4!#G63!#;~4!s8'3!+rJ+KG!#;}4H!#Fk%KH!#=L$Ig056[Q!-'k4!sc$2O3QK4O2SKJ!-4Q;!#C51!#AV$K9O2SKKQBNO4O4SKLQJxQ!#Bl&J}O4SKM!ue%!';/>GQ<bO1SKNO1SKOO1SKPO1SKQ!uG+2SKR!#B+6!#F~/KIO2SKSO2SKT!#G%/JqO2QKS!#G%2KI!#G%&SKU!#G+8!v,$O!v7$V!#G+-!sa$KV!sa$WQ!0;7RBJQBM!#G2%rQCsO4SKX!#EY+JgQ<CQBs!#9?/3mO2SK!#`c&!#F8$!wR&qQD?!'`0%!#G+D!#HR1KZQCvQJwO4QJ!1960Jh!#G%2MO2SK[O2!'`&$!#HW-;q!#HW%O4SK\!';]$QQ!wy%P!#8{2!|_$3h!#A6$!-5T,KFQ!yB'!x[7!#P99!#E%31G!yr3!|S3!sV46!'R6&K]!|O,^!|\/_O!|o4`!s95a!}&'a!}&%b!->q/!#Po-!sd$!'Do+!}F0_!sA,!1wF$K^O1SKc!'D|%Kc!t'%dO4SKe!}d6!}:%!x3&!#MG0!x?-!#Hs0!v12!vU+GQ7V!u\3f!s51gO2SKhO2SKi!xs+!~['!~X9GQ!~81j!~8EbO2SKk!#R81KRO2QKk!~54b!#R8@!vS$!~2%l!~20bO1QKlO!-?C$!~/D!}h2KK!}h&SKmQ!}^;<C!}^0!|9-j!|9@!-a>$K9!'Fl+KdO3O3SKnQKh!'Cp%Kn!#La+!#L^$K9O2Q5Y!{[1GQ7X!x01oO2!#ME/8Q!s9&<PQK9!z2$dO3Q<M!sA+6O5!-fv+J|!-fv%D=O2SKpO2SKq!v^$!'?g$FO1SKrQ6SQKrg057GSKsQ1Sf3f0Q2>O4SK!0QW$FQD_!s;$!'I3-KhO2O2SKuO3O2Q2z!su&v!#Rj/0!sf-!#u8/M!#{q$K!'@L1!t-$!zw%xO3SKyO2SKz!#Pq+{!#Pq1p+03LQK!#Ps%!sD$6SQ6!1ES$kQ!uS'f!tV0!sc%KwO2Q!t4%|O2Q!u/4!tE,g058GSK}Q1M!sj&2!uB0L!uB&!$U\,SL0O1SL1O2!sU%!tA&~O2SL!ty$x!s%$}!uB$MQ1F!#Fq$SL3!sV$O1!s,'L1QL!#V%$CQL!$7@&!sB%O2SL4QE2!sA$2QL1g058dSL5QL0QK!$0>&!s2%K~!$VL/LQ1bQ7[!t~/6O2QL!$/z&L!sC/3O4SL7!sf&!sr%!#Wa$!uE%8O4O6O3O4O!$sG$MQKxO2O!$=N$!vL&L1!w0%L9!s6&!w@%!'{8%FQKyQ1F!ww&!wo$f0O2SL:!w|,4!w80!7uB$SL;!#~a/L<!s|%2!x#%3tQ4NQKrQKzO2QK|!3$7$212yQ!{M%!tV$2>O4g059oSL=!s;%K~!'[%&FQ2>QL2fAQDO!|B'!'I'%!sH$O2QDNO3eSL>QDmQ!$Nl%>QDs!s;$?!wc'!x2$L5QK~QL0!w^&!vg%L0QL8!vy&!wp%L7!vn+<O6!#3>2J!zi$!{U$SL@!'Oz$!{g'6!{X/!uY,@!uY$!vh,!s9$!}l&!}d:L9O2SLA!#Yb%!sy4Kq!sy4Kq!sy<!sn%!#ZC%|QDFO3SLBQ@MQJ|!'][&!u2'g05;ASLC!u1&B!~l$uO5SLDQ!t^/!s5$QKr!-pIg44!$%H44!#ZO44!#ZOb4!#O~$3!#ZO~!#ZO~!#ZO~QJZ!#Xg-KBQ@_QJY!#H6/4IO2SL!/Q@0@cQ!#Yb&!#ZO+U!#ZOPBO2SLF!#[y5!#ZO'!#[l1!s+&!#ZO,!-m\'LGQ@x!#\/%!#ZO'!--B94I!#ZOhO!#ZO'KE!#ZO7Jd!#}^2d!#Z<JQ!+uQ`!$#m$!#Z9&L!#Z9AN!#Z9Ak!$JV+HO2SL!5N4;3j!#ZF4M!tP&QL!5N4%3i!}F%J!#ZF5i!#ZFjP!+$'14M!#ZC&L!tv$!#}e~!#}e~!#}e~!#}eJ!#ID=Ki!#ID3SLI!#IG<!'o=N!#R%1!#NX0E;O1SLJ!#I:,LK!#II-!s$7SLL!#QT%LLO2O3SLMQ!'oE:!st$!#QT+!#Qo-!tD$2O3QD=O4SLN!#Q6%!um'!#['5GQKPO1SL!2Ku+2SLP!v<'QKy!'n',LQ!#O]/LMO2SLR!#O]2jO2QLR!#O]2LM!#O]@!tz$O4O2SLS!#O]-!s^$LSO3dQ!'m~/f!#v|&K[QDFO3!#>d$!#Ds%!'mZ@!s+5BLQBH!#Yp$CtQCu!#Ye-JhQKKQBu!#9}/3nO2SL!#lG&!#ZD$!z7&w!z7$NO!#[5G!#\U0!#Qh/A:!#\R&K!'{W0JzQ!#[@1NO2O2!$-84;q!{g+!#R#$R!vQ'j!'oq'Q!'oq:LQO2SLUf0QDTQLUO1O;QDnQ1Sf3QKwQ7\f!'mN/K!&jy%1bQK!%rE%!$qW$QDoQ1Sf4QL<Q22QKhO1SLVfMQ55QDr!sA&;!#H;+@JQLVO1fCQL>Q!'i~$DsO2SLW!'kv/!sw%@B!sS$SL!=E2$DvQ1Sf!34M%3!8:|$SLY!t',LVfDQL>QLW!'jj0f5!#Jx%LY!#QA/LXO3QLYQDy!sj&LVO3!$~N$!t2%P!t2&ZQ!'jU6LXO2SL[O1SL\!'jU3L!%Jt,!$~n-Q!sy&]!sy/L\!'jP3L]!sf,QL\!$~n6RQL6O!$~n,!+#-$SL^!#OZ-_!#OU%R!#OU1!$~n+L_QL^!$~nKU!t3&!'0J-La!$~n7LaO2SLb!z8&!$~n6T!ss&c!ss/d!ue$SLe!$~n1L!$pf%!v'+SL!',[ALe!sa,EHO2SLg!sK/L\O1SLhO!${lcLdQL!'-WcLcQL!1Ab$7QLcO!$~~4L\QLh!sG'!0IK+!s=$O3eSLi!%#@4Lf!%#@+L!'1D/L`!%#@&Lj!%#@ILa!s_&!%#@fL`QL!$/Q&L!'1>5!%#@%Lj!%#@5!+9,$SLkO2SLl!y8&Lk!%#@$Lm!y3&n!#Fx$!sG/2!%#@,LoQ8pQLlQLn!sJ0EWO2SLp!%#@'LlQLl!%#@%L!#c9$!s1%QLl!%#@ELmQLp!vKdkQLk!vK'!ul$q!%#@;8O4QL!4^552jO2SL!-D:A4=!$|]%LsO2SL!-D:/LrO1SL!-D:3LsO1SL!-D:&L!-D:CLrQL!-D:&LuO2QL!-D:&L!-D:VLsQL!-D:&L!-D:,fO4QL!-D:>4!1d'%SL!'0t/L!'0t%TQ!#8$$y!|L'\O2SLz!%#S/mO2SL!4^m/L{O1SL|O!%#VKA!tS'}O1SL~O2SM!&fK2M!&fK+!wA%M0O2SM1QM!&fV-M!&fV/M!&fVS4B!tX&M2O1SM!sa%!%#b$!%IZ&!u\%FBO2Q4\QI<!#P6'0!%#b[!4Wg%!t$$!s6$O!&DQ3!&?V0!t<'ZQIr!%#l-IrO!%#l0Iu!$|S$M!,5-3sQLH!%#l1IuQ!%#l-!sb&O2QM!-AK0!s@'!4\y:4JO2SM!&f>%M6O2Q1tQM6!%#y3M5!%#y7!sm+KO2SM!<Dl%M!%R^%M!%R^4!sI&!%w58LO2SM!+q>%M:!$xz1M!,4e5!s`+MO2SM!+pV%M<QM!+pr2!sB+=eQM=!%$N%!1b~$!%$N/oQ!%$N1o!x9&!xH&!s5%SM!%t^0!s@,!%$Q44!'L/$SM?!vy&?!y30!%$Q$!sK&!%$Q441!sd&@!vp&@!%$Q5!sK&!%$Q14!0P[$SMA!%$T3!sA&!%$T14!-M2$SM!vp$3!%$W3!sF+CeQMC!'dt/SO2SMD!%$d1!sD+TO2SM!%$q0M!%$q-M!%$q6M!%$qAUO2SM!=N]$SMG!vz&G!%$n3!sI&!%$n;VO2SM!4CK$SM!&A@%MI!zu5H!%$n=WO2SM!49T$SMK!zu3J!%$q=XO2SM!=M{%MMQM!=N?2!sB+NeQMN!%TT~!%TTWD!'b3$MO!%TL$MPQ6<Q!'b$I!'au$MO!%TLiSMQ!%TOA!s%$f1!$r|%nO2SM!'oG%MS!#Iy-MR!#7a/!'`mDMT!%,O44!&,g$p+04<!%,O04;!%,O$MU!sC$!s@&!y#'ZO2SMV!sg,QMU!%,O14;p+03G!%,O<4:!uY/!%a:%!uV/WO!%,O~!%,O~!%,O\Ld!%,O3LdO2SMX!'`V'QFEQKh!#?6$YQFG!#Uo$MZ!%,g'Le!se%M!}l$[eQE7QM[O1SM\eQM\QFKQLaQL\!#Q%$FLQ!${w+^O2SM]!'`78M^!%-80LaQL!5A7%!#37%b!s~%O2SM_!#R1+!&s?$M`Q!%-84M_!tx%LbO2SMaO2SM!s0$c!%-8&M`QMc!%-8+L!%:L&bQL!%;:%Md!t8+!#}&$!s<%eO2SMf!%-C/!t~$!%-C,MfQMd!#Tp%U!s`&!%-C-Mb!%'++Ma!%-C6UQLaQM_QM^!%-C'!vw-M^!%}3&f<!#Ln%!#T8+MgQLX!#N-$M^!#N9+YO2SMh!'_e$T!&oD>!8BL$SMi!&oD'!s>+[O2SMj!t:/!%8D&bQMk!#VL+MiO2!#V>4Mg!x0&l!#Uy2k!#Uy2Mm!#N]@Ml!sa,EHO2SMnQ!#UifMgQMn!#O]hLq!#Ua9!#UG24O4QMm!#UG+!vr+n!vS$!%BO$SMoO2SMp!#UJIMk!sb&!v;%q!v6djQM!0ta&Mj!#UM4SMr!&r{%Mp!#UP5X!yQ&sO2SMt!x}'s!#UP$Mu!xb&!4^2%!sG/2!#UP,MwQ8pQMtQMv!sJ0EWO2SMx!#UP'MtQMt!#UP%M!$eo$!s1%QMt!#UPEMuQMx!vNdsQM!'\d&!ul%y!'_e?Mw!#UP5lO2SMz!#UPA?O4O1SM{O2SM!vl$}!#US-MzO1SM~!#P[2M|O1SN!#th$3SN1!#USBMzQM!$2y&M~O2QM}!#US%N0!#USUM|QN!&ra&!tT$!#US%hO4QN1!#US>@!ud$N2O2SN3!#Tp-N3O1SN4O2QLyQ!#UF$9!'<'+9]!#U1LC!#SW%N5O1SN6O2SN7!#U11!s7$!#U1-N7O2SN8QN7!#U1,N7!#U1-N8!#U1S!1$g&N9O1SN:O2SN;O2SN<!tG$Z!%v_'!uZ%H!&$5/Hn!#SF2!#U?W!5+P%1!#U?&h!#U?4!&Gx0!t<'Z!#Sz'!sR%IuO2SN=!#UB+M8!#U74M!&Li2M!}&$!#U7'!#S?%O2!sd$!#M@/7!#U77!#SO&N>O2SN?Q1tQN>!#U,49!#U,4M!#El%M<!#Lv4;!#Tm=NO2SN@!up&!#Ls/!s<'!#Tj7OO2SN!52I%NBQN!&ll2!sB+CeQN!52e%!#S7'!#Tj+4!<nS&!#Tj&!#Ru%O2QM@!#T]2!#S9'!#T]3!#S<%N!52[%N!52[6!#SF'!#T],M!&JN%MB!#TP6!0|}&!#TP0!0|U%!#TM34!sT2!th%!0|j%NE!s3$!#TM4!sF'FeQNF!yi$F!#T@1MHQ!#T3/!=zH&QM!,M%1!#RM'!#T'0!#RC&N!#Sv%N!#Sv5J!#Sv4M!B]v%MM!yf5L!#S^=YO2SN!4po&!yf1H!#S[4M!2<~%NIQM!1&K2!sB+JeQNJ!sW$!&sGvF6!#Rg$NK!#R:/!saA!#S<%6!&s1VG!,jE%NLQ1bQH!%}>%N!Bb-'QN!'J3$SNNQGD!wA&!&s=&4=!&s=94!'25%N!&6_&!s>-!#Ph'NP!t3,!+D}%NO!#Ph~!#Ph~!#Ph]Mh!#JI$Mg!v-+Mg!s9&h!v-$QMYQ!#PU,!sZ%GI!sZ-Ml!sR'!#~@-<Q@KQMg!#~3&Mh!'<},f=QMk!#LY%W!#LY+!8`g$SNQ!'_3$N!#LY>X!sR&R!#LY'Ms!#LL,NS!xN,S!#LL+N!#Xl%!#LL1k!#LL$NT!#LL-Mo!#LD,NU!#EQ@NT!sY$q!#L9hkQMqQMr!#K<95O4QNU!#K<+!ub+!#K<$s!{H&VO2SN!&o]JNS!sb&EHO2SNX!#GlhMy!#K43NY!'_3%N!&oU6Y!#K4$NZO2SN!&nh&N!&oU%N!&oU%N!&oU%!sG/2!#K4,N^Q8pQN[QN]!sJ0EWO2SN!&oU+N[QN!&oU&N!&oU+!s=$!#K4EN\QN!&oUcNZQN!&oU&!ul%`!'_3?N!&oU,L{!#K#%N3O2SN!&oU+L|!#E~/N!4GY$3SN!&oeCL{!sc$!#x&$|O2QN!&oe&N4!#JLUN3QN4!uT'4!#JL+iO4QNbQ4TQL!&oe+L~!#Iy/W!#Iy+X!#Iy'N;!#IF2;O!#Hu'<QN;!#I;-;!#I;/<!#I;SE!#I;&cO1SNdO2SNeO2SNfQ!#I;%l!#I;/l!#I;-I!'^vh!+44%1!#I;&i!#I;4k!#Ch/!t<'Z!#H`'!sR%M!&JL%N?!sN1s!#HN+!#I0'!5U<,M:O2QN!&hm1M!5U45M<O2SNgQ1tQM!5Tw4M!5Tw8!#G~%SN!'[]%N!'[]3!#HI44x!#Gx+!'[Y1!s?'!#Hv8PO2SNj!s`&kQNj!#Hv2!sB'leQNl!#Hv%!#H6&!#Hv,!'9t&2GQMAO2QND!#Hl3!#H-&!#Hl,!#H-$tQMB!#H_63!#H_4!#G[$!1F,%N!y}&Nm!#Hl6!#H>2!#Hl$!#Gv&n!#Ho4!1Ex2!t:%!1E`$SNo!s3$!#Ho4!sF'peQNp!yP$H!#Ho2!5Sz,MKO2QNG!yP2!5Sj5!#H,$tQMM!#H\4L!#H\41l!#Ge&SN!+0A%N!+0A4N!#uG5!#Gl'r!yM2MV!#H]4!yM+[O2SN!;i#$SNtQNs!yM3!sB'ueQNu!sd$!#Hjp!+%8$!#H\O!+%8UGCQ!#HF&NN!+$[44>!#H;:=!#Bf%v!#H;1=!#H;-!$Eb+N!&JF$QN!%xN~!%xN~!%xN^NQ!#H$%!#kA/!s9$NQ!#H;9NQ!#H;%!sZ&NT!sR'!#H;-=Q@KQMk!#H;&NQ!#H;->QNS!#H;%X!#H;+X!#r6$NxQ7\f2!#H;@Y!sR&y!#H;'N!&kI-N!&kI+N!&kI,Ny!#H;6NS!#H;%!&kI/NV!#H;-!&kIAN{!sY$X!#H;gNSQNXQNY!#H;96O4QN!&kI,N!&kI/N!&kI'N!&kIJNz!s_&!$Brf!#Dm$N!&kI68O4QN!&kI6Z!#H2%~O2SO!&j\&N!&kI%O!&kI%O!$bd%!sG/!#H2-O3Q8pQO0QO2!sJ0EWO2SO!&kI+O0QO!&kI&O!&kI+!s=$!#H2EO1QO!&kIcN~QN!#iy&!ul%5!'^4?O!&kL,9!,$9&L}O2SO6!#H2'9_QM1O3SO7!#GzB9^Q9!&A@&9_O2QO6!$Au&!&kLVL}QL!uD'L!&kL,jO4QO7Q4TQM2!#Ga'M3!#Gz-!#n]&31O2SO8!#kK-O8O1SO9!#H7+e!#H72eO!#Gq'fQNe!#H7-e!#H7/f!#H7SF!&A55!&a''!#H'$mO!&kO0!&8S%!#H3g!1f~13j!#H34l!#H3:7!#H3/7!#H3%g!sN1s!#GY+!#H3';Q!#j=/!&k'&QM!'ya1!#Ga'!#H;,!#GV$tQNh!#H83!#GV'!#H8,N!#fZ%N!'2&4!#GX34x!#G/'O!$?i2!s?&!#H,8QO2SO!$?M%O<QO!$?i2!sB+=eQO!$?i%4!1fo44!1fo24!1fo'MB!#H73!1fe5!#GQ$tQNm!#H76!1fX5N!'VY%N!5u@64!1fK7!#G1&O>!#H&4!1fN74!1f1%O?!s3$!#H&4!sF'@eQO@!yG$J!#H&2LQ!#is/!5s}&QMM!yG2L!#H24!#GP$tQNq!#H23!#GP'!#H2,N!$>H%N!$>H5V!#H#4!#G%&O!$BI1!s?'!#H#8\O2SO!+$Y%OCQO!&GZ2!sB+DeQO!?+;$!#H#qr!#H#T!+#STGt!#H#/!+#>24?!#H#:>!#BR$OE!#H#1>!#H#,OF!#4&%bQO!-9:%OEO!#H#~!#H#~!#H#]!'|}%!#ft0!s9%xO!#H#9x!#H#$!sZ'N{!sR'!#H#->Q@KQNS!#H#'x!#H#$HJQ1Sf?QNz!#H#%YQM^!']HDM{!/?$%O!']H0OGf3fM!&i40f?!tI$z!tI'E:QOG!#IJ'@!#BN%!#HS+OH!tY&ZQM^Q!']#:N!$z6$!']#-OIf4fM!#Iu5!'\q-!97w$SOJ!t@/K!z<,K!'\qBOH!#Im$OL!$8P1N!,1'$!#Iu,OM!#DCAL!sa,EHO2SON!#J$gOHQON!#EChO5Q!$8PH8O4QOM!#J}+!vr+n!vS$!>u\$SOOO2SO!+LGJOK!sb&!v;%!+LGcOJQO!,O|&OJO!$8P4OR!'\q%O!+LO6\!yQ&SO2SO!+Kb&O!+LO%O!+LO%O!+LO%!sG/!#K6/WQ8pQOTQOV!sJ0!#K6$!+LO+OTQO!+LO&O!+LO+!s=$!#K6FUQO!#obcOSQO!+LO&!ul%Y!'\q?O!+LO,9W!#lB&5O2SO!+LO+9XQN8O3SO!+L?C9WQ9X!#K6&XO2QO!+L?&N6!#K6UN5QN6!#MT&6!#K6+lO4QO[Q4TQN9!#Jh'N:!#K673O2SO!+L?/O\O!&ezM!23W-O]!#K`1!s7$!#?s%G!s7'SO^QO]!#Kk,O]!#Kk-O^!#KkS!23W,SO_O2SO`Q!#Kq%u!#Kq/u!#Kq$I!02<%!#BI&!#KaWl!#Ka1l!#Ka4n!#Ka:!3Kg/M;O!$eD,NB!sV3s!#JX+!#Ki&NAQ!#Ki'NiO2!s\$!#E@-!#J['!#Ka-kO2SOaQ1tQNk!#Kd4j!#Kd4O!$6m%O!$6m4O!$6m>RO2SOb!uZ&!#EM/!s<'!#Kn-MD!s:%MD!#E=1!s?&SOceQOc!#K^%4!#K^45Q!#K^'NnO2QNE!#KT35!#KT5!'Yl%No!#KT66!#KT4O!/~<%O?!#KT67!#KT78!y;&!#KQ28!#KQ7!+pj$!s0$!#KN4!sC%SOdeQOd!y+$!#lR3V!y+'mQNrO2QN!$6;2V!#KF5!,Lr%Nt!#KF4s!#KF4OC!u{&C!y%5!+&T5!y%+!~V$e!}C&!y%1e!#KP=^O2SO!=n6$SOgQOf!#KP2!sB'heQOh!$be~!$beJH!#L%T!'\D~!'\D'HsQM!'1V%MS!'\9e4!,g\$p+04B!$a~1A!$a~$Oi!sC$!s@&!x@'`O2SOj!sg,QOi!$a~2Ap+03M!'\9<4@!#@E%!3e+%O!?kt'QO!#7<%!'\<~!'\<~!'\<_O!+s_+OH!#My$!'\<&!#My3!'\<'O!1w\$2!sd+OL!'\<5f@Q@KQOH!#L`&HNQOI!#L`'AQOK!#LP%[QM^Q!'\'B4AO!@dxB!sL0!'\;,Omf5!#M$8y!#EM%!#Ls,n!v-,n!'\,BOK!#Ls%o!#Ls-OO!#Lk-!$[-AOo!sY$Q!#L`hKQOQQOR!#Kc99O4QOp!#Kc,!ub'!#Kc$!+Np'Oq!#K`J!s_'!#obf!#H5$O!+Np6;O4QOq!#KR5]!~3&rO2SOs!wF'r!#KR%t!wI&uO!#KR$!sG-!#KR/vQ8pQOsQOu!sJ0!#KR$w!#KR+sQOs!#KR&sO!#KR'sQOs!#KRFtQOw!vCdrQOr!#KR&r!'\,AOv!#KO+O8!#KO&9O2SOx!#KO'O9QN<O3SO!6ibCO8QO9!tJ'9O2QOx!#KO&:!#KOV9QN!,yn&N:!#KO+mO4QOyQ4TQN!+$t+Nd!#KO74O2SO!0OH/O!0OH-O_!#Jz2_O!#JQ'`QO_!#Jo-_!#Jo/`!#JoSI!#o\5!'$$&!tm%IEO!$8a-p!#I'2!#JqWm!#Jq1m!#Jq-M>!#Jg4!$Wz'!vw%@!#Jg$Oa!sN1s!#J,+!#J_'!3l,&1eQO:O2QN!,nF1!#J,'!#J_,!#J,$tQO!$8T4O!$8T8!#Ie%SO{!#9R%{!#Dd4b!#Jg4!#J0&!$2&1D!#JZ5!3oN%ME!#JZ2!s?%SO|eQO|!#JZ%5!#JZ4!+'L&2GQO>O2QNo!#JZ36!#JZ4!#J%$tQO!%/Y77!#JZ4!#IV$!#Il$SO!>_v%O}!#Jg68!#Jg79!#Jg99!#Jg7:!#Jg':!#Jg4!sC%SO~eQO~Q4s!#J5+!#Jg&Ns!y4'mQOAO2QNt!y42s!#Jg4OCO2SP0!v5$C!#Jj3!#J;'!$8>0!#Is%SP1!v1%P1!y75e!#Ju4!#Im%!#Jh2f!#Jh=_O2SP!+PD%P2!yD2!s?&SP3eQP3!#Je~!#JeJ!'[V$!#JeO!'[V~!'[V'IC!#Je/!'[Kc!#J>%p+04C!#Je1!=sC%P4!sC$!s@&!x='aO2SP5!sg,QP4!#Je2Bp+03N!'[K<4A!#qe,P!?7%'QP!~O&!'[H~!'[H~!'[H_!#mO0!#Jb$w!#Jb:!'[H&Om!#Jb&!sd&Oo!'[H5fAQ@KQOK!#Jb'wQOm!#qg'BQOn!#Jb%\QM^!'[B&!#q13B!sk$n!sk+!'[<+Or!%Zd1!'[<2Or!#J;+!%[L-!9ki$SP7!sf2!'[<2P7!sf,!%[L9_!%[L1!9hD$SP8!#K],P9!%,Z%_!%[L;P9QP8!%[LKb!t3&:!t3/;!%[L7P;O2SP<O!%[L<a!ss&=!ss/>!#M2$P?!#s#1P!'lT$!#M:,P@!#G`@P?!sa,EHO2SPA!#MEgP>QPA!skd=QP!/_#&P=O!%[<:!%Zz6P@!#NJ+P!%;$%!z4%P!'r{&SPB!#NJIP;!s_&!#NJfP:QP!#Hj&P:O!%Zz:PB!#NR5!9Zc$SPCO2SPD!xf&PC!#NR$P!-J<$SPFO2Q1qQ!sG/!#NR-PGQ8pQPDQPF!sJ0EWO2SPH!#NR'PDQPD!#NR%P!-kN$!s1%QPD!#NREPEQPH!vKdCQP!-Hk&!ul%I!'[<?PG!#NU+!#L8'7O2SPJ!%+PAJ!$\p%PKO2SPL!%+M-PJO1SPM!#Ks2PKO1SP!63V$3SPO!#OJBPJQPM!uB'MO2QPL!#OJ%PN!#OJUPKQP!'dA&!tT$!#OJ$33O4QPO!%+M>K!ua'P!#OD-PP!#6F$!#Oo3!yj$Q!sQ0QO!#t@MN!#rl,PR!#PD1P!1#@+!v}%PRO2SPSQPR!#PO,PR!#PO-PS!#POSO!#PO6!#t:%N=!$@}/M7!#GS/!#GY&!#POV4!0xR143!#PO-NE!#PO4!#MV&!sH%MEO!%ZV0M!%Z:$SP!3%`3!$}Z$!#Pb/!$}Z+e!$}Z&!$A-$PT!$}Z4!#Pj2!$}Z%!t;$UO2Q1tQPU!#Pu3!sI&!#Pu2M!/L:$SP!/`E%P!/`E4!sI&!$AD0H!#Pu6!s<'!#Pu/!3$z%!$}U7!tH$WeQPW!#Pu%!0xE44!0xE24!0xE0!s5+!#Q11!0xB:4!0xB%PX!vI&X!#Q>6!0x?:4!-1s%PY!vM&Y!#Q>6!0x?74!0x?94!0x?74!0x?'4!0x?4!sC&SPZeQPZQ4sQOj!#Q>1P!#x$&!$AO$P5!|8&Q1l!s3'SP[!ys1!s>&!%YT;bO2SP\!sb&]!v]&]!#Qf3!sI&!%YT;cO2SP^!sm&_!vf&_!z54!sI&!#uj8dO2SP`!#R$6!s<'!#R$7!z-$a!#R$%a!#R$2!s?%SPbeQPbQMQQ!%Ts7!#lZ$p+04I!#N41H!#N4%c!sC$O!#N40gO2SPd!sg,QPc!#N42Hp+03T!%Ts=G!#N4-!>hi%!#Ex-!~Q$!$@s~!$@s~!$@sYP>!#N%$!u~/>O2SPf!#N74P!-<a%PfO2SPgeQE7QPgO1SPheQPhQFKQP;!%Pb%bQ!%T22P;QP:!%T21!sU$O2SPi!#Jo+!%T2$PjQ!%T24Pi!tO&<O2SPkO2SPlO2SPm!%T2&PjQPm!%T2+P!/^P&bQP!#\j%P!#E7&bQM!{5$o!%T#/!ts$!%T#,PoQPn!#MK%b!%T#5PlQ!%T#'Pk!%T#6!tT$Pi!%T#-!vC0!'Wy%!'Z{1FQIFO3SPp!vM/!#G>%ZO2SPqQPqO3SPr!'Z%$PsO2SPt!sk0PCQPCO3SPu!sk6aO2SPvQPvO3SPw!sk&xO2SPy!'Zn$PzO2Q!'Z>$PtQPz!s/$pQP!%KL&IF!'Yf$!tP$!#B{&q!'ZF/!sq$!s/$uQPxQPI!s2$w!sV-v!'Z>4Q!'Z9$c!'W<5Hu!'W<$Hu!'Vf4IFQPq!s=5PCQPv!'Z9-JHO3SP{eQP{Q!'XI7IE!t3%IEO!'Ws9d!'gk%!s3'!'XF=d!#L4%|!s6,!'XI1P}p+04EfJ!zc$|!#RY-~!#W;%dQM^!'XF&M!'XF'!s_&QD_fJQ@KQP~!#W?%O3Q!'X>&4FfK!&X[/!2Yr$!t3,O1SQ0QLXfM!'X;,4FQD_fKQ!s@$!sv%PQ1SfLp+03hQIo!sv,f!sv2SQ1!u'&fQM^f3fM!'X,,fLQ@KQQ1!tv&!st'O4QD_fM!tv0g!tv4!#Yj$1FQ!'Wu/fN!s]0h!s]9!&UPXK!5w'24P!&U@4P!&U@bP!#;\$O!'Wb~!'Wb~!'Wb~!'Wb5!5^n'Q2!&UE-cO2SQ!24U1!s\-!5`X'Q4!'Wb8N!sG+5O!&VF/eO2SQ6!ti1!'Wb,]O2SQ7!sw6P!sw+8!'Wb@!5cR'Q9!&W1P^O2SQ:!sx6!1s['Q;!u@/bO2SQ<!tV<!1,Z'Q=!'Wb6dO2SQ!3,]9!sK+!5iI'Q?!'Wb8O!sG+@!'Wb@!5h|'QA!&X_9e!&X_hkQ!'Wb9k!'WbHkO4SQB!&Y&1QB!&Y&JmO4SQC!&Y,_i!&Y,-h!&Y,Aj!&Y,@4GQP`!&Xx:4F!&Xx4i!tC&QP`!&Xx$4E!#4~$f!&Xx44E!&Xxjl!&Xx2iO!&Xx%h!tv$!'W_~!'W_~!'W_~!'W_\!}T+L!'V3$!}\,>O2SQD!s;2CO2SQE!&e{4KK!&e{&LE!#3NA!2Wd'QFQ!'@m6KiQ!'h2$!&S@C!sy+=!sy&Q!&f<%SQG!&f?/A:!'C:&!&f?1LG!sk%!&SM+iO2SQHO2!&f9$!'g5'J^Q!5t[63o!uC+I!#4s&SQJp+03mQ!&Y8$l!'X[L!&\K3D6!&[q:O1SQ!2<Y$KQQKO2O3SQL!&[s%!/Y6$!/Kz-7[O!/Kz,`!/Kz&!-:U$QMO4SQ!&[l&!u3'!'+?4!&[d/QO!uR'QD_f1!#C-/!>h\$SQP!#Dh-QO1QDcO3SQR!&\;,QSQ!&\;-QLO2SQ!$_i$!&\;+LPO2QQT!&\;2QL!&\;@Q!&\;'Q!+Hy$!&\;%!s^$QU!&\;41!&Xh%QH!''J+QMO3O3SQVQ2>QDjQQR!&\IVQIQJ!/pz$QJ]QJ^!zG/LG!|K$\!#=$0JO2SQ!|n'!{42Ki!{4&!|/D!}u'!}h7A:!}h:Q!3Ba23!/%Y$!}_4;q!}_+!&\I$n!v_&LP!&\I'm!&\I:QSO2SQXQDlQ1Sf1QQP!&Z@+QV!&|W$!/L[$QVQQPQQQ!'/i%QV!&{Q2!}e$!{3$!$nv&QPO2Q@MQQHQ;V!x2$!&{g%!zY%!/Lc&!s5$Q7`!/Lc,`!/Lc-QX!&^0,!tq&fA!&^0-Q!%`a+QP!&^05!'+M0!9zw$SQ!&\N/SQZQ2FfKQ!&^J'2QQ!&]E,DsfB!&]E$!&^:02QQZ!'}b$!&^2&!;]U%3!9x[$SQ[!'$L,F!&_2$!&^23!'0Z&Q[!#Mn/DuO3QQ[!&^2+!/In$!&^2+l!t2&\!+]#1!&]w2Q\!s~-!$%Q,!>Sh$SQ]Q!/II@Q!&]w-!+]g8!t6$7!&\X-Q^O!$%a,!9gS$SQ_!sH/`!#[<%n!s`/!$%a/Q`QQ_!$%aJ4!9Qg$SQa!t3/b!$%a7QbO2SQc!{v&!$%a54!-IK%Qd!ss/!-A]$SQf!$%a1Q!,Ff%!+]w+Qg!#zo@Qf!sa,EHO2SQh!+]wgQeQQh!skddQQ!-;a&QdO!+]wNQg!$%a+QbO!$%a,Qa!$%a&Qi!$%aIQ!v@%a!$%agQaQQa!uK'aO!$%a:Qi!$%a44!#51$SQjO2SQk!#3s&j!$%a$Q!&52$SQm!#KS$!sG/2!$%a,QnQ8pQQkQQm!sJ0EWO2SQo!$%a'QkQQk!$%a%Q!'Bj$!s1%QQk!$%aEQlQQo!vKdjQQ!&2[&!ul%p!&]]?Qn!$%a5FO2SQq!$%aA!0HS%SQrO2SQs!$%a-QqO1SQt!#},2QrO1SQ!,_G$3SQv!$%aBQqQQt!uB'tO2QQs!$%a%QuO!$%aTQrQQ!&^T&!tT$!$%a%BO4QQv!$%a>Z!ua'w!$%6-Qw!#4K$!+]w23IO2SQ!&^0/QxO1SQyO!$%dK]!t@'zO1SQ{O2SQ|!$%j1!s7$!w9&G!s7'SQ}QQ|!$%j,Q|!$%j-Q}!$%jS^!tX'~O1SR!/rW$!$%p$M!8;w/M!8;w/NIO!$%pf!@2&&!$%p&BO!$w424!&%f0!t<'ZQP^!$%z-P^O!$%z0P!@81%R1!sa3sQP`!$%z1PaQ!$%z-!sb&O2QR1!#{,1a!$%z7!#wP'fO2SR!+]k%R!wk$tQR!-h=4!sI&!$&/2Pd!s`&4!uN%R4!#zx4d!$&/4!tL+hO2SR!&^x%R6!#z{1R!-hK>iO2SR!&^k%R8QR!%AG1Q!sB+9eQR!,1E%4!-m0%!$&O-KQ!$&O1!+PF$O!$&O&!+PU%R!,U~3!s@&!$&R5!+Q;$SR!,4k%R!A0}6!sK&!$&R5!&$=%R!${Y%R<!$&R6!7ZB%!$&R1!,NK%R!,|74!sA&!$&U2!&$l$SR>!s3$!$&X4!sF'?eQR?!&]E/oO2SR@!$&e1!sD'50O2SR!$~y'mQ4xQRA!$&r,!s3+!zh/!s;&!$&o:51O2SR!%CW%RC!vz&!$UW4RB!$&o?52O2SR!&_O$SR!%I-%R!%I-3Q!sI&!$&o753O2SR!&^x%RG!zu3F!$&r<54O2SR!%hJ%RIQR!0Sn1Q!sB+JeQRJ!$Uw~!$UwJ!&]E-G@!&]E$RK!&1\$RL!&]ESRK!&]EjRM!$V>>!#HN&f!9t%%1nO2SR!|0'O!#I7-R!$zBQSRP!$/P5!5L2$p+04X!$/P1W!$/P$RQ!sC$!s@&!y#'6O2SRR!sg,QRQ!$/P2Wp+03c!$/P=V!uY/!%;:%!uV/SO!$/P~!$/P~!$/P\Qe!$/P3QeO2SRT!+cn4Qf!sM%RTO2SRUeQE7QRUO1SRVeQRVQFKQQb!+`Q$41Q!/>I+`O2SRWQ!+Y~4!&],$RX!$/y0QbQQa!$/y1!s~$O2SRY!#Q/+!'hX$RZQ!$/y4RY!tx%QcO2SR[O2SR\O2SR]!$/y&RZQR]!$/y+Q!+o`$!s1$!&]8$SR^!t8+!#Sn$!s<%_O2SR`!$0+/!t~$!$0+,R`QR^!#Sn$41!s`&!$0+-R\!$0++R[!$0+541QQbQRYQRX!$0+'!vw-RX!$~#':!#L>%!#S6+R!-o_%42QRX!#Ma+!uy$b!$}v%LV!%KY,Rcf0fR!%nP=43!se&d!%nP'!s>+!xH$e!tM/!Avo'QRf!#U]+RdO2!#UO4R!-p#%Rg!#U22j!#U22Rh!#N@@Rg!sa,EHO2SRi!#U2gRaQRi!#O@hQp!#U&I4O4QRh!#U&+!vr+n!vS$!AOp%RjO2SRk!#U,IRf!sb&!v;%l!v6deQR!3S{$7QRe!#U04SRm!%r/%Rk!#U354!yQ&!u?$o!x}'n!#U3$R!'2}$SR!8$I%!sG/2!#U3,RrQ8pQRoQR!sJ1EWO2SRs!#U3'RoQRo!#U3%R!4Rp$!s1%QRo!#U3ERpQRs!vNdnQRn!vN'!ul$t!&]@?Rr!#U35!x%$u!#U3A[O4O1SRvO2SRwO2SRx!#U6-RuO1SRy!#PQ2RwO1SRz!#EA$SR{!#U6BRuQRy!uE'yO2QR!%$=&R!-&YVRwQR!-&Y&R!-&Y+3DO4QR{!#U6>\!ud%!yM$}!#Tf-R}O1SR!-'+73KO2SS0!sT/S!#4U$!#U9I!/uI&S1O1SS2O2SS3!#U91!s7$!#U9-S3O2SS4QS3!#U9,S3!#U9-S4!#U9S!/tP&S5O1SS6O2SS7O2SS8Q!#U?%V!#U?/V!#U?$P0!#CK'0!#U7[!0w]%1!#U7&D!#U74F!#O7/!t<'Z!#Sr'!sR%PaO2SS9!#U:+R!'3[5R!8iV2PdQ!#U//d!#U/'!'3[1!#S^'!#U/0!#ST&S:O2SS;Q1tQS:!#T}4!'3Q5R!'39%R!'394R!'39>jO2SS!%'0$!#Lx1!s<'!#To7kO2SS!8jW%S>QS=!#Lx1!sB+?eQS?!#To%!#S<&!#To,MQ!#To1!-wk&QR<!#Tb3!#S>&!#Tb3!#J7%S@O2!vQ$@!xQ0!#Tb%!#SK&!#Tb,R!,Vg%R!-'o6!#SF%!#TU2!Ag}&!#TR2P!sT2!th%!/s<%SA!s3$!#TR4!sF'BeQSB!yi$!,_C2R!1$E&!#T8%D!#T8&R!%Q60!#RR+!#T00!#RH&S!#S{%S!#S{5!'2B5R!$U'%R!%r`4R!'2&=55O2SS!tX&!yf2D!#S`4R!8gQ%SEQR!5xq2!sB+FeQSF!sW$!%r]p!-QG$!#R1'!sSA!#S3$!-QGUHGQ1bQG!FF5%S!#4L&bQS!1F]%SH!-QH44Y!%rs:!&vL%S!-Px%!s>/!#PT'SJ!t3,!#^s%SI!#PT~!#PT~!#PT]Rb!#J:$R!-s3+R!-s3%Rb!v-$!,\^4RbQ!%$<$RcO1O1SSK!sg-Rg!s_'!#}L-:Q@KQR!-s='RbQRc!#Lz';QRf!#Lj%3!#Lj+!0G&%SL!&]>$L!#LW>!0F>%SM!#LW'Rn!#LJ,SN!x[,N!#LJ+SMO!#LJ6f!#LJ$SO!#LJ-Rj!#LB,S!%m{ASO!sY$l!#L7hfQRlQRm!/=K=SP!#K:+!ub+!#K:$n!{U&QO2SSR!#K:ISN!sb&EHO2SSS!#GjhRt!#K23ST!&]>%SR!#K255!#K2$SUO2SS!4,W&SU!#K2$SW!wR&XO2Q1qQ!sG/2!#K2,SYQ8pQSVQSX!sJ0EWO2SSZ!#K2'SVQSV!#K2%S!+G=$!s1%QSV!#K2ESWQSZ!vFcSUQSU!#Gt%!ul%[!&]>?SY!#K2+Qx!#J}%R}O2SS\!#JZ'Q!#JR0R~O!#JJ$S]!#xZCx!sc$!#wc$yO2QS\!#JJ&!&<BVR}QR!&<B&R!&<B+3EO4QS]Q4TQQ!%K;+Q{!#Iw7LO2SS^!#Iw/^O1SS_!#Iz'S!'#s2S!'#s+S8QS!'#h-S!'#h/S!'#hTa!#I<&`O1SSaO2SSbO2SSc!v%$Z!%B|'!t|%NsO!#wU,P!#u\3!#IDW!&-x&!#ID&E!#ID4!67>0!t<'Z!#Hi'!sR%R!un$bQS;!sN1s!#HW+!#I9&R!$sT'eQR6O2QS!#sC0!#HL+!#I1,R8O2SSdQ1tQR8!#H~47!#H~41l!#H/&SS!tv&Se!#BI3!#HR34x!#H%+f!#B?2=!#I#=lO2SSg!s`&hQSg!#I#2!sB'ieQSi!#I#%!#H?&!#I#,NQ!#I#'R=O2QS!'#A4N!#Hu4!#H7$tQR!-%76!#H7'!#vL3!#Gz$SS!#kW%S!,V>6!#HG3!#Hu$!#H#&k!#Hx4Q!#Hx7!'L:%S!s3%!#Hx4!sF'meQSmQ4s!#H>+!#Hx'!A{d,RGO2QSC!yP2!A{T5!#H6$tQRI!#He4!&<G51l!#Gn&SS!%_r%Sn!yM5!#uU5!#Gu'!0AT2!s?&!#uH87O2SSp!s`&qQS!0AT2!sB+reQSr!sd$!#Hsp!'#1$!#HsO!'#1UNLQ!#Hh&SH!&~h5Z!#H]:Y!#B{%s!#H]1Y!#H]-!5/B%1bQSt!#H]%s!#H]~!#H]~!#H]]S!-JZ%!#kT0!s9$SL!#H]9SL!$HV$!sZ'SO!sR'!#HP-;Q@KQRf!#HP&SL!&]S-<QSN!#HP%4!#HP+4!&AS$Su!&]S$K!#HP>5!sR&v!#HP'SU!#HP-!&b{+Sw!#HP,v!#HP6SN!#HP%x!#HP-SQ!#HP-y!#BmAx!sY$S!#HPgSNQSSQST!/<a=Sy!#HP,!ub'n!u}&!#4%$SSz!#HMJw!s_&!$Bhf!#E&$S[Q!$B`48O4QSz!#HG56!#HG%{O2SS|!wF'{!#HG%}!wI&~O!#HG$!sG-!#HG-T0Q8pQS|QS~!sJ0EWO2ST1!#HG+|QS|!#HG&!$;f$!s1%QS|!#HGF}QT1!vCd{QS{!#HG&{O2ST2!&]S?T0!#lS5JO2ST3!#HT%QzO2ST4!#l0-T3O1ST5QQ}O3ST!-J6CT3QT5!tb&T5O2QT4!$B$&{!#HLUQzQQ!uY'Q{!#HL+FO4QT6Q4TQQ!9VS+R0!#HL7MO2ST7!#HL-T7O1ST!/<v+Sb!#HL2bO!#H-'cQSb!#HL-b!#HL/c!#HLSb!%Ca5O!'w;/OB!#H@-Og!#H@gF!#H@1F!#H@4H!#H@9!#Gp&!sR%Pd!#H@%d!sN1s!#Gf+!#H@'!{4$!#jS'R!'Hw'R!'Hw1R!'Hw5!#Gc$tQSe!#HE3!#Gc'!#HE,S!#fp%S!/6M4S!9TS5!#G<&T!/<n2!s?&!#H:8mO2ST!/<R%T;QT!/<n2!sB+<eQT!/<n%!#G\'!#H:,OQ!#j;1!1g_&QR!'v>3!#Gk'!#HD,!#G^$tQS!-nw6!#G^'!#HD,S!&/S%SA!#H76Q!#H77!#G>%T!$?]5R!#H77!0]-%T>!s3$!#H74!sF'?eQT?!yG$!'HU2R!'HU0R!'HU'R!&9@1R!'HU5!#G]$tQSn!#H?3!#G]'!#H?,S!$>c%S!$>c5R!#H44!#G6&T!/<n2!s?&!#H488O2ST!/<R%TBQT!'O$2!sB+CeQT!/<nv!&]`$!#H4O!&]`X!#H4-!&]`3[!#H4:Z!#B_$TD!#H41Z!#H4,T!0%K+T!#V6%TDO!#H4~!#H4~!#H4]u!#Gy%!#g>/!s9%!/a$$!#H45u!#H4$!sZ'Sx!sR'!'Gv3SN!#H4'u!&]`-=QSw!#H4%5QRX!&]`DRv!$m}$HO!&]`0TFf3fK!%kU1=!tI$wO!/;|+TF!'$+,!#B[$!#H`+TG!tY&6QRX!&]`;R|O2!&]`1THf4!#J&7!&]`,4!$>:%TI!t@/!#q%+TJ!&]`BTG!#Iz$TK!$8p1S!0An%!#J&+TL!#DP@TK!sa,EHO2STM!#J5gTGQTM!#EPhT!$ftJ8O4QTL!#K2+!vr+n!vS$!#z#$STNO2STO!#K5ITJ!sb&!v;%P!v6dIQT!6}a&TIO!$8p4TQ!&]`%TO!#KC5!0W0%TRO2ST!1'<&T!1+%%T!1+%%T!1+%%!sG/!#KC/VQ8pQTSQTU!sJ0!#KC$W!#KC'TSQT!1'l&T!1'l+!s=$!#KCETTQTW!vNdRQT!1'l&!ul%X!&]`?T!1'',S!'%p&S!|p$Y!#K6'S_QS4O3STZ!#K-BS^QS!'%p&S_O2QTY!#K-%S2!#K-US1QS!%L>&S2!#K-+HO4QTZQ4TQS5!#J`'S6!#K-7OO2ST[!#K-/[!$7MNc!%hF,T\!#KX1!s7$!#?s%G!s7'ST]QT\!#Kc,T\!#Kc-T]!#KcSd!tR/^O2ST_Q!#Ki%f!#Ki/fO!'&S0!%_b%!#Kqg!1%j14H!#Kq4!1%j:R!'&S/R!'&S%!w}&!&:_3s!#Jh+!#Ky&S=Q!#Ky'SfO2!s\$!#EP-!#Jk'!#Kq-hO2ST`Q1tQS!'&V4!#Jp'!#Kt,T!%x1%T!/;]4T!/;]>nO2ST!$:,&!#E]/!s<'!#K~-R!&=5%R!%dl1!s?'STbeQTb!#Kn%!1%144!1%1,SkO2QSA!#Kd3!1$r5S!/^G%Sl!#Kd6!1$e5T!#Nz%T!$6l7!1$X74!-U0%!#Ka3!1$U74!#|L$!s0$!#K^4!1$R%TceQTc!y+$!#lo3!2PB,SoO2QS!$6a2!2P25S!'&8%S!'&84!#JR'!#KV,T!&3O%T!'0Y4T!/;]=59O2STd!}S&!y%1d!#K`=:O2ST!&;D%TfQT!01b2!sB+geQTg!$c8~!$c8JH!#L9T!&]p~!&]p-R!#H,%RO!&]pf!0z_'4!0z_14!0z_%Th!sC$!s@&!x@'<O2STi!sg,QTh!$bQ2]p+03i!&]p=\!#@U%!+2}%T!'Jl+T!+^o%!&]p~!&]p~!&]p_TG!u~,G!#N1$!/;-DTH!%A{$!sd+TK!&]p6>Q@KQTGO!/;'+TH!#Lp'?QTJ!#L`%7QRX!&]pD]!&]pG]!&]p5Tlf5!#M88y!#E]%!#M',m!v-,m!&]pBTJ!#M'%n!#M'-TN!#L{-o!#F0A!#JG$P!#LphJQTPQTQ!/:w=To!#Ks,!#A++!u}%!#p#%T!+;|JTm!s_&!#p#f!#HE$TXQ!#p#4;O4QT!+;n54!0{@%TqO2STr!wF'q!#Kb%!$\g$STtO!#Kb$!sG-!#Kb/uQ8pQTrQTt!sJ0!#Kb$v!#Kb+rQTr!#Kb&rO!#Kb'rQTr!#KbFsQTv!vCdqQT!4\y&Tq!&]pATu!#K_+T!/:w&S5O2STw!#K_'T8QS8O3STx!#ogC!sS$!tJ&8O2QTw!#K_&!'&AVS5QS!'&A&S!'&A+3IO4QTxQ4TQS!1Nl+Sa!#K_7PO2ST!4-_/Ty!#K_,T^!#K22^O!#Ja'_QT^!#K#-^!#K#/_!#K#Se!#od5!&Ru&!tm%P2!#Jy-P!2uDg4I!#Jq1I!#Jq-R!-he5!$XH'!vw%<!#Jg$T`!sN1s!#J,+!#J_'!:Aj&1eQT9O2QSh!#J_1g!#J_4!#J,$tQT!/:o4T!/:o8!#Ie%ST!'[z%Tz!#Dd4a!#Jg4R!+9;7R!+9;5R!&`A%R!#i%2!s?&ST{eQT{!#JZ%Q!#JZ4!#GY&2GQT=O2QSl!#JZ3R!#JZ4!#J%$tQT!$8^7S!#JZ4!#IV$!0rD%T|!v+&|!#Jg6T!#Jg7U!#Jg9U!#Jg7V!#Jg'V!#Jg4!0PY%T}eQT}Q4s!#J5+!#Jg&S!03X'mQT@O2QS!03P1!#J8'!#7l,TBO2ST~!v5$!/:o4T!/:o8!#Is%SU!%iK%U0!y75d!#Ju4T!'%Z7T!'%Z=5;O2SU!64:%U2QU!64V2!sB+3eQU!&]s~!&]sQ!#JhO!&]s~!&]s-!#Jh-!&]sd!#JA$p+04_!#Jh1^!#Jh$U4!sC$!s@&!x@'=O2SU5!sg,QU!&]s3^p+03j!&]s=]!#qx,U!&]s+U!&]s~!&]s~!&]sf!#mb0!#Je$!/:=CTl!#Je&!sd&Tn!&]s6?Q@KQTJ!#Je'wQTl!#qz'@QTm!#Je%8QRX!&]s'!#qD2@!sk$mO!/:14TqQ!/:1@T!+]/'O2O!%[H+4:!#ES$U7Q!/:1@U!&]s-!%[H74;Q!%[8/4;!t%&!&]s-U!&]s%!sC$!s>+!%[8/U9QU!&]sK4>!t3&!&]s-U!&]s8U;O2SU!&]s8Nv!sf/=!#M$$U>!#s,1NvQ!#s,1U?!#GV@U>!sa,EHO2SU@!#M;gU=QU@!skcNv!un$NQ17QNvO!%['NU?!#N@+U!&]f/U!&]f'UA!#N@IU;!s_&!#N@fU:QU!&]f&U:O!%[':UA!#NH5?!yc&BO2SUC!xf&UB!#NH$UD!xa&EO2Q1qQ!sG/!#NH-UFQ8pQUCQUE!sJ0EWO2SUG!#NH'UCQUC!#NH%U!2K0$!s1%QUC!#NHEUDQUG!vKdBQU!2~3&UB!#NH=EO4QU!7vp53SO2SUH!%+sA!1>T&UIO2SUJ!$?f-UHO1SUK!#Kf2UIO1SU!&#=$3SUM!#O=BUHQU!/?b&UKO2QUJ!#O=%UL!#O=UUIQUL!su'L!#O=+OO4QUM!%+p>!0v0&UN!#O7-UNO!%[$8VO2SUO!sQ0OO!#tCM!0/D-UP!#P71!s7$!w0&G!s7'SUQQUP!#PB,UP!#PB-UQ!#PBS!/d;6!&Q7&S9!#t5/Pd!#GF/!#GL&!#PBW!/d314!/d3/SA!#PB4!#MI&!sH%RAO!%Zg0R!'Ou%UR!sa3!$}s$!#PU/!$}s+e!$}s&!$A1$UR!$}s4!#P]2!$}s%!t;$!7qA%US!#Ph3!sI&!#Ph2R!&_Z%U!7tQ%U!7tQ3!sI'!$AG0!'/Z7S!'/Z5R!6_s%!$}n7!tH$UeQUU!#Ph%!/dY44!/dY,!#O%$!&\l&!#Nb%!s5'!#P|1!/dm5!sV%!0U-%U!3#P%UV!#Q16!/dz:4!/dz%U!%Nf%UW!#Q16!/dz74!/dz94!/dz74!/dz'4!/dz4!sC&SUXeQUXQ4sQTi!#Q11U!&]c0U!&]c-!s3+!yp/U!&]`@5>O2SU!:]3%UZO2SU[!v]$Z!#QY3!sL&!%Yr;?O2SU!&^R%U!#n{%U]!z54!sI&!#u]8@O2SU^!#Qs6U^!#Qs=AO2SU!2'U%U_!#Qp2!s?%SU`eQU`QRMQ!%U97!/a>'4!/a>14!/a>%Ua!sC$O!#M|0CO2SUb!sg,QUa!#M|2dp+040!%U9=c!#M|-!8+~$!#Eh/cO!$@v~!$@v~!$@v\U=!#Mq$!u~/=O2SUd!#N#4U>!sM%UdO2SUeeQE7QUeO1SUfeQUfQFKQU;!%Q@%>Q!%Th2U;QU!&]c2!sU$O2SUg!#J_+!%Th$U!;6<0!tO&g!tO&<O2SUiO2SUjO2SUk!%Th&UhQUk!%Th+U!&]c+U!&]c%Ul!t8+R_O2SUm!%T]/!ts$!%T],UmQUl!#M;%>!%T]5UjQ!%T]'Ui!%T]6>!sz$g!%T]-!vC0!&]c7!#G#'YO2SUnQUnO3SUo!sG6ZO2SUpQUpO3SUq!&]'$UrO2SUs!sx9[O2SUtQUtO3SUu!sG6aO2SUvQUvO3SU!&]}%UxO2SU!&]}%U!&]}+UsQUz!s/$oQU!'LM&Un!&]}$!t]$!s:'p!&]}/U!&]}&UuQU!;5N&Ut!s^&!&^,,U!&^,;4?!&\x5O!BOT%Of!&\M4UnQUp!s=6tQU!&^,4U{eQU!&^,9P2!t3%P!&]Z:4@!&^,,4@!&^,9Ok!sG,!&]x1U|p+04afH!#4j+@!#4j$!#Ru,}!#WJ%@QRX!&^&&K!&^&'!si&QD_fHQ@KQU}!/3l+!&^&'bfI!&6J-4A!t32O1SU~QDufK!&^&-bQD_fIQ!s@$!&^&,Jp+04D!&re%!sv%B!u'3V0!u'&BQRXf3fK!&^&-JQ@KQV0O!/7-'!st$!&^&$!&_z/4C!tv4!/7''!&^&0L!s]0D!s]9!-4TglO!-4T3l!&^:4l!&^:b!8i:$4k!&^:~!&^:~!&^:~!&^:5n!&Jh&V1!&D7,5?O2SV2!&C_2!sE+2!s\+3!&^:8j!sG+!#4?$!s`+AO2SV5!ti1!&^:+59O2SV6!sw6l!sw+7!&^:?5!/8@'V8!&^:O5:O2SV9!tI6m!sx+:!u@/>O2SV;!tV<1!s\+<!&^:55@O2SV=!ta6!sj/3!sj+>!&^:8k!sG+?!&^:@!&P?'V@!&^:85A!&^:g5G!&^:95G!&^:G5GO4SV!=5:2V!=5:J5IO4SVB!&^:^5E!&^:,5D!&^:@5F!&^:AcQU^!&^:;b!&^:35E!tC&QU^!&^:%aO1p+05B!&^:5a!&^:i5HO4SVC!&^=/5EO!&^=$5D!ty$!-kT~!-kT~!-kT~!-kT>VD!~:7!~L7QW!&^'1ZO2SVE!s;2_O2SVFQQ2O4SVGQ!&nV'Q4QKKQ!&mx%!&mk1!~e5!9Rh'VHQQ7QQ8!t1/aO2SVI!s~'9QK!9Ta54L!sh+JO4O4SVK!&^nL!9Xz'VLQQ:QQ;O4SVMQ!&mW'Q=QA!&n;6M!s^+N!u]%!&mJ0Q!6[>24EO2SVOO2QQ@!uW/`O2SV!7KW&QA!&_A74K!t;+Q!#5x$SVRO4p+04IQQOp!$Uf$!&_AG!-<Z1G!s51!-<i07]!&_I,VSO!&_\2VT!s95!-<&$KQVUO2O3SVVQ?LQ!3:c-!-fz-V!9=c%SVW!-=,5!t@$!&`:,^!&`:&!'/^$VXO5SVY!-qv;!zO2D?!zO-!y7'VRO4SV!$5T%!-=c5!-=f$OO1SV[O1SV!/9i+V]O2SV^!wA5O7SV_Q!&`X-VVO2SV!1?\%!&`X'QOO2QV`!&`X2VV!&`X@V!9Uo'Va!sx%!&`X$!s^$VaO3dQ!3:`/!&`X'VO!&`X+VXO3SVbO3SVcQ2>Q!3:?FVW!3:?CVQ!zp,[O2SV!4~/$QVPQQAO4SVe!|4,Q?QKK!{q$!{s/fO2SVf!su'!}<1KiQ!|y%SVg!~=D!#4Y%SVhQ!#4O'i!x~0A:!#4O9VH!}p3FO2SVjO2!#4I$!#4<-;qQV!/:j&Vk!3;%%4!5y'&QO!&a2&4I!&a2$2!&a23V_O2SVlQDL!&_?$!#La$E!$xA$Vm!3:v+Vcf@QDOQDPQVcQVmQ1bQVm!#M++!&aI%Vc!&aI2VOO2!|B%!$r_&VmO2Q@MQV!x~$VX!&aI&!tE&!&aI&!s5$Q7^!&aI,^!3:I&QDTQVl!3:D,VDQ!|V'!{|7Q!/F7A!-q;0!#4</!#4W-!#4u4!s/%!8:X'SV!B[i'SVo!#4G-!9Q1DVq!#4j&q!#3g$r!6'p;!st$!4uJ8!tD$2!81$1!uS9{!tS7sQ!4ue$Vs!tS%tO4SVu!#5<%!w%'!6+@'JoO1SVv!&na51GQD[!t#/wO2SVx!sP6!#5+-yO2SVz!/Gr1V{!#5=6!#5:0rO2SV|!#5:1V^O2QV|!#5:3r!#5:Au!#5:'}!#5:/rO1QV}!/GrG!#3r1D?!#3r&VfQ!#3F&VkO4SV~!}i$!%&b$IQ!/ET?;5QK0O!#6P'^!4sQ+VtO!6+B+V!/EV7V{Q<pQVvQV]QVwQVy!/EV%V!&Xc&!wh$W!,`+&Vy!/EY-QK1QVzQK5O2SW1Q1!/Dq?!s+-!/DP5W2O2SW3O!-r]&W!t1'!#3>'K5!tL%2QW!,><$CQW3O!/DP6V!&,5$2SW5QK<QVy!/DK0W5QW3!/DK+W1!s5&!vE&zQK=O3SW6QK?!s4$!/Cu-W6QW3!/Cu\QC!#Zv2m!#Zv4m!#Zvbm!#Zv$l!#Zv~!#Zv~!#Zv~QV@O4Q!#VM'V>Q@_QV?!#Vp0BO2SW7!sc1cQV9QV:!#YH-V<!#Y,P;O2SW8QV1O4Q!#[x'V3!#XB,!#[51!s+&!#X5,!/lj'W9Q@xQ!#[$$!tF'V8!#WW9B!#WWhH!#WW'VC!#WGFHO4SW:!#WG1W:!#WGJJO4SW;!#WG_F!#WG-E!#WGAG!#WGAdQU!6,';4c!#WG4F!tC&QU!6,'%4b!#WG$C!#WG5b!#WGjIO4SW<!#WG0F!#WG&E!ty$!#WG~!#WG~!#WG~!#WG>W=Q!#<~%QVz!#=#4QKIQ!/BP=!#>21!#I<$W3!#Sy%!#>:5W>!t:%!#O`5GQV[O1SW!B{L+2SW@!#>b6Q!/At1Vz!/At'KUQ!/@}UVJ!#M#+\O2SWA!#M]%IQQ9O4SWB!#Ky+VHQ<CQQ8!#M]0gO2SW!su+!#Lf0Ki!#Lf%SWD!#M]D!#O$1WE!w$0A:!vx-!u90L!#MZ2GO2SWFO2QQ;O4!#O>/;q!#O>%O4SWGO4SWHp+04KQ!w5%J!/83:W6QW3!/AF,W=Q!x>'!wo7Q!/AFD!#K07!#KH<!/A4,W!7LE,SWJO!#BR3!-nn3SW!-n^&W!-n^$WM!/A4/!#K4-W!-n^0!sA0J!#Xr/1dQWIO1SWN!#Xz%WN!t'%OO4SWP!|HQ!#E0:!/@`1WQO2SWRO2SWS!|w:!|t9GQ!|l1T!|l8!#K+-WMO2SWU!#K+1W@O2QWU!#K+2W!-p/A!v,$O4O2SW!/Kr/!s^$WV!/@f8!zZ+T!zZ@!/?g$W!3_U,WOO3O3SWWQWR!#TY%WW!#TY2W3O2Q5YQA5O1SW!7<k%!sI'W2Q!s9&<PQW3!xL$O!/?N$!sA'!/?N/Vj!/?N%VXO2SWYO2SW!xO$!/3D/!/?2=W!9|a$W[O3!/4D<!/?&24!@cM$SW\!#}G0!s~$!yA%]O3SW!sJ$_!#KK+`Q!/?&34FQW!3_e$!sD%!/?&JW\O2Q!t4%a!u/7!tE,Q!/>};4F!u=&b!$%=,WcO1SWd!/>}0WbO2SWe!tA$QW]!/>}%!/>q3WdQWeQ!/>Y'WeQWdQL5QWcQWb!$4i%!s2%Wb!$Zo/FQ1bQ7!-mx-WfO2QWc!$4M%F!sC/3O4SWg!sf&!sr%!#P\$!tt%h!/>T3W]!/>T2Wd!vZ&i!s6&e!s6$!/>T'W^Q!/>T'!/>J;4H!v]&j!$,l/Wk!sr%2O!/>J0W_O2QWa!/>J5We!/:t$!/>E&Wb!/>E/WefAQL>Q!/=l'!w,&5!us$!-DR&!v#%WcQWh!v9'!w0%g!/=l>VjO2!z?&SWl!#^`%!zQ&!/=l8Wl!/<q3WlQ!|NAWiO2SWm!/=l:WZ!sy5Z!sy<!sn%!#Sd%jQVbO3SWnQ@MQVj!#`y&!u2+!/=g&Wn!vh$[O5SWoQ!tY/!s5$!/=gkn!$094n!#TA4n!#TAb!FTc$4m!#TA~!#TA~!#TA~QV8!#RY-W9Q@_QV7!#TA0CO2SW!4@-0@cQ!#ST&!#TA+3!#TAP<O2SWq!#Uk5!#TA'!#U^1!s+&!#TA,!0<V'WrQ@x!#Uy%!#TA'<!#TA9!@nBh5I!#TA'W<!#TA7V!'cc2V!'ccJ5!@mwa5!@mw-5!@mwA5!@mwA4!@mw+!#Z<$s!#T8;!@mw45G!tP&QWs!#T8%!$Of$5!@mw54c!#T8j!@mw25!@mw&5F!tv$!'cm~!'cm~!'cm~!'cmP!#Q&1WS!#Q&&WCQ!#PV&!#N{$tp!#GG;!'`?K!#N/'!#Ne1GQ!3qr+SWuO1!s$ASWv!#Mz&v!#Lu$w!/=Z;!st$!#Mz8E!EiQ$3QVXO4SWx!#M\%!u`'!#V;5!u&'K!:be1SWyO2SWz!v9'QW^!#~u,W{!#L[0wO2SW!#pa2WTO2QW!#pa3Ww!#L[Ax!#L['!#pa/!s^$W}!/=d<WFQVb!/=d$W[!#D'%!'`ARVNQQ7!#VG$Q<QQ=!#V--VL!yc$;!#Wg0hO2SW!79m&!#Vs1Ki!#Pt%!#WdC!#Y/1!{$0A:!{$-!t{0!/q~24HO2O2QQ2O4!#Y?/;q!#Y?%O!'`A$4L!vQ'T!#~5'K!'`A:W{O2SX0!/=d$X0!/=d/W\!/=d3W\O!${H&W\!/=d7WkQ22QWRO1SX1!/=d0Wj!/=d/X1!/=d&!/=Y4WkQ@B!sH$SX2O3!/=Y24I!#IM$X3!sx,X1!/=YAX3!#Op/X2O3QX3!'^M+X1!'^M/4!@uB$SX4Q!/=Y6X2O2SX5O1SX6!'^`3X!4#L,!%&>-!@op$SX!%&>/X6!'^`3X!%&>-X6!%&>6LQWfO!%&>,L!t%&!%&>-X!%&>&L!#NZ1!%&>+X9QX!%&>L!@UN$SX!%&>-X!%&>8X;O2SX!+a3=4!@[y$SX!+a3-X>!ue$SX!+a32X!+a3%!v'+SX!+a3AX?!sa,EHO2SXA!sK/X6O1SX!4zz%1!${|]X>QX!+aCcX=QX!+aC&X!+aC6X6QX!$}2&X!75r%17!s=%O3eSXC!%&u4X!+a],X!%&u/X!%&u'XD!%&uIX;!s_&!%&ufX:QX!%&u&X!%&u<XD!%&u5P!yM&EO2SXF!y8&XE!%&u$X!%&0$SXH!#Fj$!sG/2!%&u,XIQ8pQXFQXH!sJ0EWO2SXJ!%&u'XFQXF!%&u%XFO!%&u&!s=$!%&uEXGQXJ!vKdEQXE!vK'!ul$K!'^z?XI!%&x5dO2SXL!%&x@57!%$=%XMO2SXNO!%&x,XLO1SXO!$~D2XMO1SXPO2O2O3SXQ!%&xBXLQXO!uB'OO2QXN!%&x%XPO!%&xTXMQX!<}$&!tT$!%&x%`O4QXQ!%&x=58!ua'R!%&M-XRO1O2Q4TQ!#8$$S!|L'6O2SXT!%'3/gO2SX!Epb/XUO1SXVO!%'6J5!<t-&XWO1SXXO2SXY!%'<1!s7$!wL&G!s7'SXZQXY!%'<,XY!%'<-XZ!%'<R5!<t-&X[O1SX!JH1%7Q4Z!%LD'!u\%R!5J|%T~!#P$'0!%':[!17Y%1!%':&`O!%xI3b!$}t/!t<'ZQU_!%'D-U_O!%'D0U!,2%%X]!sa3sQWs!%'D1UbQ!%'D-!sb&O2QX]O!$|R0b!%'D7!#Q\'DO2SX!'`n$SX_O2Q1tQX_!%'Q3!sI&!/=Y:5!~A$!'`z$SX!&yi%Xa!$|O3!sI&!%y175FO2SX!u{'c!$|R1X!,W~5!s`+GO2SX!'``%XeQXd!$|U1!sB+feQXf!%'~%!<q|&!%'~,iQ!%'~1!1>2&!xH&!<r>%XgO!%+%2!9}V&!%+%3!<r6%X!-$D%X!2\>6!sK&!%+%5!<q{%X!F=c%Xi!%+%6!9}a&!%+%0!9}^%Xj!%++4!9}T2!t:%!,;b$SXk!s3$!%+/4!sF'leQXl!'_:-5MO2SXm!%+<1!sD+NO2SXnQ!%+I-Xn!%+I,!s3+!zu/Xn!%+I@OO2SX!1>Z%X!DyQ%Xp!%+F3!sI&!%+F;PO2SX!%{D$SX!DyQ%X!DyQ4Xq!%+F=QO2SX!,~D%Xt!zu3!,~D=5RO2SX!+oZ$SXvQXu!zu3!sB'weQXw!%W>~!%W>J!'_:/q!'_:$Xx!'_:$Xy!'_:SXx!'_:jXz!%W]>!#I8&f1Q7^O!%-L%X!&^V$SX|!#Iy/{!#7a/!'_:DX}!%1#45!Dbm$p+056!%1#055!%1#$X~!sC$!s@&!y#'TO2SY0!sg,QX~!%1#155p+04A!%1#<54!uY-Y!-T1%!uV-Y1O!%1#~!%1#~!%1#\X!+gd4X>O2SY2!/=Y/WRO1O2SY3QFG!#Ud$Y4!%1?'X!+g|%Y2O2SY5eQE7QY5O1SY6eQY6QFKQX;QX6p+04OQFLQM]QRW!'_G8Y7!%1]0X;QX!%1]2!ss$O2SY8!#Q~+!+@v$Y9Q!%1]4Y8!tm%X<O2SY:O2SY;O2SY<!%1]&Y9QY<!%1]+X!%1]+X!%1]%Y=!t8+!#{|$!s<%!vG$?!%1h/!t~$!%1h,Y?QY=!#Te%O!s`&!%1h-Y;!%1h+Y:!%1h6OQX;QY8QY7!%1h'!vl-Y7!/=N0XE!#T,,Y@QX2p+04PQY7!#N-+`O2SYA!/=ND4Q!sR&B!&p1'!s>+^O2SY!4Tf-Y!Ezh%1bQYD!#VA+Y!-UI%!#V30Y@!x0&!4U;2XE!#Un2YF!#NR@YE!sa,EHO2SYGQ!#U^fY@QYG!#ORhXK!#UV9!#U<24O4QY!4R<,!vr+n!vS$!,o]$SY!u\$I!#U?IYD!sb&!v;%!#QucYCQY!,4T&YC!#UB4SYK!&sh%YI!#UE5R!yQ&LO2SYM!x}'!&y:$SY!5[Z$SYOO2Q1qQ!sG/2!#UE,YPQ8pQYMQYO!sJ0EWO2SYQ!#UE'YMQYM!#UE%YMO!#UE&!s=$!#UEEYNQY!-/LcYLQY!%V+&!ul%R!'_4?YP!#UE5fO2SYS!#UEA9O4O1SYTO2SYUO2SYV!#UH-YSO1SYW!#PP2YUO1SYX!#E;$SYY!#UHBYSQY!4[?&YWO2QYV!#UH%YX!#UHUYUQY!-,k&!tT$!#UH%bO4QYY!#UH>:!ud%ZO2SY!&N7/Y[O1SY\O2QXSQ!#U;1iO2SY]!sT0]O!%YHL5!/o{&Y^O1SY_O2SY`!#U81Y!$p_%!#U8'Y`O2SYaQY!31H-Y`!#U8-Y!31HS5!/nr&YbO1SYcO2SYdO2SYe!tG$Z!%yP'!u_%T!/=`/Tf!#SM2!#UFW!'t6&!#UF&b!#UF4d!#O9/!t<'Z!#T%'!sR%UbO2SYf!#UI+Xa!#U>4!#Sm'!#U>&X!~T$!#U>'!#SF%O2!sd$!#MG/`!#U>7!#SV&YgO2SYhQ1tQYg!#U44b!#U44X!u1&X!'=14X!+50=5HO2SY!2c^7Yi!#Tq=IO2SY!-SC%YkQY!-sh2!sB+leQY!-sh&!#S>&!#Tq,!3yz&!#Tq'!-x1&QXi!#Td3!#S@&!#Td3!#SC%Y!ys$tQY!-Rn7!#SM&!#Td,X!&D}%Xk!#TW6!:Q~2!to%!'pR%!#TT3n!sT2!th%!/m\%Y!zK$o!#TT4!sF'oeQYo!yi$o!#TG1XqQ!#T:/!&N{&QX!9A$1!#RT'!#T20!#RJ&Y!#S}%Y!#S}5!--V5X!2\@%Xv!yf5u!#Se=SO2SY!1l07Y!1l05Y!3x?%YrQY0!yY3!sB'seQY!8XI$!-stv!#R3'!sSA!#S5$!-stX1bQG!/3p%Y!'<P+Y!'<P$SYu!-t2457!&tO95!'2s%Y!-t2156!#PV-!'85+Y!-t2%Y!-t2~!-t2~!-t2^YA!#JB$Y@!v-,@!s9&A!v-$QY3Q!#PC,!sZ%GI!sZ-YE!sR'!&tO3Y@!#}y&YA!/=G0YD!#LR%Q!#LR+!0;a%YxQRc!/=GA4!0;2%Y!-t2+YL!#LE-!-t2+Y!-t2,Y!-t27YD!#LE%!-t2/YH!#L=-!-t2AY{!sY$J!#L2hDQYJQYK!#K595O4QY!-t2,Y!-t2/Y!64|$SY}O2SY~!#K5Jz!sb&EHO2SZ0!#GehYR!#K,3Z1!'_/%Y~!#K,5!A@W$SZ2O2SZ!=J8%QZ2!#K,$Z!-sN$SZ5O2Q1qQ!sG/2!#K,,Z6Q8pQZ3QZ5!sJ0EWO2SZ7!#K,'Z3QZ3!#K,%Z3O!#K,&!s=$!#K,EZ4QZ7!vFcZ2QZ!%]<&!ul%8!'_/?Z6!#K,+XU!#Jx%Y[O2SZ9!#JU'XV!#Ee/Y!HLi%SZ:!#xgCU!sc$!#wp$VO2QZ9!#JE&\!#JEV[QY\!#JE&\!#JE+cO4QZ:Q4TQX!/=-+XX!#Ir7jO2SZ;!#Ir-Z;O1SZ<!#Iu'Y!3,\2Y!3,\+YeQY!3,Q-Y!3,Q/Y!3,QS5!:t\%SZ=O1SZ>O2SZ?O2SZ@Q!#I7%d!#I7/d!#I7-U2!#I7g!%n2%1!#I7&c!#I74e!#Cd/!t<'Z!#H\'!w8&!+W^%Y!2a&3X!+WK2X!#wD,XcO2QY!#s80!#H?+!#H|,XeO2SZAQ1tQX!'=h4!#HB'!#w#0!#Gz%SZ!&jz%Z!&jz4Y!2a,5!#Gt&ZC!#B22!-tU=5JO2SZ!%~b%ZEQZ!-Ou2!sB+FeQZF!#Hr%!#H2&!#Hr,lQ!#Hr'XjO2QYm!#Hh3l!#Hh4!#H&$tQXk!#H[6m!#H[4!xK%!:rh%Z!xs&ZG!#Hh6n!#Hh7!#Gr%ZH!#Hk4o!#Hk65!06n%ZI!s3$!#Hk3!sF+JeQZJ!yP$q!#Hk2!-+G,XtO2QYp!yP2!-+G5!#H%$tQXv!#HX4u!#HX41l!#Ga&SZ!,yE%ZK!yM5!#uJ5!#Gh&ZL!yM3!4qf=5UO2SZ!3Hz%ZNQZM!yM3!sB'OeQZO!sd$!+$|v!#HfO!+$|X!#H[&Yu!+$f458!#HP:!2$r%ZP!#HP17!#HP,Z!;#Z%1bQZ!&W1%ZP!#HP~!#HP~!#HP^!-t[%!#kO0!s9%x!#HP:xQSK!sZ-Y{!sR'!'<V3YD!#HP'x!+$Y->QYz!#HP%R!#HP+!5Pp$SZR!/=\D4S!sR&S!#HP'Z!%q[-ZT!xN,T!#HP+ZS!#HP7z!#HP$ZU!#HP/}!#HP,ZV!#BmAU!t9$0!#HPhzQZ0QZ1!#HP96O4QZV!#HP+!ub+n!u}&!#4%$SZ!/^nJZT!s_&!$Buf!#E&$Z8Q!$Bm48O4QZ!/^h54T!#HG%XO2SZY!w~'X!#HG%!+#c$SZ[O!#HG$!sG-!#HG/\Q8pQZYQZ[!sJ0!#HG$]!#HG+!s%$!#HG%!$;`$!s1%QZY!#HGFZQZ]!vCdXQZ!#i8&!ul%^!'_/?Z\!#lN5hO2SZ_!#HT%X!u\$`!#l'-Z_O1SZaQXZO3SZ!/^mCZ_QZ!,#r&ZaO2QZ`!$B5&!#kkVXWQX!uY'X!#kk,dO4QZbQ4TQX!#kH+X!#k@8kO2SZ!3OT/ZcO1SZd!#HL'Z?!#HL1!s7$!uy%Z@QZ?!#HL,Z?!#HL-Z@!#HLS@!&E,5!&d,'!#H@$eO!':D0!&<C%!#HHgd!#HH1d!#HH4f!#HH:`!#HH/`!#HH$ZA!sN1s!#Gn+!#HH'!+Jd0X!+Jd'Xe!#A~1!+Jd5!#Gk$tQZ!;=i4!#Gk'!#HM,Y!#fk%Y!#fk3!#Gm44x!#GD+e!#As1ZD!#HB=KO2SZ!2Y\$SZgQZ!-j~2!sB+heQZ!2X+%!#Gd'!#HB,mQ!#j61!#iI&QXk!#HL3m!#HL4!#Gf$tQZ!;=d6!#Gf'!#HL,Y!'}:%Yn!#H?6o!#H?6!#GF'!4>m4!sA&!#H?2!0WI%Zj!s3$!#H?4!sF'keQZk!yG$s!#H?2!0]b'!#j+$!/FY&QXv!yG2u!#HG4!#Ge$tQZK!#HG3!#Ge'!#HG,Y!$>`%Y!$>`4!#Gg34x!#G>+l!yG3M!#H<=VO2SZ!3Np%ZnQZ!3O42!sB+oeQZo!sd$!+$Ev!#H<O!+$EX!#H<,!+$E359!#H<:!5VA%Zp!#H<18!#H<-!/cc%1bQZ!'+S%ZpO!#H<~!#H<~!#H<\Z!/}w%!#gF0!s9$ZRO!#H<8ZR!#if%!sZ&ZU!sR'!'7z3Yz!#H<&ZR!/=q0ZT!#H<%SQY7!'_7DYT!'_7$!3?H%!']j'Zr!/=q:ZT!tI'E:QZr!/=q0ZX!#Hh-s!tY&TQY7!'_7;Y!H@9$!'_7-Zt!/=qD4!0SS$SZu!t@/!3SB+Zv!'_7BZs!#J&%w!$8s1Z!GJ3%!#J2,x!#DXAw!sa,!#iO$y!#J=gZsQZy!#EXhZ^Q!$8sH8O4QZx!#K:,!vr'!#K:$!5O7$SZzO2SZ{!#K=Jv!sb&!v;%|!uIduQZ!,@S&ZuO!$8s4Z}!'_7%Z{!#KK5!%|:$SZ~O2S[!/a<&Z!/b%%[!/b%%[2O2Q1qQ!sG/!#KK-[3Q8pQ[0Q[2!sJ0EWO2S[!/b%+[0Q[!/b%&[!/b%+!s=$!#KKE[1Q[!/b%cZ~QZ!+JG&!ul%5!'_7?[!/b%,Z;!#ll&^O2S[!/b%+Z<QYaO3S[!/b%CZ;QZ!72&&Z<O2Q[!/b%&Y!2}:VY^QY!'`-&Y!2}:+3fO4Q[7Q4TQY!2|G+Yc!#K67mO2S[!/b%/[8!$7PNA!&ir,[9!#K`1!s7$!#?s%G!s7'S[:Q[9!#Kk,[9!#Kk-[:!#KkSB!tR/;O2S[!0M~&!&`o&!uS%Ti!#Kq$U[!#@]$!#BI&!#KaW!0|714!0|744!0|7:X!+'r/X!+'r%!wm&!5a`5!#JX'!#Ki&Y!-r8,ZCO2!s\$!#E@-Y!-r85ZEO2S[=Q1tQZE!#Kd3!#J`'!#Kd,Z!0=w%Z!2|W4!#JR%!$6~8LO2S[!0Nk$!#EM1!s<'!#Kn-X!F[H%X!#E=2!s?&S[?eQ[!+o+&!0{<44!0{<,ZHO2QYn!#KT3!0z}5Z!+Iq%ZI!#KT55!0zp5Z!$Y;%Z!+Lv65!0zc75!#{n%!#KQ3!0z`75!-O@$!s0$!#KN4!0z]%[@eQ[@!y+$!#lg2Y!4c=,ZLO2QY!$6L1Y!4c=5Z!73i%ZN!#KF3!#JB'!#KF,Z!#NQ%Z!+Le4Zm!#KF4!y%+WO2S[!$Aa&!y%1A!#KP=XO2S[!+6v%[!/b@2!s?&S[CeQ[C!$bz~!$bzJ!'^|$!#m<P!'^|~!'^|,X!-}4%X|!'^|e5!0xn'5!0xn15!0xn%[D!sC$!s@&!x='ZO2S[E!sg,Q[!3NT25;p+04G!'^|<5:!#M{,[!/dn+[!+<&%!'^y~!'^y~!'^y_Zs!u~+Z!0ka$!'^y'!#Ms3!'^y'Z!<X8$2!sd+Zw!/=k;Zs!#LZ&HNQZt!/=k,Zv!#LJ%UQY7!'^yC5;!'^yF!sL,!'^y,[G!/=k?Z!/dz-[H!y-,H!'^yBZv!#Lm$[I!#Lm-Zz!#Le,[J!#ErAI!sY$|!#LZhvQZ|QZ}!#K]99O4Q[J!#K]+!ub+!#K]$!5oi&S[K!#KZI[H!s_&!#oqg~QZ~Q[!/dm3!'^y%[K!#KL5!B7V$S[LO2S[!$\T&[!$]A%[!$]A%[!$]A%!sG/!#KL/PQ8pQ[MQ[O!sJ0!#KL$!$]A+[MQ[!$]A&[!$]A+!s=$!#KLFNQ[!$]Ac[LQ[!$]A&[L!'^yA[!$]>,Z!5/e&YbO2S[R!#KI+dQYeO3S[S!#KICcQZ!,rr&ZdO2Q[R!#KI&c!#KIVbQY!1Rb&Yc!#KI+gO4Q[SQ4TQZ=!#J{'Z>!#KI7nO2S[!79:/[!79:-[!0OZ2[!0OZ+[<Q[!0OZ-[!0OZ/[!0OZS5C!#oV5!''j&!tm%U5O!$8p-!%/P3!#JkWg!#Jk1g!#Jk-X!+Pk3Z!#J1'!sH%Yi!#Ja$[!5T11s!#J#+!#JY&Z!'5J,ZeO2QZ!'|T1Z!'5B5!#J#$tQZ!$ZV4!#J#'!$8c0!#I_%S[U!ts%[U!#D^3!#J&34x!#J&'!#DQ0!s<'!#JT/!4gn%Xn!#JT2!5T1%[VeQ[V!#JT%o!#JT35!#GS&2GQZiO2QZI!#JT2!#I{'!#JT-!+O;%Z!+O;6!#I{'!$8P2!#If%S[!'4n%[!'4n6!#J33!#Ja$3!#Ja93!#Ja74!#Ja'4!#Ja4!0P\%[XeQ[X!y4$!4e22Z!,=h&1mQZlO2QZN!y42M!#Ja5n!v2&!+O:4!#J2'!$8J0!#Ij%S[!-n[%[!-n[3!#J544x!#Ig&!#J_2B!#J_=YO2S[!'6'$Q[Z!#J_2!s?%S[[eQ[[!#J_~!#J_J!'^s$!#J_O!'^s~!'^s-!#J_-!'^sc!#J8%p+05=!#J_1!Fi#$S[\!sC$!s@&!x='[O2S[]!sg,Q[\!#J_2<p+04H!'^s<5;!#J_-!+'f&bQ[!3SL%!'^s~!'^s~!'^s_!#mF0D!'^s-!#J_4!'^s&[G!#J_&!sd&[I!/=h;Zv!#J_'wQ[G!/=h,[H!#J_%VQY7!/=h@[H!sk+!'^s+[L!%Zs1!'^s2[!$\U,!%[[-!0R_%[_!sf2!'^s2[!-:K,!%[[9Y!%[[1!0S6%[!-;O-[a!%,t%Y!%[[;[aQ[`!%[[K\!t3&!&,x-[c!%[[7[cO2S[dO!%[[<!BBo$S[!,eN-[f!#M/%!,dy2[!0Ig%!#M7,!,dyA[g!sa,EHO2S[i!#MBg[fQ[!,dyc[eQ[!,bV&[eO!%[K:!%[16[!,e%,[!4K}%!z4&b!#NG'!1qdJ[c!s_&!#NGf[!sp$!uK&bO!%[1:[!1qd54]!x{&kO2S[!1pw&[!1qd%[!1qd%[nO!#NO$!sG-!#NO/oQ8pQ[lQ[n!sJ0!#NO$!1qd+[lQ[!1qd&[!1qd+!s=$!#NOFmQ[!1qdc[kQ[!1qd&[k!'_$A[!1qa54!|>$!-;&A5!1=l&[rO2S[!-;&/[qO1S[!-;&3[rO1S[!-;&&[!-;&C[qQ[!&aE&[tO2Q[!-;&&[!-;&V[rQ[!#yU&[!-;&,mO4Q[!-;&>5!0v:&[!-;&/[!-;&$!#Oi344O2S[!-;&/[!5|&N5!01S-[y!#P>2yO!#t41yO2S[zQ[y!#PI-y!#PI/z!#PIS!/g66Ub!#EQ$Yf!$@q/X`!#GP/!#GV&!#PIW!/g614m!#PI-Y!1D:3Z!#MP'!sH%XnO!%Zb0X!GK,%[{!sa3!$}_$!#P\/!$}_+e!$}_&!$@z$[{!$}_4!#Pd2!$}_%!t;$|O2Q1tQ[|!#Po3!sI&!#Po2X!1s4%[!/dV%[!GEN4!sI&!$bT0q!#Po6Yq!#Po4Y!3sK%!$}Z7!tH$~eQ[~!#Po$5!/g\45!/g\,!#O0$!'}+$O!%Z$%!s5+!#Q'1!/gp5!sV%!0Uz%\0!vI%\0!#Q86!/g}:5!/g}%\1!vM%\1!#Q86!/g}75!/g}95!/g}75!/g}'5!/g}4!sC&S\2eQ\2Q4sQ[E!#Q81[]Q!$AC-[!/<d&Q1l!s3,!yp/!s;&!%Y];\O2S\!5YJ$S\!Gpf%\4!#Q`3!sI&!%Y];]O2S\!/?5%\!%RS%\6!z24!sI&!#u[8^O2S\7!#Qz6!s<'!#Qz7_O2S\8!sG%\8!zL2!s?&S\9eQ\9QXzQ!%T|7!/dp'5!/dp15!/dp%\:!sC$O!#N-0!>II$!sd&Q\:!#N'2Bp+04N!%Ty=A!#N',\!%Nn%!#Eo,\;O!$@a~!$@a~!$@a\[!,Am%!#Ho-fO2S\<!#N-4[!']Q%\<O2S\=eQE7Q\=O1S\>eQ\>QFKQ[c!%Ps%\Q!%TC2[cQ[b!%TC1!sU$O2S\?QTjO3S\@Q!%T94\!%V$%[dO2S\AO2S\BO2S\C!%T9&\@Q\C!%T9+[!$u9&bQ[!3}G%\D!#Kn'Y>O2S\E!%T-/!ti$!%T-,\EQ\D!#M8%\!%T-5\BQ!%T-'\A!%T-6\Q[cQ\?!%T--!v90!'^p=!BT?$S\FQ\FO3S\G!sG6ZO2S\HQ\HO3S\I!']v$\JO2S\K!sx9[O2S\LQ\LO3S\M!sG6aO2S\NQ\NO3S\O!sx&PO2S\Q!'^p$\R!'^p'\KQ\R!s/$GQ\!0T;&\!/=o%!t]$!s:'H!'^p/!sq$!s/$MQ\!%wY&\L!s^&O!s^-N!'^p;]!']c5T!>P}%T!>P}5\FQ\H!s=6LQ\N!'^p3\SeQ\S!'^p8U5!t3%U5O!'^p9^!'^p-^!/=w>4!BXr%!s3+!'^z1\Tp+05?!/=t$!sK+^O!$j@-\U!#WQ%^QY7!/=~4!si&Q!']&&\U!#WU%!'^z,5@!']&1_!t32O1S\VQX2!/=~/5@QD_fKQ!s@$O!/=~04bQU\!sv,`!u'4W!u'&`QY7!/=~7\W!tv&!st'!/=~54a!tv4!#Z$$!/=~@4b!s]9!&UgXW;!$#52!:2e45!:2eb5!:2e$5I!'^j~!'^j~!'^j~!'^j45!'Lj&!&UY-]O!'^d<!/<^&!'^a75H!st+!sv/_!sv2!'^[-WO!=x`55J!td,!'^U=!/?3&!&W0PX!t@8K!u~6\!u~>!/<P&!'^F6^!s^3!sd4!>'$'!'^@65I!ut-!'^=;5!'PP&!&XF9!:4'h5!:4':5!BEGH5eO4S\!I{h2\!I{hJ5!:4$a5!:4$-5!:4$A5!:4$A5AQ\7!&X\:5!:3s45c!tC&Q\7!&X\$5!:3s$5!:3s55!:3sj5!:3s25!:3s&5b!tv$!/=K~!/=K~!/=K~!/=KeW~!}D%!}V+8O2S\Y!s;2=O2S\Z!&e_4WS!&e_&!&eR1!~V56!~V&S\[Q!':C6KiQV4O!&S#F!sy+!3|>&Q!&ex%S\\!&e{/A:!'<h&!&e{1W!:im%!&S4+!:44$V:O4Q!'m_'V<!'],8i!u@+]!#4m&S\^p+04gQ!&Xt$f!'Ol@G!&[r6!&\5-!s%;!sD'!'OU+!s$=S\!3Ee4\`!&\H%\!%{W$\ag05<P!'O65\!3E6,1:Q5~O1S\b!'N%2!&]z+;Q!IXB6S\cQ;QQ\bQ\!3Ef$\dO2S\!3Ef&!vS'Vx!vS5!'%z1\aO2S\!5&5%!&\E+zO2Q\!7b03\a!&\E@\!3Cb'\!7b0/!s^$\gO!3ntR\]QV!:$$%V;QV<!z//Wr!|3$:!#<Y0D!#<Y'!zq2Ki!zq&!{lD!}Z'!}M7A:!}M:\[!{_3d!{_%!}D3;q!}D+!&[m$h!'P9$g!'P9:!&\3%zQ<OQ\bQ1BQ\dO3O3QVxg05=<QWyQVw!xy$dQW0O5O4g05>Ep+05Ip+05Hp!&kO'p!'q4'p+05!vO$Bp+05Ap+05@p+05?p+05>p+05=p!$&\%5;p+058p+05!#d7$p!&1k%54p+0!$Wg%p+0!#bR$!uC$op+04!#i5$p+04lp+04kp+04jp!/Qr'!uk$!z]$p+04ep!+<i&cp+04!#Kj$p+04!+dx$p+04^f1f<f=f>p+046p+042f?p+04ZfJf2p+04Vp+04Up+04Tp+04Sp+04Rp+04Qp+04Pp+04Op+04Np!3,B'p!3_1%4Hp+04Gp+04Fp+04Ep+040p!8-o'p+0!>uQ$Sp!;lF&?p!@MR&Sp!@YD&Lp+!@Y?&f4f3f@fAfBfIp$1GOBi414HeqmpB2141i422m1!s2$2i432ST!s2$3i442WM!s2$4i452MU!s2$5i463dWD!s3$6i473dSC!s3$7i484dHPQ!s4$8i499diet_hull!s9$9i4:3dHd!s3$:i4;3dH!s@%;i4<3dHa!s3$<i4=2AR!s2$=i4>2N!t-%>i4?2EL!s2$?i4@3EX!ty%@i4A3Z48!s3$Ai4B3ZZA!s3$Bi4C3ZOP!s3$!tt&!tl%!t_%!tX%!tQ%!tJ'D2CH!s2$Di4E2MI!s2$Ei4F2HB!s2$FOBi4G3sfE!s5$GOBOB!s021i4H2m!7-6$!ss%3!s+$4!s+$5!s+$6!s+$!t]B!s+$=!s+$>!s+$?!s+$@i4I3ZZF!s3$!tp%!ug&!s{L!x/%!u9%F!u,'!s+$2!s+$!u#r!s+$!tx%!wN%A!stL!tx7!w;0!s-$!u2%!w3x!s+$!t4%!u8/!u2V!tz%!8Hu<pB013wn0112001!'_G$f0!%'v$!sJ&0!sj&v!sj-v!s81013v!sj:v!sj'!v\'!9<I8!;|\~!;|\~!;|\h!#=&:!:K_%oO4Q!;0L'@rQ@_QD0O4O4Q!;/W1@cQBIQ@z!#V'-@}!:b,HdQ@fO4QA!;o5&@i!#U#,!;6R1@^Q@xQ@!4CT/@[!8ET9!;}e9!;v~~!;v~~!;v~S!xN8?;!;]O09!s/$TO2!:|/,!;uY&?G!1GS$bQ!;o`;O3e!}\&i!}\-i!s81013i!}\:i!}\3!s<$!=KmA!sx$g!sx:g!sx'!~N&;KQ;}!tu$O6!#dX8!?:v&Q!?:i&Q!>u#fO7eO7!t?0!A&PE3!Dby$!sj-!v4$!#8-%i4J4ERRh!s4$Ji4K3ZK!s3%Ki4L3LJ!#:n$Li4M4Z104pB014Mi4N4v!s4'N!H_VBi4O3Z96!sS$Oi4P3v!s3&P!H`8C!sF&!@6w:i4Q3Z9!{I$4Q!ss+!sS<R3Z88!sS$R!sSC!sL$C!sLHI!sLHB!tmES3Z5!v7%Si4T3v!s3&T!vDc!sl$Ai4U3v4!uu%U!w?eV3Z4!s3$4Vi4W3v!s3&W!t$eX3Z3!up%X!sSEY3Z3!xn%Yi4Z3v!s3&Z!tUe[3Z2!{G%[i4\3v!s3&\!t$e]3Z1!uW%]i4^3v!s3&^!t$e_3Z1!uw%_!z,E`2Z!x|%`!sREa2Z!xN%a!sR?213]i4b4PVB!#3=$bi4c3PV!#7-$c!#4hR1!C4G$1!C4G~!C4G~!C4Gg!FKu4!<?^&!DG|%!<?^6!EbDQ!<?^41!#m~h1!#m~:1!#m~H1eO4S\h!#m~2h!#m~I1!#m~a1!#m~-1!#m~A1!#m~A1!:{$+1^O2S\i!#n3:1!#n34!C]?%O3Q\iQ3Af~O1p+01!#n02f~!JD|j!#n,21!#n,&1b!tp$!#n,~!#n,~!#n,~!#n,3!}{,Dp+!Fd+<!#bL$fcO!JE3&!GoQ?!JE;&OOfgQ3Qf!:x4%1!C3K/ei4d2A!#[4$dpB014@i4e2R!ts$4e!#>pF21!#896!#:--!sr$?!#93B!sL$>!t@G4!I#c=i4f4PVAB!sN$fi4g5PVBLK!s5$gi4h3PV!#:?$hi4i3PV!#:x$ii4j3ZSF!s3$ji4k3IDS!s3$ki4l3CFG!s3$li4m3AN1!s3$mi4n3AN!st%ni4o3SCH!s3$oi4p3FR!xQ$4pi4q3RAE!s3$qi4r2TP!s2$ri4s4SP!#=k%si4t2!u,&ti4u4SP!s4&ui4v4LOS!s\%vi4w3AT!wf%w!s+$3i4x3URO!s3$x!s+$Ei4y3AUX!s3$yi4z3ERR!s3$zi4{8ALLOCINJ!s8${i4|4LBL!u?%|i4}2H!t:%}i4~5junk!{I$4~i50!s5$!uv$50i513n!I&V$51i524errv!s4$2i532p!s2%3i542ab!s2$4i552lo!s2$5i562fc!s2$6i572F!to$57i582t!v3$58i592t5!s2$9i5:2t4!s2$:i5;2t3!s2$;i5<3s1!tb%<i5=3s!I=N$5=i5>2s9!s2$>i5?2s!x[$5?i5@2s7!s2$@i5A2s!t<%Ai5B2s!t<%Bi5C2s!t<%Ci5D2s!t<%Di5E2s!v-$5Ei5F2a!sn%Fi5G2a!sn%Gi5H2a!sn%Hi5I2a!sn%Ii5J2a!sn%Ji5K2s!u'%Ki5L2s!u&%Li5M2t!t-%Mi5N2t!sJ%Ni5O2t!sJ%Oi5P2tp!s2$Pi5Q2g!s2%Qi5R2s!s2%Ri5S2ra!s2$!{/$2Qi5T2HA!s8$Ti5U3LB!y[$5Ui5V2L!z&$5Vi5W2!Kce$5!$s7$[g05?_!$Im%eo").
Qed.
End InitZc.

(** the zcalloc steps from malloc's contract (ZcHookU's discharges) *)
Section DischargeZc.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.

  Theorem init__zcP_ok : ZcHkStmtIP.inflateInit__zcP.
  Proof. exact (init__zcP ZcHookZaP.zc_zalloc_denied_ok (ZcHookZaP.zc_zalloc_granted_ok MALLOC)). Qed.
End DischargeZc.
