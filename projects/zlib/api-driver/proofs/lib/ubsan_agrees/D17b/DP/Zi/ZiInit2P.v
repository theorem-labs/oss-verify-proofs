(*         (Part D,           ): ZI_P's init2 field (ZiStmtDP.inflateInit2_stmtP) on the concrete srep_inf (ZiRepP), on
(* reloc_lits: moved to the unpatched link (          ) *)
   the set-16 PLAIN build (AddrP.f_inflateInit2_), the twin of pc-inflate's                 a general windowBits (a1,
   kept in s0 across the zalloc hook), the version / size / NULL checks, the zalloc hook (HookRawP: denied ->
   Z_MEM_ERROR), the stores, inflateReset2(strm, windowBits): accepted ->        's KEEP run at W = 0
   (H_ir2RunP.ir2_run_keepP, as mmap-port's ZiInitP calls it) and Z_OK; refused ->        's ir2_run_badP (-2), then the
   zfree hook on the state (HookRawP.zfree_hook_raw) and strm->state = NULL, the z_stream as it was. Made by
                                   ZiInit2U's text with the P names (mmap-port's ZiInitP's lemmas, Imported), the walk
   re-cut for the plain code (no alignment traps; `mv s0,a1` first; the stores and the zfree call reordered). NEW.
                    , zlib 1.4 (the walk re-read against the plain 1.4 image, AddrP.f_inflateInit2_ = deflate_slow+0x800, 396
   bytes;                P inflateInit2_): the lemmas and the posts are DU/Zi/ZiInit2U's 1.4 text under the name map
   the two 1.3.1 twins show (                ; init_pre2Pi takes the two 1.4 setters, the twin is the model's own
   state over the zero oracle). What is the plain build's own:
   - a 32-byte frame after the checks and the zalloc test; s2 = windowBits; the zalloc hook returns to + 0x80;
   - the memset zeroes [S + 8, S + 7176) only (+ 0x98, back at + 0x9c): init_rep2Pi takes the zero block at S + 8,
     the strm cell comes from the grant's first 8 bytes (as DP/Zi/ZiInitP);
   - **inflateReset2 is INLINED**: the windowBits decode at + 0xc4 .. + 0x120 (stepped as H_reset2P.ir2_enter_ok /
     ir2_enter_bad step inflateReset2's own copy), accepted -> four `sw` (wrap, reqwrap, reqbits, wbits) at + 0x124
     and `jal inflateReset` (ra + 0x13c; H_ir2RunP.ir_run_keep with rb = wbits = w, rqw = wr, no window); refused ->
     the zfree call at + 0x148 (ra + 0x160) with a0 = -2 kept in s1. Each of the two tails is stated once
     (OKTAIL / BADTAIL) for the decode's paths.
   The statement is unchanged. *)
(*                      (      G10, r2): decimal addresses: 34 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 28 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols), 6 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP ZRepP RMalloc_ifaceP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import HookRawP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP ZiStmtDP ZiStmt2DP.   (*      HookP ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiInitCellP H_reset2P H_ir2RunP H_uwrunP ZiReset2KitP HookRawPProof IS6P.
(* image-free, by full name: H_reset2U's ir2_wb / ir2_ok / ir2_set_W, ZiReset2U's model lemmas, HookUProof's list lemmas *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require H_reset2U ZiReset2U HookUProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiInitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInit2P () := KReplay.lz_vm "#'eCI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel4Prog3blk!t9,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!tp?1!sD@2!sD=8positive!si?!sK,3K!u3<1!uN82eq00!s@29Datatypes4prod!sF>6option00I!wGf<InflateState7codeptr!xJi:!t%&Ieq6icoreqC!u#s9iset_back!t%zsane!t%znext!t%t=!t%$distcod!u0u<!t,$len!t+x!x<&its!t%zhold!t%{ea!t%{dmax!t%t:!t%$flags!zCzhavedict!v4zlas!t%{m!{Cw!w7%total!t&zw!#3Xw!t&&hav!v2{wsiz!#4Yzreq!#3Vw!u0&!t&x!u0+wrap!{Iz!t%x;!t%%indow!t't?!t'-_blk!w=w_of_oracl!zMu7lay_refK!#C\B2!tIg6ZIface8arr_mak!uEu4HEAD!#H,?3!#G`F2K!w-t!#FA&1!#H-<bool00K!sFA2!sFB1!wnoinit_u64!#JL8o!#H_i!t<132!{KuLENLENS!#Np=tC!vu<andb!s`<3leb!uzn7arr_get!syss!syp4parr!v1>t!v1pzlength!y+uorder_lK!#RO@1!u_+5FSets<FMapP!#30%;!s/'Map1t!sPK3add!xPskey!tMK5empty!x-=add!sqK4find!~bu16!x\t8CODE!~c$!t$f!#VA,3WDW!#:etSYNCK!#ZA:1C!s@76eq_ind!#7Q75False!#ZZ3!sC%4True!#9n3!sB/!t?99!s{$_ind!|P=list01I4!yd&9micromega:ZM!s1';!z>%!vV$!#\m>!sr$0K!sr56Var!}6$!t88!sD,!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!wP5!u@-uni!t\?4kind01!t|F6!sJF:!sJF2!tZB2!sjF!t~G3!vQ<8B!sJ&C!yB@CZ!sT$Checker_sound!sXA=!sX0C!y6<4f!wy0!#DJ<!z@A3!sD@!vfG5!sJF4!sJ6!zd:!w]77EnvRing5PExpr!sI8!st13Op2!uQ8!sp2!#Es=!{Z$!t8J5!#8Ltis!#Rty7is!#edx!u%$!#X,w!t$$!#X'w!t$$next!#9#73no!#h$w!#T+q!#B4-len!u$t9!u$+!#Ba<pow!va,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!tN<;le_preorder!#M/;3fst!#rIs=i!s3%_state!#sRh!x?&5zstrm!#Qih7!u&&Ai!u2-Che!#rOu6iv_lay!#4guvar_!#H8h!w$&6!w$%!sxn>Z_STREAM_ERROR!v{xaux!#US<neg!#US=eqb!#9Gw!#d5j!vd&<zs_set_adle!#Tf<4la!#O2o@!tD&data_type!t&n:!t&&msg!s|n8MSG_NULL!szn?!tx&total_in!w#v!t%%ou!#[%oZ_OK!svg!#S1,:live_c!#5|w8is!t$m!u&-;!u&$!#\pl!t%-9hlen_li!#Chu7is!#x|x9is!v'y!w-%off!#c0i!u+4!t%m!u+-8!u+$wa!#Jut6is!s~k!}84extra!}8x!t$l!u&-<!}8'!#{wz!t&o!u--=!u-$dist!u/x;is!t'p!{<4dyn!y:x!$6bx7is_n!#Nlv!u%$di!$1Ku7is_!#U6w7!{:%!#X:xwor!#=Tyode!u%v!#rC$a!#6Gw!u%zis!$A{$;!t#U4D17b2DP2Zi8ZiInit2P:init_st2Pi!u|r3SEQI45stdpp9bitvector;definitions2bv!#mp-!$&n3N02C9!tbU3Lib4Step8rw_cell!wLX!vK'5DPImg5psegs!#o1A2I!t|Z5Cells4cell00K!skf5!#Qj13Nat;of_num_uint!u?26!w@%4uint!$Od-!sC$7Decimal!sD%9!sD@3!sD@8!sD@:!sD@1!{Wb7!{W%P2zb!yj[3Mem2wa!wfg1C!|#@7Z_to_bv!t9g2!#o<'5Lists4List=repeat!#H|%!#t:;3nat00!#XN;6!#Ic%!#fM68!#yg$_!#aX,!tN%7ListDef6firstn!tl7;!sA%_all2!#z32Peano2le!$Xp,5Arith8!s@$Na!{R$7le_refl!tK;5skipnK!un@1!ti77!s_$_0!zLb;!zL%CellP2sl!}d63ad!#tj6;Zify!#f2%7rew_iff!#ZR;6of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_le!smB6mkapp2!w\?!$+j/!t657inj_!um$!yf67iff_sym!sfC!v-6!sI-9is_nonneg!vS<>pow_po!sND:pow!sJ&!#uQD!#utE7!|U9iff!{0&!wD@3inj!sI68ZifyInst7Inj_Z_Z!xzEapp!yg=to!yg$!#4EU2E16MemRel4cell!}1A2!|mn3bor!y$9Z2Nat2id!#>\^9ZRepLawsP:cell!sD%!u4n9piece_u3!#|'<!$Gj&1!xJB;!#35%_rev!#i'<max!y^?@!#3Y$_!xw%_eq!sp<8max_spec!{a6!$1V:2!#~@C5Psatz!$-Y7!sO84!}/>3Pol!$#[E!sp&2!u>N!$$XI!#@bj6u32_zb!z5v64!tql64!tqy16!tql16_zb!#7PD4!|L=su!uYc<ZiReset2KitP@!#L/&_split8P!tH=divC!#D\_5csiz!#4ib>ZiCopyWalkPLem>!u6+cons!#7|b4IS6P;is6_scalars!#GEWJ6S8ISLayout7is_ptrs!}@d!ti$:is6_arrays!sub6ZiRepP:isk_ranges!#7:59SatDivModCZ_div!#?s%!#@FB7div_mod!#8Q=ul!#>@<modulo!sF<=mod_pos_bound!sMAneg!sM25!#9c$PreOmega1Z;div_0_r_ext!sL>mod!sL+!{kZ9LiaTuning9zify_done!#YZj4ist!#Wp[:CellBridge!~m,C8!s/$!#PT@;bv_unsigned!tL[6MState<!sn'_lit!yq=ad!wN$!uaq4!ua%!#6Um;cell_eqm32P!#=lM!#I;6!$Ar27!#95D5!#?XJ!sOL7!wX=mul_0_r!$bPs!$6H11!#o$uarr_u16_of!t'{32_of!#8Hf9is6_lensA!stlworkA!#:4kcode!tkd!#A_&:arr16_zero!sxn32!sx%!#:5;opp!|kE6!#gu?1!#p\x!$}'v;!#r^%!%#3w8is!%%<y7is!%'Ax8is!%#-y7is!%/Jx7is_!$#}~!#{qw!#~x&!#|v{back!#B7j;!#tk&_eq!#q2V7Dsl!tz$D!tm$6d!$J6%!#@OV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!v7W4!v4$P!v4%!s,%!v4`<!s,%Blocks5blockC4ELinuxProcessSemantics5Riscv7Prelude5bvm!$F+X!yF'=R!tJ%_iface5RHEAP!$Q+<ap!t;]!yd'7LibRepP7lbl_relC!zXe8d_!vS$s!sr_5VmRep>!v+$inj!#{aj:PAEF_BLOCK!sse8!ss$EXT!sq_:!xa&Rep6RERRNO!st_;!st&Tree8rauxv_ok!#y:^7mem_in!#ZN\Frame3st!tT\8RunConst4ATOPC<!v;]3Tr22Sp8ZiStmtDP:ZI_STACK_P!x0j4RATP!u_[2FP4frm0!}9f9d_sched32!ssi!#4C$n!wCo8ZI_TICKSI!#|b:Forall0!v-g5d_cfg!so_7Arm!sw$ids_ok!v$oDfresh_zstream!#5@$'!%VT9x!$vj,!#~$,2In!#;7j8blk_addr!uYo;ZSTRM_SIZE'!twpsize!$,Of4C!#?_\relim!%0j^6Common3Dsl8DslBytes4byte!ssf!}x%!~k$_!$nL43Nat3sub!$,Q:3map!v8\5Monad5implM!$i3m4ZRet!~ta7ZHooksD6zliftD!zP^!#Gh':raw_m!s:$!sug8raw_free!u]hreq_fa!sqg2G!$nFn6zhooks!#ImX!x;5ghost!$o<p>!#aq%Init2_mK!urm5ZCall01I!#Jy9?!s<2>Riscv!sE+=machin!$r|+!#\9>0!#?yZ!#jp%2MS!sh[!#D-%mk!$npg!$tn'r_rc!uKb6ret_p!sl\8PropExec7seg_rom!#@5e:s!#BI+!ste9s!#NG'!#c-:4of_NI!#?755NoDup!#T>]5Stdio9stdout_s!#7WY!#U1-5ps_s!#fC`Sp7PSpPres5rpres!#@qn4ziiX!vi+7Sorting;Permutation!s2/!#:^aLibInvD8inf_blk!#}Yi8srep_inf!#VTk4bm!$weo7zr_strm!#`{whead!y$hd!y$%5zmsgP!utn6zs_msg!ztoCP_ZLIB_VERSION_STR'!t-o?P_INFLATEINIT2_!#6l[!#U[&7ATOP_lo!%II8or!#pEX!u5'>!#_f/PGRHEAP!#6C$!$-Z$_proof!#`ql<r!t'-!$+c+Ar!$Jm3su!%&\3!$Ib,;inj_sub_!$@a8!$0M/mod!$0M0!vj<2!#v1i;!#R@$split!ytoBP_FA_ZALLOC_HOOK'!z{pA!t,%FREE!t+'!$Nl7and_in!$O186or!sB$!$9ao4hide!#Bp`:munch!$N+$!so`5!so$!t[bwmono!t[g!so$!w3q;implM_getD'!#Ljf4Prog1M!#>@`8DslMonad2MD!#P1gh!s,$K!sqg!#NF%1!#O;f3zev!vHj5bind!vKh7replayD!#_p63rev!wWhzg_log!upcPrimD6modify!uqhzg_tick!tfh3ret!xIh4unrD!~Tq=!~T%prefix'!#Qrnsb!%fgp6z!#\d$!#G9rDSIZEOF_!$;C/!u-n2SM!#ZHn!$=;&!$A0$!#K:oc!#K:k!#Wf'fre!vjo4sr!%tEo5zret!%KDn;Z_ME!%KA&!#=yY4Step<evt_step_genK!$|`C!$t&AD!$t&%_obligation_1K!$'s?5Instr5instr08!sRHaluop0!s~B!$+s&4tree02!sSO1C!#azX:fetch_word!shZ8is_ecallI!vRM0!$/sADe!$75$d!s-$_any!#PC[!#`1&6v_addi!tGA3Sem2w0!yGA9bv_!$P'$!#f6Y>!#f6&result00K!sni!{OB6b!uy$!}1`D!$Rv'!|D'add!vrE5alu64!$5XH4s!$W|]!x]+8alu!x_%!sp[StepFast;sf_!#3w&!~uN5!sRG;branch_cond!}y=!v>16bv_eqb!uNd8sf_cong1!spd<sf_!u?&!#jj\4Exec3ev!$Yd<6eqb!$q7>7eqb_neq!tP[!#m&&w0_lit!v~lT!xwT2!#VD75proj!$uJ+4Bool!s'$=negb_true_iff!sG6>!sG$f!&#F$ff!{'N6!sRHmsize!z}K9bvmap_se!w$\3Mem3zxbI!#3}C4core00!#v]Zaccess_report!#:R<!smCov_read_bytesK!tZh!#?-A!ur,!w[J4zext!#94@:bv!%QG$ct!v#K6BvBase@le!ur%_to!#?O^=memory_!v%%!skZ@!#fA$meets_vvar!#<ji3!snj!$jU[5Image>ro!$gm%image!ssa:ro!x#&b!#>s_8!tc'!t]\Cells6c!t[$!#3=^Azext!{,'!uR$!uO`@!w4+!~?$at!uWa7!%/x$!#A3d9b_adds!$7R4!$O_,sn!#D8[7Z!$nr$Binr64_!$p9/!syb6zr_lit!#9mM4!#=?c?sf_install_load!swhload8_direc!#?1d=sf_addr_ztobv!%Dm;trans!t;d6!t;$!#DDd7s!%<w$!#?UM7!#7{Y<write_to_mem!#:<Q=Z_to_!#:A&!uld@!yc-store!sxdAsf!sp%!ye'0!#4b_!%,y+!%#q$!#4`_:!%0{%iz!#6G`D!$Ux%!u_%_!#87`!sx$A!%2h+!sy$!$Wh\!vT2!z%$!vTa8cell_up!wC\3TacA!uN%lb_of!x9a!st-u!st-!#zh7eq!%Jr6!#NA'9add_assoc!t[_5dfac!%NDB9and_morph!%M~Beq_iff!t_\Mem3le8!sf_:!$O>$_!sm_Tac?!|+&tx_introK!sr^4ib!#Vq$!$$[6f_equal!x2`ib!$al^Tac9!ud+!sl_!%/~+frame_h!ss_B!ss2!#A#]3Tac6wds_okI!w,_wdesc!%d2\!sj-1!uA_>!$+y$!#<v$w!#9L\Frame;!$+9$!#6h_3Tac;stk!ta&!$,sa9stk_carv!#=ed@!#=e2!sx[!#;,1cb!$5r%!u_[Cells;!sm'!}s^!#;'&!t_b!#L<'5v_lui!#aM<shiftl!#kzDconc!#Mse5b_lui!#FTM1!tAd7!#nz$w!uZA8bv_swrap!#kVH32!sNFlow32!u6ew!u6%!vSN;!#o2End!sKEnot!#rQF!wj\!#g[%;!$U_$_even!sqjfol!%E\b6w1!#:B^!t_'lit_add!#TGK!x0%4!#6q`!#<Z+transport!swa=disjoint_fromK!$s8A2!$Hnl@rclient!#:%%ok!t%_!$xw,5RLIBC!ssj4RCTX!srj:RSSP_GUARD!sxj8RGOT_SSPK!$u%:1!x?C!$O:nA!$O:$!#D3$!$O4c!%&N->!%&N&!t'%!s}_!%-'%RAUXV_CELL!$LEe5HookP<HOOK!%%+'!%:9aHookRawP9hook_pre!$fcW!$t`6<!vt$inj_bi!$5/g4Prog5mbindK!suk1M!zXY!$x>63m32!$HLf3zev02!$fo<to_N!t6l!#<hW!sp3:zg!%-'f!$G_-cfg!uZl3!}1_!%CF-6!s,%Ainit2_P2_zrefuse!$Ur^U2Zi9H_reset2U6ir2_wb!$&c>_dec!%,116Specif7sum!';=$!#Z2'!sf&:!s,%_dec8Z_le_dec!u&q!%/v`!w'@accepted!t/r@!t/+!x3'!t-qC!$yn/stmtP2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      (1): as ZiGetDictP and the other G10 texts *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** the fresh z_stream (dsl.c's new_stream), field by field *)
(** ** the model, windowBits general: inflateReset2 on inflateInit2_'s state (valid mode, no window) *)
Lemma ir2_init_keepPi : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (wb wr w : Z) (g : St),
  Inflate.inflateStateCheck s = false -> is_window_blk s = None -> H_reset2U.ir2_wb wb = (false, wr, w) ->
  (w = 0 \/ 8 <= w <= 15) ->
  Inflate.inflateReset2 ivar_16 hooks s z wb g
  = Prog.MRet (Inflate.inflateReset ivar_16 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w) z, g).
Proof.
  intros St hooks s z wb wr w g C WB OK WOK. unfold Inflate.inflateReset2. rewrite C.
  unfold H_reset2U.ir2_wb in OK. revert OK.
  destruct (wb <? 0); intros OK; cbv beta iota zeta in OK |- *; ZiReset2U.ir2_split OK wr w; rewrite WB; reflexivity.
Qed.

Lemma ir2_init_badPi : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (wb : Z) (g : St),
  Inflate.inflateStateCheck s = false -> ~ H_reset2U.ir2_ok wb ->
  Inflate.inflateReset2 ivar_16 hooks s z wb g = Prog.MRet ((s, z, Z_STREAM_ERROR), g).
Proof.
  intros St hooks s z wb g C NOK. unfold Inflate.inflateReset2. rewrite C.
  unfold H_reset2U.ir2_ok, H_reset2U.ir2_wb in NOK. revert NOK.
  destruct (wb <? 0); intros NOK; cbv beta iota zeta in NOK |- *.
  - destruct (wb <? -15) eqn:EB; [reflexivity|].
    match goal with |- (if ?b then _ else _) _ = _ => destruct b eqn:ER end; [reflexivity|].
    exfalso. apply NOK. split; [first [reflexivity| exact EB]| apply ZiReset2U.ir2_range_true; exact ER].
  - match goal with |- (if ?b then _ else _) _ = _ => destruct b eqn:ER end; [reflexivity|].
    exfalso. apply NOK. split; [reflexivity| apply ZiReset2U.ir2_range_true; exact ER].
Qed.

(** ** the state inflateInit2_ leaves: the oracle's fresh state, no window, HEAD, then inflateReset2's pure part
    (zlib 1.4: the four stores, wrap / reqwrap := wr and wbits / reqbits := w; board       ) *)
Definition init_pre2Pi (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap
    (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD) wr) wr) w) w.
Definition init_st2Pi (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  fst (fst (Inflate.inflateReset ivar_16 (init_pre2Pi g b wr w) zstrm0)).

Lemma reset_init2Pi : forall g b wr w, Inflate.inflateReset ivar_16 (init_pre2Pi g b wr w) (zs_set_msg MSG_NULL zstrm0)
  = (init_st2Pi g b wr w, mkZS 0 0 (if wr =? 0 then 0 else Z.land wr 1) 0 MSG_NULL, Z_OK).
Proof.
  intros g b wr w. unfold init_st2Pi. rewrite (reset_fst (init_pre2Pi g b wr w) zstrm0 (zs_set_msg MSG_NULL zstrm0)).
  unfold init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  destruct (wr =? 0); reflexivity.
Qed.

Lemma init_st2_wbitsPi : forall g b wr w, is_wbits (init_st2Pi g b wr w) = w.
Proof. intros. reflexivity. Qed.
Lemma init_st2_wrapPi : forall g b wr w, is_wrap (init_st2Pi g b wr w) = wr.
Proof. intros. reflexivity. Qed.

Lemma seq_init2Pi : forall g g' b wr w, 0 <= wr <= 7 -> 0 <= w <= 15 -> InflateIeq.SEQ (init_st2Pi g b wr w) (init_st2Pi g' b wr w).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInit2P ()) [] "#%?dp%1p%2p%3p%4p%5p%6p'2g0000S10Q10pB1000Q!s2-g000NS11!s:%g001[S12g0026S13g002RS14f1O2S15Q13f1g0030S16g003NS17Q17g0043S18O1O1S19O1S1:O2O2Q12Q!s\&Q16Q17Q!sC%;O1S1<O2O2g004XS1=g0053S1>g005MS1?Q!s%]0Q10O2!s'Ug005mS1@Q11O1!s?26OS1AO2Q!s'%!sb2!v:$Bg007jS1Cg009@S1Dg00:[S1Eg00<6S1Fg00=QS1Gg00?0S1Hg00@NS1Ig00AiS1Jg00CDS1Kg00D_S1Lg00F:S1Mg00GVS1Ng00I5S1Og00JPS1Pg00KkS1Qg00MGS1Rg00NcS1Sg00P?S1Tg00Q[S1Ug00S9S1Vg00TUS1Wg00V3S1XQ!si$WNS1Yg00XkS1Zg00ZLS1[g00[jS1\f5f4O3g00]CS1]!v6&g00]eS1^!w/$4Q14O3S1_!s>$_9S1`O2f3!s&&2!s&%Q14!s'6`!s5/g00`OS1aQ!yZ$2Q!yt$`mS1bQ!s%N!z>&cO1S1dO1S1eO1S1f!s<%gO1!s$3S1h!tg4g00aRS1iQ14!tX%!s0,!sI$6!tq+!t{'O1Q1CQ1DQ1EQ1FQ1GQ1HQ1IQ1JQ1KQ1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1VQ1WQ!wS$Q1YQ1ZQ1[Q1\f6f4O3Q!w:+Q1_!vQ&!vzV!tx,Q!uf6Q!uaOS1jO1S1kO3!~8$>g00bmS1lg00cMS1mg00cmS1nO3S1oQ1>!#3X$dMS1pf6!sw$fO1S1qQ1!uU$pf7Q!s3&S1rO3!#4@$S1sQ12g00eaS1tQ1oQ1oO2S1u!sw+f;S1v!sw&!xh%7!s%'!xt,wO1S1xO1S1y!x\'z!tF&vf7Q!s3&S1{!tF,|!uL$!u/&Q!t12b!t:-!t1&}O1S1~!yd+20!t--!s3&S21!t-+22!t-E7!s%4}O1S23!z{5O1S24!t?/!}B&25!t?,6!t??7Q!u2/7!sq/!s3%S28!sq,9!u2B;!sq,:!sq/!s3%S2;!sq,<!tdB!sq-=!sq/!s3%S2>!sq,?!sq'2!st3gO1S2@!se/!s3%S2AO3S2B!sY6!tO+e!tO,C!sh/!s3%S2DO3S2E!sh<!sk%dO1S2F!sp,G!sp/!s3%S2HO3S2I!tW;!se/J!se/!s3%S2KO3S2LO2S2MO2S2NO2!v7'O!tl-!{%5bQ!|,$2PO!ye0QQ2QO3S2R!sc@7Q1cO1S2SO1S2T!sf/UQ2UO3S2V!sf77!s/1x!tI/!se%WQ2WO3S2X!se-!{;'Y!s:-`g00gOS2ZO3S2[!s9$2Q13Q14f0O2S2\g00hhS2]f!vr$8!vN,^O2O2S2_!sp'l!#3V$iDS2`g00ibS2aQ14g00j?S2b!sD%kRS2cQ10Q!s+~!s+-1lg00leQ10O1g00n5S2d!tb%nR!t_%oeO2S2eO2g011>S2f!#A,'!#C\'!sB%^!sk$Q2f!sD2Q2e!s5$4pB0000O4g012H!t'$134S2gQ14O!#C8$eO1g014GS2h!ss$O4O4Q!#>;$2e!vt$n010!s#$20000g0155S2i!x$$!#97&S2jQ16!{5%4Q2iQ!s6%!sC'k!sC$T!sC+k!sC/lQ14!s>&l!s>/m!s3$d!s[+m!sC/nQ1:!s>&n!s>/o!t8$S!s[+o!sC/p!s3$}!sC+p!sC/q!s`$P!sC+q!sC/r!s3$w!sC+r!sC/s!s3$x!sC+s!sC/t!s3$c!sC+t!sC/u!s3$~!sC+u!sC/v!s3$!#:&&!sH&v!sH/w!u%$3!sC+w!sC/x!s3$!#;t'2y!sK&x!sK/z!sK'9!t2-z!sH/{!s3+!sC%!s6,2Q1<O4S2|f1O3S2}O2Q2dQ2}Q2Q!};%~Q1@!zS%g015RS3!za$2gQ2}O1Q!z,'3S31f0g016?S32f8!t`'!#5y'SO1S3!#;e'S34Q2}O3S35i201xi211vn1011!z\$21012101Q35!zu-101!~i%Q!tc-Q31f0Q32f9Q!sz+6!sp76!sp1!#::&i221jpB112!#7:&37!#4r017SS38O3S39!tJ$\Q1tQ2]!#MA$!uI$2S3:!s8&vf9!#4u&!v]$3;!#4r-Q2`Q2aQ14f!sB$<Q2df2!w0'3=!uK-!w'&f2!w&1>!ub,f2O3S3?!ua40Q3?!~J1!tJ&!t-0!so&:!so+@!so7@!so1!vR'!vX'31i!vX$!#=}&3A!vX'lQ1nQ1nO3S3B!tA$2Q2\Q!#88$4!ud%C!v79!vl$DQ2df1Q2W!sQ%E!v761!v71F!#9:&!z62!#:d%7Q!#<20!zB%G!{Z$3H!uq7H!vb9!tY/!tB&9Q!so'I!so7I!vb<!vW-J!vW$0Q!v45!v&'!vU%!tL34!t@614!t@1S3KQ3K!tF1S3LQ12g018mS3MQ1jO1S3N!{[/:@S3OO3S3PQ2L!tu'QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2g01;VS3bQ1BQ1kO2Q1=Q1sQ3aQ1og01<0S3c!v+$m!s+$lp-0f0g01<LS3dg01<iS3ei241bn01124!ul'i251epB0125g01=ES3fQ1nf0O6S3gQ!sa$=aS3h!uj'rQ1pf8!#LU&O3f0O2i262H0pB2126i271H!sv$7!tq$|Q3`Q1up-0g01>@S3ig01>`S3jO1g01?LS3kQ!s3'lS3l!#>g%1@JS3m!s3+hS3ng01ALS3o!s;'B7S3pg01BVS3qQ3qg01C6S3rg01CVQ!sN&Q3pQ!sD$Q!s?$D:!s?4g01D^!s<7EBS3sO5g01Eb!su6sO5O6S3tQ3tO7Q1]Q3q!te$FFS3u!tM7f2O6O8g01Fj!sE,rO2S3vg01GLf0f2Q3b!~t%O!#3#%g01H>f0!#Rz$nO!wW$Hj!wQ$4f1O3O4S3wi284__ff!wI$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__p1!wm$;p-0Q1uf1!{^-;f0!x^'{!#35%z!x^'1O2i2<7__arith!sw$<!#BV$Q1=Q22Q3_Q1oQ!yS$Q!yN+21!#F9%0!yN-!yH%!yC,26Q3^!sc75!sc&4!sc?9Q3]!sc78!sc&7!sc?<Q3\!sc7;!sc&:!sc??Q3[!sc7>!sc&=!sc?OQ3ZQ1o!s2$BQ2N!sl4A!sl&@!sl4!sZ$EQ2M!sZ4D!sZ&C!sZ9IQ2L!sZ4H!sZ&G!sZ5!sQ3KQ2^!sG%S3x!sJ%O4O4O4!xw-RQ3Y!{4$0Q2Q!#4^$2VQ3X!s:'U!s:&XQ3W!s:'W!s:&YQ3V!s:&14O2S3yQ1=Q37Q3UQ!#M8$2_Q3!#J}$`!s+$0p-0f0!#4^$IIS3z!s6'Q3eQ3di2=1pn0112=00031000!#8J&S3{!sG$>1z!sG$>0003001012=!s'$!#5s$S3|Q3fQ2Zf2O6!v+0!#=/0Q2!uA%|!#>m$!#DV%3!#DV'3~!#=;4Q3!#DQ040!#C1,3}O3S41!#C1541!#C{7!t0/!sp':!sp,2!sp72!#C{2!#7}$?2H1!xM$?!u{$!zu%2!z{,3AQ3TQ!#Cv'3;!w[:Q!wV/{Q3d!wQ/!w-'00!s?'!wI:Q3fQ38f3!wF@f3!w8$f3!w7'43!#AL53!w614!#Cl,3O3S45!#>n545!#@y7!t-/!so';!so+6!so76!#@y2!w4%@2H!}#%@!uf$!w:/3!w:-JQ3SQ!#D]$3Cp-!uO%iQ3jO1Q!#<:+InS47!sA$!#<@$f1Q!s6$g01JLQ10f1O2S48f1!sG'O4O4Q!#<`%Q3n!#<-9JjS49!sB:KNS4:!sB:L2S4;!tM%L]S4<Q!~9'4=g01M@S4>g01MgS4!#UQ$wO2S4@O4g01NJS4AO7Q!t&9Q!s}$Q4@g01NjQ4=O4Q4AO7!#=%+Q!#<|93O6S4BO8Q3vQ3w!#<%$!#;u$!#;l&A4__x!#;l$A!#;r,0Q3Cf2!#;u,A!#;{2!#Ek'!#L$&!#Ho$4C!#Jx1!#G<&2O3S4D!yA7D!z29!so6:!so+E!so7E!z242f1O3!#=V-!z$+!#7i%3LQ3R!ue%!#73%3KO2!sR/!sL$NQ3QQ1=!#]K'g01OQS4F!#GT$4GO2S4HQ13Q4GQ16Q1yO1S4IO2S4JO2!#PQ'g01Pk!sY$!#Sy'3S4K!sF$!t#,RDS4L!t#&MO2S4N!t#$Mg01S^S4O!sA&PO2S4QO2S4R!sg2U8S4S!sL&TO2S4U!sg$TQ!sZ%VO2S4W!#Ii$VR!x=&4PQ14O3S4XO1S4YQ2]Q4L!#p/q7f5!#p/94!s&&!#p7%Q!#p/~!#p/44ZO1Q4OQ4ZO1S4[O2S4\!v5'S!uzr8f6!uz:5!s&&!v&&!uz~!uz8]O1Q4LQ4]O1S4^!#U40S4_!}B$1!#LP$V!{&'!{=,XJS4`!s1%Y]S4a!vj$O2g01[8Q2yQ4F!s8&S4bO3Q1t!v~'[Q14O3!s4,4b!#X{$Q12Q4X!s>'`!s+$a!tE$!u<%3S4cO!#=}/112401S4dO2S4eO2S4fO2S4gO2Q1=Q4HQ4J!#9?8Q48!#8bAQ!#8]8!#7TA=Q4>Q!#89%8O2S4h!#7]%S4iQ4B!#7c,4i!#7H<!#7@512Q2\f!v#$5!#7H83f3Q1<O2f3!#5V,!ussB!uvBh!uv$!#;L$<O2!#:R4!seL4I!se,!vGQf1Q13f!tO&2!$-S$4IO!#:w93!#B:%!vU/O4!yU$KQ4g!#H|&!|M,=Q4RQ4f!s/$NQ4Qg01[US4!#Qq$3g01\C!s1+]8O3S4kQ4MO4Q!sI'Q4kQ4PO4S4l!t7&WQ4e!s/$UQ4V!sN1TO4Q!sN+_Q4dQ4YQ4\!te&4^!#:V,!#:|%4XQ4cQ3yQ3y!#L&$!s$%Q3P!#FC+!#Ij$3Of0!#EJ%!#L[%!#Bl$!s]/!s$;!~g'BQ1Cg01]]S4mg01^:S4ng01_[S4oQ4mQ1?Q4nQ4oO2S4pQ!#?&%?Q!s2$O2S4qg01`nS4r!#6?:g01bLS4sg01cdS4tO1!$-l$!$&SFS4u!#pe$!tI%2f!tZ%Q4ug01e=S4vO4g01fOS4wO4Q1lQ4qQ4r!#7{+4u!#6_1S4x!sx9xQ4vO4Q!sn$!sE51lQ!v5$giS4yQ4tO1Q1D!s<%Q!s7+!#9g7!sI1!#9u34x!te&z!#8v;S4{!#8y$4{!#L{/0!#92JS4|!{f-4|!#Mi0S4}!#:2,4}!#Ny44og01iAS4~g01i_S50g01j<S51Q4zO1S5!t5%O1g01kUS53g01lmS54Q5!#:V,g01mK!#@z$ngg020=g021Q!s8$22lQ14Q4vO2!s$%S55O2Q5!#mS00O4g024HS56O!#dQ01!s41O3O3S57!$2N$4m!xQ'mQ!{$+!y=&!#>194s!wu$!$2;LS58!yl858!yl-!z\558!z\359!sn99!z\EQ!zWq59!t`&:!zW=5;!zW%5;!zWZ5<!zW-5<!zW25=!zW-5=!zW7Q4~Q50Q51Q5:O1S5>!zH&Q53Q54Q5>!t-/!yi9Q!ydI?O1O3!#p+'g025XS5@Q5?O1Q1n!#AD&g0272S5A!z4a!#H@IS5B!yD9B!z4AB!z44C!sn9C!z4~!z4:C!t`&D!z4>E!z4&E!z4[F!y+/F!z43G!z4/G!z4BDO1S5H!z42H!z4lIO1Q!yda!#N~KS5J!xt9J!ydAJ!yd4K!sn9K!yd~!yd:K!t`&L!yd>M!yd&M!yd[N!x\/N!yd3O!yd/O!ydBLO1S5P!yd2P!ydlQO!$%l'Q12!#O7&lg028LS5R!#4{1lg029gS5Sg02;@S5T!sF$S5U!sK&O!#PX'2<YS5VQ!zl%VQ!t64!ss&>4S5WQ!sf+!sd+?OS5X!sd&X!sd<@jS5Y!sd6BBS5Z!sd&Z!sd<CZS5[!sd6E4S5\!sd&\!sd<FNS5]!sd6GjS5^!sd&^!sd<IFS5_!sd6JcS5`!sd&`!sd<L@S5a!sd/!w=,MXS5b!sg&b!sg&!sF/O2S5c!sF&c!sF6PKS5d!sF&d!sF+!sC&QeS5e!sC&e!sC&S5f!#B~$!tu1!#UC%g02S>S5gQ57!zk$!#UX$5g!yN$O2!tJ-!sV+TWS5h!sV2h!sV>V0S5i!sV2i!sV;Q4a!sQ14a!sQ65UQ2ZO3Q1!$-c/5e!#6s^!#[wKS5j!#6'8j!#6s@j!#6s3k!sn9k!#6s~!#6s8k!t`&l!#6s=m!#6s%m!#6sZ!$>l,Q5n!#6s2o!#6s-o!#6sAlO1S5p!#6s1p!#6skq!z/$!z+'!#w'$5g!yta7!yt:6!s&&!y|&S5r!y+9r!ytAr!yt4s!sn9s!yt~!yt:s!t`&t!yt>u!yt&u!yt[!$B},Q5v!yt3w!yt/w!ytBtO1S5x!yt2x!ytlyO1!yj%g02WJf1O3S5zO3!y~h9!y~M{!y69{!y~A{!y~4|!sn9|!y~~!y~:|!t`&}!y~>~!y~&~!y~Z6!#bv-60!y~261!y~-61!y~B}O1S62!y~162!y~k63O1Q5zO3!$?+/!#>E35UQ38!#<:$!$GL$!$G=&5eQ63!#5_s9f8!z_:7!s&&!zg&S64!yo864!z_@64!z_365!sn95!z_~!z_965!t`&6!z_=67!z_%67!z_[8!z_/8!z_39!z_/9!z_A66O1S6:!z_2:!z_jO1f2!#5Li:!ykM;!x{9;!ykA;!yk4<!sn9<!yk~!yk:<!t`&=!yk>>!yk&>!yk[?!yk/?!yk3@!yk/@!ykB=O1S6A!yk2A!ykp!#|D0!$Nt-!#Nd-XcS6B!#Nd-!#Jl-g02Z=S6CQ!#D;8iQ5yO1f1!{#,iQ63!s8%!$P<6!tF$!#Kt/4L!#N_$!t%34a!#\%`!#L4J6D!{$9D!{pAD!{p4E!sn9E!{p~!{p:E!t`&F!{p>G!{p&G!{p[!#a_-6H!{p3I!{p/I!{pBFO1S6J!{p2J!{pm!z\,4a!{-$!z\5Q12Q3M!#\4%!#>N'OO3Q5f!sN%!#r=&!s$?e!|e'!#z8$2[VS6Kf5f4f3f2O4S6LO1Q1CQ6Kf6!s;,M!#ke/Q5@Q6MO!#Yf-Q5A!sY%!sp$O4S6NO1!s;&7!s;,O!#^a8Q5R!sw2lQ5SQ5T!s<$S6PO!#^R0Q5VQ!t/%VQ!sz4!sd%WQ!s\+!sZ'X!sZ&X!sZ;Y!sZ5Z!sZ&Z!sZ;[!sZ5\!sZ&\!sZ;]!sZ5^!sZ&^!sZ;_!sZ5`!sZ&`!sZ;a!sZ/!vY+b!s]&b!s]&!sA-c!sA&c!sA5d!sA&d!sA+!s>%e!s>&e!s>&S6Q!z#%!#F;2!#]E'6L!|?$!s6,MO!#\M75h!sQ2h!sQ=i!sQ2i!sQ<4a!sQ14a!sQ66P!#]K96Kf8!{K%O4S6RO!#HA7!sK$7f6f5O4S6S!#IQ%!sF09!sF,T!#IqG6P!#Iq=T!tV<9!tX%O4!#CH26Kf:!sB1!#<wEQ6B!yh/!v;06CQ!v-9iQ6S!#<m3T!#<mQ!yr$!#<m56K!vg%f4!u=$!#6D/6R!#6D=!#3t$!vy+OO3Q6Q!sN%O!#6BCO2eg02\iQ6MQ6LO2ei2B2WRpB012Bi2C3WR!s3%Ci2D1w!s1$Di2E2wr!s2$E!s+$4i2F2g'!s2$Fi2G1g!s1$Go").
Qed.

Lemma init_st2_selfPi : forall g b wr w, is_self_blk (init_st2Pi g b wr w) = b.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_wblkPi : forall g b wr w, is_window_blk (init_st2Pi g b wr w) = None.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_headPi : forall g b wr w, is_head (init_st2Pi g b wr w) = 0.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_wsizePi : forall g b wr w, is_wsize (init_st2Pi g b wr w) = 0.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.

(** zlib 1.4's state after inflateInit2_, field by field (ZiInitU.ist0 with wrap / wbits general) *)
Definition ist2 (b : Prog.blk) (wr w : Z) : inflate_state :=
  mkIS HEAD 0 wr 0 (-1) 32768 0 0 0 w 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (iarr_u16_of (fun _ : Z => 0) 152 320) (iarr_u16_of (fun _ : Z => 0) 792 288) (iarr_u32_of (fun _ : Z => 0) 1368 1444)
       1 (-1) 0 b wr w.
Lemma init_st2_eq : forall b wr w, init_st2Pi (fun _ : Z => 0) b wr w = ist2 b wr w.
Proof. intros b wr w. reflexivity. Qed.

(** a cell across one step's write set; a zero cell of the memset's block (ZiInitU's tr5 / tr7 / zc8 / zc4, under
    names of this text) *)
Ltac tr5b C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                  cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
Ltac tr37b C MU37 WM37 ARB := tr5b C MU37 WM37 ARB.
(*     speed (              for G10): the     extent cell [CB 4096 (map .. (sched_ext ..) ++ rest)] -- its size is the
   literal 4096 (Cells.csize), so name it before any cbn / simpl_sizes, which otherwise reduce the schedule *)
Ltac sz4096Pi := repeat match goal with |- context [Z.of_nat (cells_size ?cs)] =>
                          change (Z.of_nat (cells_size cs)) with 4096 end.
Ltac tr5bE C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                  cbn [disjoint_from]; sz4096Pi; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
(*     speed: lia over the arithmetic hypotheses only (the proof context holds dozens of cell lists and records);
   falls back to plain lia if that fails *)
Ltac aonlyPi :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac | _ => fail end;
      lazymatch T with
      | _ <= _ => fail | _ < _ => fail | _ >= _ => fail | _ > _ => fail
      | _ <= _ < _ => fail | _ <= _ <= _ => fail | _ < _ <= _ => fail | _ < _ < _ => fail
      | @eq Z _ _ => fail | @eq nat _ _ => fail | @eq N _ _ => fail
      | ~ _ => fail | _ /\ _ => fail | _ \/ _ => fail | False => fail
      | _ => clear H
      end
  end.
Ltac lia_aPi := first [ solve [ aonlyPi; lia ] | lia ].
(* carry one cell fact to the munch's target memory, under the same name (tr5b's disjointness over ARB) *)
(* hide a cell fact from the stepper across a store run (it is carried afterwards by trQPi) *)
Ltac hideQi H := let T := type of H in change (hide T) in H.
Ltac trQPi C MU WM ARB :=
  lazymatch type of C with
  | rw_cells ?segs _ ?A ?cs =>
      lazymatch type of MU with
      | munch _ _ ?m' =>
          let H' := fresh "Htr" in
          assert (H' : rw_cells segs m' A cs) by tr5b C MU WM ARB;
          clear C; rename H' into C
      end
  end.
(* the refuted side of a branch of the inlined windowBits decode: the zified condition [H] reads a register through
   its 64-bit mask (Z.land _ (2^64 - 1)), which lia does not open: as mod, then the division equations *)
Ltac landl H :=
  repeat match type of H with context [Z.land ?x 18446744073709551615] =>
    change (Z.land x 18446744073709551615) with (Z.land x (Z.ones 64)) in H; rewrite (Z.land_ones x 64) in H by lia
  end.
Ltac brlia H :=
  first [ lia
        | landl H; change (2^64) with 18446744073709551616 in H; Z.div_mod_to_equations; lia ].

(* [negw a1,a1] on windowBits in -15 .. -1, in the fast stepper's form (the register read through its 64-bit mask) *)
Lemma negw_land : forall wb, -15 <= wb < 0 -> bv_swrap 32 (0 - Z.land wb 18446744073709551615) = - wb.
Proof.
  intros wb H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2^64) with 18446744073709551616. exact (H_reset2U.negw_small wb H).
Qed.
Ltac tr7b C MU7 WM7 ARB := eapply rw_cells_transport; [exact C| exact MU7| exact WM7|
                  unfold H_reset2P.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
(* the plain memset's zero block is at S + 8 (7168 bytes): [o] is the offset in the block, the cell is named at
   S + (8 + o) *)
Ltac zc8b ZBl LZ S o NM :=
  let P := fresh "P" in
  pose proof (cells8_val _ _ _ (piece_cb _ (S + 8) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
  change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellP.sl (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 8)])) with 0 in P;
  let z := eval vm_compute in (Z.of_nat o) in
  let zo := eval vm_compute in (8 + Z.of_nat o) in
  (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.
Ltac zc4b ZBl LZ S o NM :=
  let P := fresh "P" in
  pose proof (cells4_val _ _ _ (piece_cb _ (S + 8) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
  change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellP.sl (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 4)])) with 0 in P;
  let z := eval vm_compute in (Z.of_nat o) in
  let zo := eval vm_compute in (8 + Z.of_nat o) in
  (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.

(** the state struct as zlib 1.4's inflateInit2_ leaves it, wrap / wbits general: ZiInitU.init_rep's text ([mb] the
    memory right after the memset, [m'] the memory at the return) *)
Lemma init_rep2Pi : forall (mb m' : mem) S pv b (iwr iw : Z),
  0 <= iwr < 2^31 -> 0 <= iw < 2^31 ->
  rw_cells psegs mb (S + 8) [CB 7168 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)] ->
  (forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m' (wa x) = mb (wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  rw_cells psegs m' S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] ->
  rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 iwr)] -> rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 iwr)] ->
  rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
  rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
  rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 iw)] -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 iw)] ->
  rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (init_st2Pi (fun _ : Z => 0) b iwr iw) 0)
  /\ IS6P.is6_arrays m' S (init_st2Pi (fun _ : Z => 0) b iwr iw)
  /\ ZiRepP.isk_ranges (init_st2Pi (fun _ : Z => 0) b iwr iw).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInit2P ()) [] "#1dup%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g02^<S10g02^_S11g00`mS12Q!s%1g0043S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g005mS1:Q10Q11Q!sM%;O1S1<O1S1=pB1000S1>Q1>g0!s1$?Q1?g000NS1@Q!s4'1[S1Ag0026S1Bg002RS1Cf1O2S1Dg00hhS1Ef1g01[8S1Fg0030S1G!t|$!tt&HQ1Gg003NS1IQ!s%,!sD&JO1S1KO1S1LO1S1MO2S1NO2S1OO2S1PQ1Pg02_=S1Qg02`CS1Rf8g0155S1Sf6Q1G!uQ&TO2g02aKS1Ug02akS1Vg02c0S1Wg02d5g02dTg02e1g02eOg02emg02fKg02fiO1!s$,S1Xg02gGQ1XO1S1YO2g01>@S1ZQ1VO1O3O4!v9%eaS1[Q1AQ1BQ1Sf8Q!un&2!uV$!wc$\O1S1]O1S1^O1S1_O2f0O2Q1Ef0!sY3!s_+!v7&`O1S1aO1S1bO1S1cO1S1dO2O2O2Q!tE>!s++!sm&eO1S1fO1S1gO1S1hO1S1iO1S1j!tZ;c!s_%k!t:EIQ!tt%lO1S1m!v\'n!u[AK!w-,o!t1B!t4%!xM$p!sX%q!s,%r!vfD!uh$sO1S1tO1S1uO1S1vO1S1w!tB?!xv$S1x!t,AI!s%1m!yQ/y!s1,z!t8'!uQ:!s%8!{u${O1S1|O1S1}O1S1~!sv$20!t6-21!tqC!sU1!tX$!s$/g0053S23Q1=f:g02hQS24f!sT$f;Q!s1'O3!#3,$i201xpB1120!uB$Cf8O2!uL&9Q2!u\$FQ!~H$Q18O1S25O2S26!ut,Cf9!t|%9Q26!v5%QQ1Rf<f;Q1UQ!}c$iPS27g02jUS28Q19f:O2S29O1Q!}10!s^$=Q1Sf<Q1TO2!sf%Q27Q!s\$!{u7I!s8-LO1S2:O1S2;!v@,!vF'<O2S2=!t@8>Q1Sf=!t+$6O1S2>!tH'g02k;S2?Q!ty:?Q1Sf>!s_$sO1S2@!u%,?!u%%f;O2!sa8@Q1Sf?!sa$bO1S2A!ud?!s%}I!s%o2:!w=3!s$~!s$&S2B!s,%CO2S2D!w28AQ1Sf@!vn$7O1S2E!wm4!w2C!{_$FO1S2G!tM3HO1S2IO2S2J!tK8!|X$AQ1d!xO6!u&$K!s]/S2L!s`+CQ1SfB!ti$}O1S2MO2Q!sE-DQ1SfCQ25!z35?!z3:EQ1SfD!sx$qO1S2N!sa5@!sa:FQ1SfE!vF'^O1S2OO1S2P!tc1GQ1SfF!sM$uO1S2Q!t00KO1S2R!ud/S!s`+HQ1SfGQ1k!sw1IQ1SfH!wf1l!wD,TO2Q!sk-JQ1SfIQ1o!w36!s?$!#8;1!s+%g!xB3UO2!u}:KQ1SfJQ1GQ!x}%V!t78JQ!si>LQ1SfKQ1w!sa8K!sa?MQ1SfLQ1z!#338IQ!{s'WO2S2X!sj1g02l@Q1<!sW$;!z;$Q1XO3Q23g02lbS2Yg02mAQ1<Q1YO2S2Z!sF$S2[eQ2[g02maS2\g01?LS2]Q1<O1S2^Q1YQ2^!to&QQ1SfOQ1TO2S2_!tr&1WQ1Xg02n?S2`!t+$Xf0O3O2!tl/i211lpB0121Q2\Q!s~4!st1!#;g$!sd,!s_%fGQ!t/'Q1YO3g02n^!s6+!s}$YQ1XQ!u_$o>S2af0Q1XO2i221n!sj$2g02oX!#DN$2bQ2Zf0O6O4O6g030<Q1<g030ZS2c!t/&319!vN'O6!t{&PQ1SfN!#:_-!ux&31U!tV$c!vv$O2S2d!{r/eO4S2feQ2f!ty/Q2ag032cS2g!s`&2S2hf0O2!u#%Q!tu%1O6Q2aQ2hQ2ZO2S2ig033:S2jQ2i!#=e$Q1Cg033aS2k!uV&lO2S2mQ2kQ2ZO1S2nO2S2og034AS2p!tP$?!s{$kQ1Bg034fS2q!t1$mg035HS2r!to$Y!sQ&!#Jw%35n!sz$!s%$1Sg036NS2s!u4$Cg01;VS2t!sS$CO2S2u!u^$lQ!s:%!tc%vOBS2wQ2ZQ2n!s?'!tl$xO<S2yf0O4Q2oQ2jQ2[Q23!sF%Q2lO3S2zQ!u2,3Q2YO1!tY$3Q1?O1!t{%g0371!s^'kf1!sI$f0O1!{t$Q2Yf1f0!xM$7N!s1$2O3i231y!w9$3!s+$0!tl'x!u6'vO<S2{f3O4Q2zg0381S2|!vy&}!#Aa$!u<&~Q2|!wJ%3!#BT%!un%31g038VS32Q1HQ25O2S33Q1EQ1CQ1HO2S34!sU'5O2!s?&26O2S35!#CU$!#Ob%36!sN&!s\%7g01<iS38g039>S39!t,%f1O3pB0000i242Ha!uN$4S3:Q37Q38!t9'6O2!t'+!sF$;Q!to%1MO2S3<Q!td+1M!td+1NO2S3=!td1>!t#&!tO%1M!tO,!tI'?!tI01N!tI3!#Qt$Zg01>`S3AO1Q2]Q3AO1g01JLS3BQ1?f1O2S3Cg01@JS3D!xf$g01@hS3Eg01ALS3F!s;'B7S3Gg01BVS3HQ3Hg01C6S3Ig01KNS3JQ!sQ&Q3GQ!sG$Q!sB$L2S3K!{S%9bS3L!s1$1MgS3M!to$3O2S3Ng01L]S3O!y}$2O2S3PO3S3Qg01M@S3Rg03:ES3SQ1?Q!sL%!wu%TQ19O3S3UO4g01NJS3VO7S3Wg00]CS3XQ3HO1Q!tk9Q!tf$Q!ta$!s+'N!t+'TO2S3YO3S3Z!s9&2!vJ$[O3Q3RQ3UO4Q3VO7O8g01Fj!t-,IO2S3\g01GLf0f2Q2tg00bmS3]g00cmS3^O2Q23Q3]g01H>f0f2O2Q3^O3dg01Hj!~L%f1O3O4S3_i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y;$8!sr$BQ1Sf0!#Kf$!{g%`!#5<&Sf1!u`&a!uU$!{#38f0fYfOO2i297__arith!t6$9i2:9__sat7161!s9$:i2;!s9+2!s9$;i2<!s9+3!s9$<i2=!s9+4!s9$=i2>5cstr0!s5$>i2?4cstr!s4$?i2@4LBD!sB%@i2A2L!t>%A!u;,P!#97$2kQ2hO1S3b!u@&!#6m&!sN$!#4k02!x=&c!sJ'AQ2a!#4n$Q1BQ2kf2!sS%1O!sN$d!v4%!sB&!so1af2f1!vV'S3eQ3dQ2af3f2!s;'Q2q!t&%f0n20010!s#$12!s-%0i2B1m!wx$B!#:G&!tc$3e!wL$B!s+$2f0Q2g!s|%S3fQ2hQ2\!xO$!uR$3!ta%2!ta$!xe$f0Q3bO2i2C1z!s}$C!sW/Q2cO1Q2l!sT'!sm&4!sm%3O!#Sa%!s_%f1Q3bQ!#:6%XO2O6Q2kQ3fO1Q2s!ta%O6O3i2D2H!wp%Di2E1H!sd$Ei2F1w!s1$Fi2G1f!s1$G!uZ'cQ2aQ2g!vb%Q2h!z?0F!s+$GQ2j!x\,R!zq&g!uU$S3h!xZ%!sF%3gQ2m!{O+iQ2pQ!#<\%BQ1?f!#6;$!#9?$!#<p%:hQ1B!#:X%1!#:S-S3jQ3h!s{&!sb-2mO1S3kO2Q2r!t''!s%/S!t70!s19S!sS&2t!tS%;F!t^+;i!}N$!t^$4!wG&!y,&S3lQ3g!uZ$tQ1?Q3gO2Q3bQ3kg03<MS3m!#?D-!#?<&!tP82Y!#>j&!{,&!uj'n!#@C$Q2wO<S3oOBQ26!s%$!sT%!vu$p!#>N&6Q26O3eS3qO<f1O4Q3iQ!#A}$2oQ2y!#=v$!#?b'zQ2{f6O4!s0$}Q2~Q30Q31Q33Q36Q3:Q3;Q3<Q3>Q3?Q!#:]&Q!#:X-Q3CQ!#:D%Q3E!#7z8!#89?!#8&$CO2S3rQ3RQ3N!#7m%S3sQ!#8|H!s^%Z!#8M'Q3\Q3_!#7E$!#79$!#70$!vo$!#7$'Cf0O2S3t!#=D%3a!#6f3\fSO!#65$9!#6N$!#6A$!#64$!#6#$!#5v$!#5n$!#5f$!#5`$i2H3SZ!}/%H!t0'g!~8%!tA&Sf1Q1G!#ef$3uO2S3v!#5X%w!tq$!#6L,W!|n$f3O2S3x!#_E-Q3xQ3u!#`^%!#^s$Y!#^c'fZ!s1+S3y!#^q&!#^l$S3zg01<0S3{!z1%g03=2S3|f!#eu$3}!{a%=RS3~Q1RfY!tY&X!~I%40f0O2g03>US41Q!s%+2!#e{$42O1S43O1S44g00f;S45g03?4Q1YO1S46f0Q1CO3O5!#4$&\Q1?f3!wb'Sf0!uN$S47!v2$!sL%f1Q3}g03@CS48!#6u%49O6!#3o&}!sZ$!#;}%!sw$4!}1'!vk-Z!u8&:f1O2S4;!vn04;!vn3\!vc,4<f]!s4-=O3S4>!vt/!tu+2kQ3|f4!sN%?Q48f4!x+$4@O6!t^3Y!t^&A!s\&5!s\%BO2S4C!tk1C!v3&D!tn-[!t`-EQ4<O3S4F!tc/g03@aS4Gf[fZQ4CQ44Q45Q46Q4B!wJ$g03B2f[Q4AQ2e!#9E$Q1Y!tX&f:Q2tQ1:Q1VO1g03CGQ1VQ2dO!wB$Hf9g03CiS4IQ2aQ2c!u6'2S4J!{\%g03DTS4KQ1Cf5O2S4LO2S4MQ!#N`3Q2q!#Mz$Q2u!sm&Q4LQ3m!sK$!#6B&3|!#61/kQ1?Q!t'%!#;`&0S4Ng03E1f5f5!#5z$f5O2O<S4OO<S4P!#:X+4B!vn&Q!yJ%!s<&L!y],S4R!#:N=3jQ4Q!#9T14Nf5O1S4SO1S4T!sp&!#:3]3lQ4BQ4TQ!#9@M3n!v_+SQ!ul%UQ3uQ3u!#:D&!ul$VOBQ21!s%$!#9@$!ug$W!#9-$S4XQ4R!vJ-:!#=r$4Y!#=r-4:!#=r,4Z!vJBY!so'k!v3f:!tK$!u/$4:O2S4[!#<f$Q!#;h,3qO<f9O4S4\Q4Z!#;N/;O4S4]!#;Q2>O4S4^!#;T1g03E^Q1Cf;O2S4_!#qX&E!s9&!#<h%!zD%!sI$`f;!#[g$AQ1Bf!#]C%!sL&`!#5N$!|M$a!s[&<O2S4b!w_$!#<f8p-0!v?'UQ3Ag03F@S4cg03FlS4d!#7Q$GUS4e!s1%H>!#xW$`OS4f!#vp$2S4gg03H_S4h!tW$!#7R%2S4iO3Q!s;%2cO2S4jO3S4kg03IHS4l!#[M$3AQ4cQ!t9$!sR&4!u9$mQ4kO3Q!sM%!#>X$O3O3!#R6,InS4n!sW$n!#Pv$?lS4oQ1?O1f2Q!#RQ$!sq$pO4f1Q!sA&O4!#?<Ag01CVS4q!sB:JjS4r!#?tUrg01NjS4sQ!#Rj%`O2S4t!#?y&4u!sfBNg03J4S4vQ!s[+O7Q!tY9g01FFS4w!sB7f4O6S4x!t<CQ4vQ3r!t7+O7!#Ah+s!#A>Bi2I4__x!#64$Ii2J4__p!#H=$J!z/-!{S-1!{,'f0f1!{H&f!s9+!{?+Q1D!#B#-!s+$I!s+$Jf0Q1BfB!#Cv$4yfBf5f6O4!#BB,!#B</i2K!#QP'!u8%Ki2L5z!#R@'Li2M5H!s5+M!#Bm-S4z!#Bp-!#Bi$i2N3Hf!#Bv$NO4f7!#6$'4f1O3f6f8O>f0Q4I!#:]$Q4C!#5C%CQ1SQ4AQ!#:_${O2!#5C@1C!#:i%4CQ4{!#5DcAQ4A!#5D&AO2Q4B!#;c%!#8bUL!#8b%|OBS4}O<Q!#89$!#5z$!#5j$!#5Z3Q4_Q4aQ!#4TJ?!#3:3e!s+$gQ4mO3S4~!s='iQ4jO3S50O3S51Q!#3u=3O2S52Q51!#3u=Q!#3p,Q!#3k2!sg$3!#3k0S5!#3nBQ!#3i8!~1:Q!#3#C!#3\$!$/,%2S55Q!#32GQ!#3,95O6S56!tBA!t2%!#3,9!#Nq9!#N9P!#`7$ZQ55O3S57!#NG'!#41B!#4%&O4__x!#U:$O!#4/$S58!ye1!#45,!#Fz&?f1f2!#45&3!s9'!#45-!}o,1Sf2!#M[+59!#OR,!#4W6O!#4]$S5:f0Q!#4V%ff6f]O6!#4Z:!#4M$!#4D$!#4;4!#484!#41&!#3q%4D!#B6/{!#C&$5;!#^t%!#B6?DQ5;!#3hcCQ4{Q4}!#DV%!#DK$!#A{$p!#3%lQ!~{9mQ50!~54S5<!~63p!}r1=!#Vx`!zt$55!#W%%!w6%>!#gr%[!{&&!|7DWQ!#iHM57Q!t0+U!|4R!vY&3w!y9%f1!#k[$5!#[H%5@!yQ&59!#K;%6!{J=f0!{6$<f\!#<j<!{6[O9i2P2Ag!s6$Pi2Q2H!#jH$Qf3Q49O6Q!#VO$XQ3x!#QB'f3!#Ue%Q!#W6$!s;%4!s;$!ul$!sY$Z!#<q$f5O2Q44f0!#V<%Cf0!#Pw$J[Q1X!s\&!t6+!#K;$0f4!s[$Q1CO5!#>>%E!s+'012P!s+$Qi2R2F!|#%R!s+$G!tL$tQ3wQ3z!u021CO5!w$2!w-'!s]'1BQ!#l6%S5A!x0$!#UO&40!#48$B!#U8/5BQ1T!#V}-Q3yQ4E!#ZZ15C!vE&3}!v;50O2Q!#Z0-44O1S5DO1S5EO1S5FO1S5Gg00dMS5HQ!#Z%G1TO2S5I!#Z%2Q!#Ys0!#l`$!#Ys@[!sr&Jf!v2$K!ut1K!ut34=f^!#X-+5LO3S5M!#Yh74?Q!#YS34:Q4BO2S5N!t51!$$l$S5O!t8$!#Za0Q4Gf\f[Q5NQ5GQ!v?$!#Xw,Kif\Q4:!#Xw6;Q4Hf:Q4IQ4JQ4MQ!#Vg1!t@%P!#Vg1!vQ+S5Q!#83@5P!sY$T!sY&!#VPf4UQ1TQ1T!#E-%!tp%R!#Uk'!#U`'5SQ5Q!uC,5J!#U`$5T!#:P-5J!#U`,5U!uCBT!so'!#U`e5J!tK$!u:$5JO2S5V!#U`9:O4S5WQ5U!#U`/<O4S5X!#U`2?O4S5YQ2zQ!#Je6!#5C&f8!#G|&5Gf1O3f7f9!#J^05N!#J^/:!#J^$5Z!#J^K5NQ5Z!#X|h4[!#JV%4|OBS5[O<Q!xJ%!v3%!u{%!uk%!#=nR58Q!#Ab-gf6f^!#Ab{5O!z80!#fO%5\!#AbE5OQ5\!z0d!wY$5[!|M&!|B%!#Ab+!vrk!te%!#A<,!#A#kY!#@t~Q57!t0,!#@tY5AQ!#@_-!#5J$!#@_Bgf<f]!#@_v!s0$P!s+$!#@S1YQ5B!#8v'!#@S2!s;%!#@S2[!~f%f5O2Q5G!#@S4M>!#@S5!#=s&4!s[$!#@SA!s+$!#@M05AQ5C!u&2!#@MH!#tU$HO2S5]!#:H%^!wk$!#<S'A!#@W$_!#<R0_!s[$!#<O$!#nM/S5`!#@L5!v4'0O2Q42g016?S5a!#@+I!tl$b!#@+BH!#@+D\!#3P%c!#@+$d!uI1d!uI,!#@+$5Lf_!$VQ,S5e!#@%K5J!#@%%f!t21f!uD&g!t5$!#@z0Q4Gf]f\Q5fQ42Q!v<$!#@%,NLf]Q5J!#@%6<Q4Hf;!#@%<!t@$h!#@%2!vN'S5i!#6RAhQ!#@%%H!#@%nHQ1H!#@%&!tp$j!#@%5kQ5i!#@%,c!#@%%l!#8o/c!#@%-m!uCBl!so'!#@%fc!tK$!#@%$c!$+H&!#?~3;O4S5nQ5m!#?~/=O4S5o!#?~2@O4S5p!#?~C9!#`|'2f1O3f8f:!#?~1f!#?~-5J!#?~%q!#?~LfQ5q!#CBh5V!#?~/rO<Q!xG%!v3%!u{%!uk%!#?~ahf6f_!#?~|g!z50q!zv&s!#?~FgQ5s!vld!wY$5r!|J&!|?%!#?~,!vrj!te%!#?~vT!#?~~Q57!t0,!#?~Z^!#?~0H!#?~Fhf<f^!#?~~!#?~4ZQ5_!#8s'!#?~3a!#?~6\!~f%!#YS$2!#?~4Oa!#?~5!#=M&4!s[$!#?~U^Q5`!u&2!#?~B1BQ1Tf0O2S5!#YW$v!#^H%u!sD$!$nS&Z!#?}$v!#<N0v!$1U+!#UN0S5w!#ceA!#cYA!$:u1!{z/!$KqEZg03PoS5xQ!#Hq+O3S5yQ4v!$L7+!#j~$z!|++!zvES5{!to&!$#f$1SQ5Ig03QRS5|!$JI&5}O2S5~Q1Sf0f1O2O3!{&/S60f0f=fd!$:jZ!s+$H!tO,4:Q5|f3!tJ%61O2Q5vO3!z[&!#:'$5|f4!sF&2O2!zc,]f0!#_`+!z\$7Q62!#N&A!$?s~!$?s1Y!$?h/!#pRN!xh%3N!xh$S63!$?sM5!$?i&5}!$?i3>f=!w}OS!$O#%!x$1!v}~!v}Q!{n+!#jc&P!w0Q!sf$63Q!#lU3!$CzI47!$xb%!#8O$!$>n,!w=4<O2S!$$B%!|?[!#4|,Q5cQ5|f5!{z&6O2S67!#50/67!#50'f3f1!$Mu/]!s]&8!#GD$69!#@5-68!#GD,6:!#@5@69!sY&!#GDf68!tK$t!w[$8!#GD;<O4S6;Q6:!#GD/>O4S6<!#GD2AO4S6=!#7`Q!zf5!#su,53O4S6>!#~dC!$33U5y!zB$!#~P$!%/F%2S6?!zR&S6@!sfA6?Q4s!#@j&y!{;$!$#,+!{w'!tgXzQ3RQ!tW-A!tWNz!tW1!#B=H!s+$O!wW-!{^$5~f2O2S6BQ1Ef2!{m$~!#=V+!#>$'1!sL%Cf3O2S6DQ1Ef3!ze$C!sS+!#Bx4!s+$Of0f;f@fgf:!#B~/!}bTO2i2S2Hx!u>$S!{L%O4Q1Sf[f4O2f0!#K:%!#AF?5tQ5uQ5w!#B:'5v!#smF5!#sm'!u}$E!v^,!tM$!v3$F!#320F!#pv+!#Va0S6G!#8<Y5{Q!#>f%e!#>fj5JQ61O2Q6F!#>\/cQ!#>R0^f0!#]e+!#>R,!#LV3!#:z8!#L}?!#:z~!#:z1Z!#:o^!#fP3!#:oI5I!#:o1!#t?'!|@/Q!#:gm68Q!#:]$H!zQ1H!zQ+!#:]3^!#:]%I!#:]%J!#:]/I!#:]-K!#:]AJ!sY&!#:]gI!tK$!#:]$I!#:];=O4Q6K!#:Z/?!$_&4B!$_&P!#:T7!#:D[!#9_Q3Y!#9_M!#92Q!t&0!#92[!#9$0!#5B'1AQ!#8m0!s@'!#8mAh!#8md!#8g4\!#8gO6EQ6G!#TX'6F!#l/F!#8g$5]!#8g%LQ!}>-f\!#8g$M!}<1M!#iY+!#iC0S6N!#6%Y!#8g+f!#8gkc!#8g%M!#8g-68!#8g1_f0!#VN+!#8g+!#Dz$!#Dj$!#DZ$!#8g7!sM5!#Lc~!#LcE!#]R'!#8rZT!#8rYb!#8r2H!#8r~!#7G$!#8r$O!z\1O!z\+!#8r3_!#8r%P!#8r%Q!#8r/P!#8r-!$_xA6Q!sY&!#8rgP!tK$!#8r$P!#8r;>O4Q6R!#8r/@!#8r4C!#8r~!#8rrT!#8r}T!#8ruH!#8r;H!#8rGi!#8rv]!#8rPLQ6N!#^g&Q6M!#d{Bg03QoS6SfZQ4AQ2<f!%Df+!s8$!%EP+=O1S6T!%Fk1g03SLS6UQ2<!%RC%2EO2S6VO2S6WO2S6XO1S6Y!%=;,6Z!%Bm$>!wJ$V!st$]!sC$!~[$!tI$4f3!t7%f!%>>%!%9D$S6[!sb%!sN'5f4!sF&3Q!%Cr45Q1Sf4!$tF$SiS6\!$tF$O!sz'2f!t^$]!$|~$1000S6^!tS:!t'4!wb$3Q2kQ6\f2!s~&6[O4O2!tk66]O3O4S6_!t6%Q6_!t6,6f5!sN&4!t666Q1Sf5!t6&4!u603f2O3!u3,g03Tmf4f3f2!vM$5f1!%,l8T2cs!yK$Ti2U2c!z2%Ui2V2c!$`I$Vi2W1A!s1$W!s+$BS6`!wx86^!y]$T!s+$U!s+$V!s+$W!s+$BS6af0f\Q5JQ6TQ!xv,f1O6!ux,!sF$!yo%6T!yA/b!u}+!#nX%!u~%Q6TO1O1S6cO2Q6Z!w:%!ss']Q5cQ!s`-]!#>l&!sS'Q1Ag03VJS6df^f]g03WZS6ef\Q1CO2g00CDS6fg02[VS6g!uj$C!%<Q$f[fZfYO4S6h!sR$!sr'XeS6if^f]Q6hO3g03Z4S6jQ6hO1O2O2f0!tY&_Q6I!ti/`!#9\%!ti,6SfaQ1Sf`Q2AO2S6kQ2CfP!sW+aQ6k!}8-DO1S6l!}I2Q6UQ2CQ!}9%mO2S6nO1S6o!vv/p!yw$6`Q!we$cQ1Sfb!t@&qQ6lQ!sT,!wo1cQ6q!wo'l!sw/r!tq+c!uJ$q!wo'l!wo%sO2Q6p!wo1dQ1Sfc!tE&tQ!sj-d!sj$tQ!s]+Q1AQ6dfefdQ6efc!wC$Q6fQ!we2bfaf`O4S6u!we,Q6i!s^%uO3Q6jQ6u!w[2fQ1Sfe!tU$!tR/g!#?;%f!s@&!tY+6SfhQ1SfgQ2PO2S6vQ1CfQ!s^+hQ6v!wX'R!wa61!wa'wO2S6xO1S6y!vh/z!wa0jQ1Sfi!t8&{Q2RQ!sT,!wa1jQ6{!%Tv-j!vb${!wN&2R!wN%|O2Q6z!wN1kQ1Sfj!t2&}!sj/k!sj$}Q!s]+!wN&lfkQ6efj!wN;ifhfgO4S6~!wN1!s^$~!wN&~!wN2mQ1Sfl!tU$!tR/n!wN&m!s@%!tY,6SfoQ1SfnQ1zO2S70Q2W!wN-oQ70!wE-XO1S71!|97W!wV%72O2S73O1S7!#7,,S75!wV0qQ1Sfp!t@&6Q71Q!sT,!wV1qQ76!t=&7!%]4-77!tq+qQ1SQ76!wi&7!$QV$78O2Q75!wi1rQ1Sfq!tE&9Q!sj-r!sj$9Q!s]+!wi&sfrQ6efq!wi;pfofnO4S7:!wi1sfrQ7:!wi%7:!wi2tQ1Sfs!%Y3$!tR-u!wi&t!s@&!tY+!#Hk-u!#Hk$7;!#Hk$7<!#Hk-7;!#Hk,7=!#Hk@7<!sY&!#Hkf7;!tK$tQ1?Q7;!#Hk;TO4Q7=!#Hk/V!#Hk4Y!#Hk$!#He$2}Q2~g03[ES7>!~U+7!uJ%C!w<$S7!$+v$!sB'A!s4'wO2S7B!#C4-S7CQ7>!#8#'7!$he&2!sm$EQ!sb,mO2S7F!sb1G!%P}%2EO2S7H!%P}+!%fG$E!tQ,I!s_1J!%P}/2E!%P}37K!sH&7A!#E,,4S7L!t}$!|k'M!t>'WO2S7N!t},!},%O!tD1P!sb$<!sb&Q!sb'<O2S7R!ua-!ss$S!sb1T!#L~:g03\6S7U!t#,Vg01VR!#VQ%6VQ1CO3S7WO1S7X!s<&2<!%Yu$\WS7YQ6V!tB$g03]4S7Z!sp,[!$%f%!tP$\g03]TS7]!sF,^Q7IQ1!uj+[!w;%7[!sE&_!#EV'7`g03^;S7a!sc,bQ1E!tm&2S7c!sn$!s7$!sn%BQ7[!}z%!sk+dg03^bS7e!sk,fQ7W!u`'W!u`$!sS'gg03_HS7h!sS,i!sS,7[Q2<!sS,jg01=ES7kg03_nS7l!s[,meS7nQ7mQ7!#6S,oQ!vi,W!}m$!vd$72O2Q7Z!sN,p!v_/qQ7]!sA,r!vZ1p!vZ&p!sE&s!um,tQ7a!s^,uQ!vJ0p!vJ&p!vJ2vQ7e!s[,w!up-2!vE0xQ7h!sN,y!sN-pQ2W!sN,zQ7kQ7l!sQ,{eS7|Q7{!v6$!|u'}!v6-C!v6,6m!v6&!sN'~!v6-80!v6$!sA&81!v61~!v6&~!sE&!uY,83!v6$!s^'4!v61~!v6&~!v6185!v6$!s['6!yU-m!v6/87!v6$!sN'8!v6-~Q2!sN-9!v6'!sQ':eS8;Q8:Q7!#AK+8<!v6,1!v6/w!v6%!sN+=!v6/>Q7]!sA,?!v608=!v6%8=!sE&@!uY,AQ7a!s^,B!v60!s^%BQ8=!v62CQ7e!s[,D!v6-w!v60EQ7h!sN,F!sN,!sx%!sN+G!v6&!sQ+HeS8IQ8!#^L$!#a}=!#afH!#X>$GQ1aO1S8JO2O3!$8\,Z!#}>-!#a?D!#eS&f0Q8JO!#Y,$I!#|N$!$8<%f0p+01^O!%/q$9!sX+p+01]!s[+!s6'1TO2!se&ei2X3H2!#gC$Xi2Y3H2!sk%Yi2Z3H2!$>P$Zi2[3H1!#YU$[i2\3H18!s3$\i2]3H17!s3$]i2^3H1!u7%^i2_3H1!uJ%_i2`3H1!#ZD$`i2a3H1!%\q$ai2b3H1!tP%bi2c3H1!tP%ci2d3H1!tP%di2e2H!tO%ei2f2H!tN%fi2g2H!tM%gi2h2H!tL%hi2i2H!tK%ii2j2H!tJ%ji2k2H!tI%ki2l2H!tH%li2m2H!tG%m!s+$D!s+$Ei2n8__sat!%3o&ni2o!s8'!sb%oi2p!s8'!t$%pi2q!s8'!tF%qi2r!s8'!td%ri2s!s8'!u&%si2t!s8'!uH%ti2u!s8'!uf%ui2v!s8'!v+%vi2w!s8&7!vJ%w!s+$!#l;Dfu!y1+7!%Lj%3!%]'+1Sfv!yA,!s;$QQ1Rfxf0Q6Z!%th%C!%|M$v!so$S8Kf0!%sS'wQ8K!#Sd$!#Ef-w!#Ef$8L!#Ef$8M!#Ef-8L!#Ef,8N!#Ef@8M!sY&!#Eff8L!tK$tQ1?Q8L!#Ef;VO4Q8N!#Ef/X!#Ef4[!#Ef3Q7?Q7CQ7DQ7GQ7HQ7JQ7KQ7LQ7MQ7PQ7QQ!#Aw<Q7VQ7\Q7^Q7`Q7bQ7dQ7fQ7gQ7iQ7jQ!#>;%oQ7qQ7rQ7tQ7uQ7vQ7wQ7xQ7yQ7zQ!#;O%}Q80Q81Q83Q84Q85Q86Q87Q88Q89Q!#8c$8<Q8>Q8?Q8AQ8BQ8CQ8DQ8EQ8FQ8GQ!#5wv|O1S8O!#5w1!sM12A!sE$!#62[O!#5U&f0!#VT$!#694`!#697_!sb-!s6%!se-e!sW$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!t}%`!s+$a!s+$b!s+$c!s+$d!s+$!sz%!%&R$!%&d$!%lO$i!s+$j!s+$k!s+$l!s+$!#4X/!s+$n!s+$o!s+$!%nR$q!s+$!%l-$s!s+$!%n[$u!s+$v!s+$!#38Kw!vl/w!v,/!#3?/x!s@,Q!#3?'zf0Q6p!#3?'A!sO%8OO2S8P!#3?,yQ8P!#[:$!#3?-y!#3?%Q!#3?%R!#3?/Q!#3?-S!#3?AR!sY&!#3?gQ!tK$!#3?$Q!#3?;XO4Q8S!#3?/Z!#3?4]!#3?~!#3?~!#3?~!#3?:!&4y'\O1S8!#hh$8UO1S8V!#3T@P!#3T`V!#3T-P!#3T7b!#3T7a!sb-!s6%!se-!#3T~!#3T~!#3T_y!vl/y!v,/!#3T/z!s@,Q!#3T'|f0Q6z!#3T'<!sO%8VO2S8W!#3T,{Q8W!#c@$!#3T-{!#3T%X!#3T%!%]p/8X!#3T-!%]pA8Y!sY&!#3TgX!tK$!#3T$X!#3T;ZO4Q8!%]j0\!#3T4_!#3T~!#3T~!#3T~!#3TC!&RK+8[!#3N?1zO2O3S8\!#3Q\[!#3Q,1z!#3Q7d!#3Q7c!sb-!s6%!se-!#3Q~!#3Q~!#3Q_{!vl/{!v,/!#3Q/|!s@,Q!#3Q'~f0Q75!#3Q'7!sO%8[O2S8]!#3Q,}Q8]!#k$%\g01^:S8^g03a:S8_f{fzfyO3S8`Q8^!#l|$p+01@f~Q6ef}!#m#&!%%J$!#lg'!sI&f0O3Q6j!%~:$O2i2x1i!t\$xg004XS8aQ6df~f}Q6ef|!#bq$8bQ6fQ8`!sv&S8c!#mb%~f}Q8`O3S8dQ6jQ8`O1S8eO2Q8a!$,x%~Q1S!ta&S8fQ5Gf|O5Q1A!sE2TO2S8gQ44g00_9S8hO5S8i!sN4!#Oa$j!$RN&S8k!sI42>O2S8lQ44fzO5S8m!sH5AO2S8n!sk,o!t65OO2S8pQ44Q!%iP&5S8q!sq5EO2S8rQ44Q2IO5S8s!uQ5GQ1tO1S8t!%0c+S8u!sN5dO2S8v!sI,w!t<5MO2S8x!sI,y!sI5NO2S8zQ44fyO5S8{!sH5PO2S8|!ut,}!ut5VO2S8~!sI+90!sl5QO2S91!sI,2!uo8!&Om-eO1O1S9!$0o$1S9!%3k,S9!y%6kO2S96!sI,7!tS5TO2S98!tS,9!sl5n!%NN+S9:!ts8~O1S9;!sN/<!uC>IQ1{!#7^'9=!s]/>!s]5oO2S9?!u;$S!u'&UO2S9@Q7YQ3!$$S$S9AO2S9BO5S9C!u[5VO2S9DQ5GQ!sI%E!t45r!tT/F!u3Ap!u3,G!s]/H!s]:2OO1S9IO1S9J!sV/K!t5A]!t5,L!s]/M!s]:8U!sS%N!sS/O!t2@!#HW$!s]%P!s]/Q!s]5wO2S9R!vc,S!sI5zO2S9T!sl$G!~Q'9U!sN48[O2S9V!~y19W!w~51!ta/X!sF5@O2S9Y!#4V&9Z!sH55O2S9[!~&'9\Q38O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9!|m$lO2S9mO2S9nO2S9!zl$pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9!vl$xO2S9yO2S9!vX${O2S9|O!%;>&!%<c+!#9n$0Q5Gf}!$My&g03bGS9}!ud$f}!&^U%|O2S9~fqO5!v#'f}Q5Gg03c[S:0Q19Q9~O2!%$0'!s9%!sb%}O!$O;-p+01A!tG$!%A31f}g03dES:1f}!#Ht/!$UV$S:2!#Ht$:3!#Ht-:2!#Ht,:4!#Ht@:3!sY&!#Htf:2!tK$t!ue$2!#Ht;]O4S:5Q:4!#Hw/_O4S:6!#Hz2bO4S:7!#H}~!#H}~!#H}e!$qQPs!#IVANQ4s!%2G,7S:8!$L7':8!$SCGAQ3t!$Qu$2!&r:%AQ1DQ1Ef1!s8&S:9!#sT$!#H~-fp+01\!$X|&Q!#ug&p+01eO2Q1E!s0$!sh&ei2y3H2!#mJ$y!s+$!#I,~!#I,P!#I#wO2!%3F&!#GC&!#40$f!%3@/Q8fg03eQS::f}O1O6Q8aQ8iQ9|g03f2S:;!#78$8gQ2=fN!#4I+Q8gQ44!#42&=O2S:<!#4H+<!#490!#MR%@!#3k%=!%g~22<Q:1Q2<!|q0!$ye3!%nQ$!{/+!&,PXQ3R!#]4&<O2S:>!$we&:?!saA:>!{P2!{@;Q1AQ7RQ1EQ2!$7i$O2!w:&9i2z6__sat!s6%zi2{!s6%!#Q0${!wz2Q:2Q44Q2<O5g03gFS:@!vm%:=Q2<Q8hf0!$7?&ZQ8hQ6VO2O2!$Rf+!xO%aQ8kQ9{Q!x9+jQ6Xf6!x9/j!x9,6XO2S:A!x9,A!x9:8JO2S:B!x936WQ:1Q6W!#6D0!#6>3!#62E!&6M4h^S:C!%t|%52Q4~O3!%u5,jQ!&5z$l!#3J$!%u7':DQ!%AyM!$bZVr!y0$S!s2$TQ11Q17!tH%E!ys+F!%#Q_!%4k%5!#XI&4xO7O8S:G!%CAC!s=8g03iJ!tTU:E!&$p06S:H!$e4H:>!#Zz'g03inS:I!sw&3NO3!%<_$:J!$eG,!uLWQ:?!s_D!w'E!wz+!sr,sO8S:KO!#:v0!%FQJ!s+$!&7P,!$11,f2!&%_$!$/O%:LQ7Wg01<L!s7'M!#Yk%2!$CV$YQ6V!sZ'S:N!$00&Q!$>0,f!$ZG+:!$>q%!t=,!s]$P!$`D$!#<F&Q!#<F'!$^50!&8^27_Q7[Q6Wf5f6f9!%OB&Q1AQ7SQ1EQ6W!#<W&!s@$!#]=F!%S_${i2|!#5Z$!#=_$|i2}!s6%!#=B$}i2~!s6%!$'d$~!#5z21Sf~!$&;$44Q6WO5Q!#5|'B!$=`$!#5|'8=O2S:R!#5w5mQ9z!#5w+l!#G{%zO2S:Sfo!#6%-l!#6%+:SO2S:T!#H^7{!v}%UQ!#6;82>O2S:V!#6;1f{Q:1f{Q!#FI$!#F9$!#F%~!#F%~!#F%~!#F%_!#7M-L!#7M$W!#7M'X!~V-!#F<DS:!&=m$!#F?+1NO2S:ZO2Q!#F00S:[!#h3%p+01b!#F37cO2S:\!#F6%c!|]0!#F/~!#F/~!#F/QS:]!~:62>!~:$f{!~9/Vf|f|!#A5,f|!#A4%S:^!~>6oQ9y!~>,nQ2DfG!~4/n!#FJ,DO2S:_!~4,_!}z;AO2S:`!#FJ3CQ:1Q2C!#FJ~!#FJ4CO2S:a!{-+b!#<~Aa!#FJNEQ1EQ2C!#FJ1!s+$!#7j%!#7:72A!#7:$2C!x#/`Q2C!#7:$!#7/7qQ9x!wo,pQ6nf4!wo/p!#F$,nO2S:c!wo,c!wo:8OO2S:d!#F$3mQ:1Q6m!#6I5!#F$/!#5AD!#F$1!#Ej+52!#Es&~g03jQS:!&UQ%k:S:f!sW$!'AvW2H!#a1&!s$@2Q4jO3O3!&=K4:g!#G:M!#E=ZQ!#DMKaQ4vQ!#D/eb!#7c+!#C6j:LQ!#Bf+CQ!#BU-EQ!#BB'!#A~K82Q7~Q6mf5f6f;!#A~/FQ1EQ6m!#A~Z!s+$|!s+$}!s+$!#A`9O!#A`%m!}L/dQ6m!#fN&!#Pc-!s9&!#6Z'h!}i6sQ9w!}i,rQ2Jfl!}i/r!#6Z,JO2S:i!}i,i!}i:2EO2S:j!#6Z3IQ:1Q2I!#6Z~!#6Z4IO2S:k!#6Z'l!{3Bk!#6ZM1!$`F$!t0$mQ1EQ2I!#6eSE!#6e%I!x?/j!sp$I!x:/2I!#Uw<uQ9vfUQ8t!vlD!vUAY!vU,8tO2S:n!$'4A!ux$T!sS$!uh'!tQbL!wK$n!%H{+P!tQGS!ur$TO2Q2!wC-!~b$!%=b&~!uI&o!%6,/:o!%Gy+w!%6,-:=!#ji%p!#ji/=!#ji-q!#jiAp!so'!#jif=!tK$!#ji$=!#ji;^O4S:rQ:q!#ji/`O4S:s!#ji2cO4S:t!#Kf~!#Kf~!#KfE!#=o,!zR2!#;|D!#3}W!$4f&:nO3S:u!#[<0!sa@55!%7d+:u!%J\:q!tyu!$6a%_O2!|~%!t~V!sl,dO2!u-/!t~~j!t~hk!t~0S:v!u%~1nO2S:wO3S:x!u/0S:y!u2Wo!u22z!u2~1rO2S:{O3S:|!u22}!u2Ww!u22~!u2~1xO2S;0O3S;1!yGT8\!tt,;2!#f7$!s$'!#EfW!#:,'0!#:,$;3f1!#:,$1Q1SQ;3!%T7,!'mz,1!}X$f!s=$!%Bn$f1Q!'r/71!|&$!sP3!'qE%S;4!sS3n!sS5!'pg%S;5!sS3r!sS5!'ox%S;6!sS3x!sS5!'o;%S;7f3!s1%O!%Dc<Jf!#d''Sp+01!&<&$fY!sy%Y!s<,!sm&S;8fY!s9$fX!%E<&!tb/p+01g!vf%X!sj%X!s<,!vi6!s@&j!sV8k!sV<n!sV8o!sV<r!sV8w!sV<!{5$9!sY6!'s82!s=%!vR$!sS4!'r14S;:!$FM~!$FM~!$FMU!%Jf38aQ8wQ9uQ!$1L%Q8vQ2Kfk!#Lx-vQ5G!#Lx&KO2S;;!#Lx';;Q1!#{x8d!&KH6Q:1Q1!#\Q~!#\Q/!#rP&S;<!sVD!#Lj-S;=!#\IA@Q35O2S;>!#L]8S;?!#L`5!v1&Q1!&4v3!wL$yQ9t!wL,xQ2Kfj!wL/xQ5GQ!wAG2M!wA8!tb8!sR&!tb;{Q9s!#S&+z!#m;%yO2S;@fh!tl/z!#S4+;@O2S;!#|y,T!tw;NO2S;!#|y2fzQ:1fz!#md~!#md~!#mdU:YQ!#k-&cp+01a!#k-7bO2S;C!#k-%b!#k-~!#k-~!#k-_;D!{%7!$Dj$fz!#VF,;Bf{f{!#k--{!#[R&;E!#VF5}Q9r!{N,|Q2Kf@!{D/|Q44!}2IPO2S;F!&sG4!}5:!$F?,!u3,FQ1!#h:=90Q9q!t{,~Q6xf2!t{/~!#h:,xO2S;G!u-,G!u-:8VO2S;H!#h:3wQ:1Q6w!|}'!#h:9!#QIO!#fB~!#fBT3r!#fBh;<!#fB~?Q1!#fB0@!#fBV@Q8=Q6w!#fB5BQ1EQ6w!#fB~f~!$kQ$44Q6w!{T/H!%5w$!{T;2Q9p!{T+91Q2Kff!{T-!$W3$!}QHQO2S;I!}QLQ!}Q7I!}QA5Q9ofUQ94!#bnl94O2S;J!#aCFT!sS$!#bnn;J!#bnS94!#bnC!uI%!&}40;K!#bn0!#`Z$!#`J$!#`:~!#`:~!#`:J!#`=~!#`=?;JO3S;L!#\=Y;L!#`=Qx!s@;!#\n<!#Z|<!#Y2<;2Q56!#WV+S;M!#6}Ni304__p2pB0130!wd1!#Wj+!{%%N!#Wj0N!#Wj-f3Q1[Q!#Vv$!#VO$!#V$$;7f4!#Q4-O!#7X:pB1130f0Q;8!#Ue11_!#Ue6!#Ty&S;P!#Ue+5S;Q!}:&!#RF~!#RF~!#RFk97Q9n!#Mx'96Q2Kfe!#9A-6!#MxJ1k!#MxL!sR&!#Mx999Q9m!#:}+8Q2Kfd!tb/8!#:}KTO2S;R!#:}KT!#:}6R!#:}@:Q9lfVQ1n!#:}f:w!#:rH!+R8$!s9$!#vbhw!&U86!#:r?1n!$wv$!#:r=1nO2S;S!#:r0S!$xo$!#:r~!#:r~!#:r~!#:rU!#mEN:x!&Qh9!#8[P!#8S@!xb%T!#8S0T!xb+Q!#8&BQ!#7B~!#7B~!#7Bu<Q9kfVQ9;!#G`m;O2S;U!#G`I;!#G`qU!#3lS9;!#3lC!uI%V!#3l0V!#3l~!#3l~!#3l~!#3l[!#G`IUO3S;W!#G`ZW!#4L~!#4L%!yB%X!#4L0X!#4L~!#4L~!#4L~!#4LD>Q9jfVQ9=!#4Lm=O2S;Y!#4LI=!#4LqY!#4LT=!#4LD!uI$Z!#4L0Z!#4L~!#4L~!#4L~!#4L~3NQ;YO3S;[!#4LZ[!#4L~!#4L&!yB$\!#4L0\!#4L~!#4L~!#4L~!#4LDCQ9i!%Dr&CQ!#P,-!#Q:&oO2S;]!%9F+~!%9F$;^f0O2S;_!#P?&!sl&9@!sl2!sb$!#Pf+!#SK+!&5F&9@O2S;`fc!#Qr-?!#~v+;`O2S;aO!$gZ5Q;^!#W]$bQ!#St9o!#St4;^Q:1!s+$!$gZ~!$gZ~!$gZ~!$gZ+!'9z-!sH:!'vK+!$&I]!$910!ys%cO3S;d!#4,G;d!$PK1O!%/iG3`Q1D!#{k'Q1Sf2!tJ&!%/0$Q;!%/-&!#p'4!#|^$gp+01]p+01^O!$q/$9!sv/p+01f!sy&f!sy&f!#|i~!#|i~!#|i`g!#\30!#3T$;^!#]k31SQ9@!%Ew$;hQ::Q9@O1S;iO6Q9Ag03kcQ3uO1S;j!%0C$9EQ9h!#4l?2VO2S;k!t>$!#4XDk!#4X9DQ;`fb!#4M-D!sx$!#4B+!#4/;2V!#4/7!v14k!v1:;hQ!uv&Q!ul+FQ9gfVQ1r!#_1g{!#_1Ir!#_1q{!#_1Tr!#_1DrO2S;l!#Du0l!#_1~!#_1~!#_1~!#_1\!$KDM:|!#_1~!#_1&!xb$m!#D=0m!#D=~!#D=~!#D=~!#D=DHQ9ffVQ9G!#QcmGO2S;!$c[I9G!#Qcqn!#QcTG!#QcD!uI$!$c[0;o!#Qc~!#Qc~!#Qc~!#Qc~3NQ;nO3S;p!#QcZp!#Qc~!#Qc&!yB$q!#4L0q!#4L~!#4L~!#4L~!#4LDKQ9efVQ9J!#4LmJO2S;r!#4LIJ!#4Lqr!#4LTJ!#4LD!uI$s!#4L0s!#4L~!#4L~!#4L~!#4L~3NQ;rO3S;t!#4LZt!#4L~!#4L&!yB$u!#4L0u!#4L~!#4L~!#4L~!#4LDMQ9dfVQ9L!#4LmLO2S;v!#4LIL!#4Lqv!#4LTL!#4LD!uI$w!#4L0w!#4L~!#4L~!#4L~!#4L~3NQ;vO3S;x!#4LZ!$/K~!$/K&!yB%y!#4L0y!#4L~!#4L~!#4L~!#4LDOQ9cfVQ9N!#4LmNO2S;z!#4LIN!#4Lqz!#4LTN!#4LD!uI${!#4L0{!#4L~!#4L~!#4L~!#4L~3NQ;zO3S;|!#4LZ!#\f~!#\f&!yB%}!#4L0}!#4L~!#4L~!#4L~!#4LDQQ9bfVQ9P!#4LmPO2S;~!#4LIP!#4Lq~!#4LTP!#4LDPO2S<0!#4L/<0!#4L~!#4L~!#4L~!#4L~3NQ;~O3S<1!#4LY<1!#4L~!#4L&!yB$2!#4L/<2!#4L~!#4L~!#4L~!#4LDSQ9a!$/K@wO2S<3!#y]H!sN$!#y]6RQ;`fa!#y]-R!#y]J1w!#y]G!tq&!#y]HUQ9`!$[e+TQ2Xf9!tk/T!%Vc,XO2S<4!tv+<4!tv;zO2S<5!%Vc3WQ:1Q2W!%Vc~!%Vc4WO2S<6!}=&S<!}xB<6!$,>1!#7v<AQ7NQ1EQ2W!%VXR1z!%VX%!%vS-<5Q2W!&Ci&!%V]-!s9&!%Vb;9WQ9_!x1,VQ73f0!x1/V!x1,73O2S<8!x1,8!x1:8[O2S<9!x1372Q:1Q72!#9M5!xC/!#8oE!#4}+!&+uO!$}E~!xo+!$}Ef<!%uF,!%dawW!$}E/N!$}EU7sQ7pQ72!&#a5OQ1EQ72!$}E~f~!&]E$44Q72!{n/9Q72!%da,!%dI69XQ9^fVQ21!#Dxg[!#DmH21!#Dmp3[!#DmS21!#DmC21O2S<:!#Dm0:!#Dm~!#Dm~!#DmdQ!#Dj~!#Dj;3[O3S<;!#Dj/S<<!#DmM;!#Dm9!${B~!${BH!v7:!uTJQ!uI+O!%T`l!{[%=!#G-0=!#G-+!${t>!sn,1!~A%!sW$Ef2Q5?!se%!s$'!#6J=!${Y-!%R@&!#Gy~!#Gy~!#GylZQ9]!#@$+YQ:Sfn!#@$-YQ44Q!&7O-!&7=;@O2S<>!&7=5!&-W7@!&-W4<>!&-W%!&-E69\Q38!tw,[Q;@fi!tw/[Q44Q!%JPG5O2S<?!%JP4!%DH85!%DH4<?!%DH%!%D637kO4!s$e!&pT&8bQ6fg03lDS<@Q8hQ1CfzQ1C!%z9'2!%9A%Q1Cfy!s1+g00]eQ!#M:%CO3S<AQ3XQ1@O1!sJ+!sP+aRS<BQ1CO1Q!s-'!sJ1!sP'3meS<C!s}%!'ZC$Q9N!&'J&vO1O1S<DO3S<EQ!sM2!&l<2IQ1b!&'2-S<!-?7$2Q9I!s6%GO3S<Hg03oB!spCh!sp1I!&gq0!s/'!&mQ&!sO,JO3S<K!#I0'!vp'1C!&uy%VS<LQ!&tb$eQ8ceQ8aQ8dQ8eQ8ag040_!&to+<MQ1Ag041m!s:-Ng043;!s7-OO!&wr$!&;7+<DO2S<PO2S<Q!#R48BQ!&|&'AQ1xO2Q7YQ1Hf2O2S<RO2S<S!+d8/!#>t~!#>t~!#>tTQ!#>qD!#>CH!#a\$0Q!&Ml$3T!&Mg$<T!&2X$!'&3&;1Q<!++B+!#;PF!to&!'%~,1SQ1x!x/&1O2S<UO2S<!'6f-!xP$<UO!+ce1f0!#:W%O2S<W!t9$!'&F0g!t&0XO2S<X!#<B$SQ;9Q!s3$!'&N~!'&N~!'&N_!#7n$<!':-/@!w,,S<YO!+=5+!#8t&Q1xQ!|k%ZO!&m,0C!+=E2S<[fWQ<Z!&l}-!sm&TO2S<\!&%=$<]!&%=-<\!&%=,<^!&%=@<]!sY&!&%=f<\!tK$tQ1?Q<\!&%=;_O4S<_Q<^!&%=/aO4S<`!&%=2dO4S<a!#Ke~!#Ke~!#KeMUQ3AQ:CQ4j!&^u0m!&^u6<b!#4@'!&NQ^!,^P93O6S<cO7S<d!#Y#H!#SJ%!#5A33NO3S<eO3S<f!#YC,!#53C!#IW'AQ3t!#4z$g!#T/%<V!#HR5Jf0Q1EfZQ<DO2fZfY!$e=+!$]%$!#4l,YO2S<hO2S<i!#W|&!#4b~!#4b~!#4bP!}$%!|p%!|`~!|`~!|`Q!|2g<c!{_B!&W]$O!t>$DO2S<j!#T\4!#>gE<f!+LJ4!|8Rf1Q<P!#8R+V!+Kj%2!|=;BQ1CfZ!|='S<!zQ%9!sf'i!sf,!|3~!|3~!|3Y1!#VQ+!#GF+!#3A&3O2S<lO2O2S<m!#_C0m!+NV+z!+NV0p+01!+Y]$S<n!#=E%o!#=E/n!#=E-p!#=EAo!sY&!#=Egn!tK$!#=E$n!#=E;aO4S<qQ<p!#=E/cO4S<r!#=E2fO4S<s!$#s~!$#s~!$#sS!,kN4hQ1?Q5FO2S<t!s:&:e!s+$!&VQ$HO2S<u!sN'DO2S<vO3S<w!&Ue%!,wf=5EO2S<x!s|0!sq+44!'M|$!sk=!t^+<wQ4i!sMIm!sMH52!&Wm5!s$'S<y!#MT+4!#eG~!#?g54tO3S<z!tV%{!$'LZ{!+Tz9!u:orQ3R!,zc+S<|!sVA4tQ4sQ!#9d6!#f2956!#gB~!#gB0!#E+86O!%cv-<}!#uXO!,zr%p!$/05!#g'/<ZO2S<~!#g'0!+X&0!&vd&<D!#g=&!&;P02!&8d$3!sh%3!s9&!/-q62!%[=$!sP2o!sP9r!sP5w!sP9x!sP5!&8L%f6O!#hW'S=!#x+@!,|n%p!%ew&!#:u-k!&<[7k!&9/'!sS2!%fI6k!%fI'f\!#V<$kfXf[O7S=!'Y`&!&:|1j!&=47j!&=4;j!&=47j!&=4;j!&=47j!&=4;j!&=47j!&=4;j!w`%!sV5!&=16j!&=17j!&=16=2!#m9~!#m9~!#m9f<S!+`k+g00j?S=3Q1?Q<Ef1O3S=4g044JS=5Q9NQ<D!s;%6!#jf-AQ<YQ42Q!s^$g02S>S=7Q!#iF'|Q!#iF9{!#hM+!#i6;Q!#i1FQ<EQ<HQ!#fk8}f|f{OVS=8O1!u3%9O5e!u4:Q=7Q8_!sZ&3S=:!sZ%O5ei312HipB013!+];$xQ<MeQ8aQ<NQ<!&Ly$!#fw,GO2S=;O2S=<!#fwF!/$c7a!#iH1==O2!#]N$=>!#g;~!#g;~!#g;~!#g;S!#PE$==O2S=?Q!#g82!sS+=?O3!#gCg==!#bs$=@O!#g9+!xD%!#g93Q!#g-<==Q!#f|+!s>'!sm%!#g-~!#g-~!#g-i!vw,!s6&!vz'S=A!#g-6==!|^&BO2Q<[fWQ=B!#ZE~!#ZE~!#ZE~!#ZE+!#boV=?Q<eO3S=C!#YOV!#bW'=@!#bW?G!#bW:==Q<hO2S=D!#bM~!#bM~!#bM~!#bM~!#bM~!#bM~!#bMIGO2S=E!#bMW=C!#bMf=;O!#]Z&=@!#bM>Q!#b;1=D!#b;~!#b;~!#b;t==Q!#b1%=!,K$0=F!#b10!#_h$!#_X$!#_H~!#_H~!#_HW!#\-~!#\-6=?Q!#[x%=G!#[xY=G!#[xg!#[KH!~b7!#YTy=BO2S=H!#YT/=H!#YT8G!s8$!#WKNQ!#V8'!#Rq~!#Rq~!#Rqh=>!#Rq+!#O~%<H!#PJ$IQ=5Q<FQ<G!s6%J!#Rg0=A!#Rg-TWS=KQ!#Q/+L!#Q/1!sT-Q=KQ!#P|,!#Pv0N!$=B$!#Pm,JO2S=MO2S=N!#PmE2U!$8f$3uf2O2S=OO2S=P!$@m/!$8f~!$8f~!$8f~!$8fGc!#ib%5>!$8f$=Q!$8f1dQ!s9$!#PIa2U!x/&1O2S=RO2S=S!#PS,!xP$=R!#PSM!sw+XO2S=T!#P]2!sw%T!#P]~!#P]~!#P]iS!#P]0!w++S=U!#P]62UQ!|j%VO!$8e54!$8e,fYQ=V!#Px~!#Px~!#Px~!#Px`!}D/3N!#?%$W!#Q'`S!#Q'?J!#Q':!|m+Y!#E1$X!#Q2~!#Q2~!#Q2~!#Q2~!#Q2~!#Q2~!#Q2IJO2S=Y!#Q2XW!$i$4!#Q2UM!#Q2+S!$iF+!#Q2EX!sT,!#Q2~!#Q2~!#Q2j!#3+'!'6m%S=!&:u0=!&:u,!#Q9~!#Q9~!#Q9g!$-z:!$1P-!yl$<vO3S=[!$0U5!+$j'<x!sD$!$Hs/<v!$Hs,!t::=[!$1+G=[!$1+G=[!$1+@!$1%~!$1%5!#<#,4t!$2V%=\!#T+Z\!$o]9!#T+wY!#T+~!#T+0VO2S=]!#T+0]!$n_,!#T+,J!#T+~!#T+~!#T+~!#T+HP!#T+4K!#SG$^g045\Q<IQ<J!s8%_!#T-1UQ44!#T-'V0S=`!#T-,a!#T-2!sT,Q=`!#T-<OeO4!$os$!x{%2<!+:=$=b!s4&1G!$h;&!#}Y0!03L5=cO2S=d!yD%!su$g046nQ1NO1S=e!&5%$=fQ3=O2S=g!sL+Q=efzO2S=hQ1Efz!'{R$=iO2S=jQ1AQ!sQ1!+Od'2S=kQ1E!$%G+!s]$lO2S=m!sW&!'dI'6!{E$nO2S=oQ1AQ;>!s+,!{l&CfyO2S=pQ1Efy!sW&qO2S=r!sK&7@Q7IO2S=s!tc$!s+-!sn%!s>5!s+%!sa%!,I@$!#@k$tO2S=u!sH$u!s`?!sl6B!sl,vO2S=wQ!v9/!+SG&2S=x!t@$G!v9/!uV$z!sy$m!t#-?Q<Q!si&1CQ=4!~`$Q=4!,g\&>O2S={O!#A80xS=|!sd&=<!sd-I!sd&IQ!sY7}!sY'N!sY-^!sY&^!%8P%!sY1~!sY&!#[i+g01XJS>!#Es$A!#?D%>1!sx-!|g%A!|$$>2!t,%>2Q1GQ2GO1S>3!t54>!,i0$!/yi$5O2S>5!s4&!0=v%CO2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>=O2S>>O2S>?O2S>@O2S>AO2S>BO2S>!sl$DO2S>EO2S>FO2S>GO2S>HO2S>IO2S>JO2S>KO2S>LO2S>MO2S>NO2S>OO2S>PO2S>QO2S>RO2S>SO2S>TO2S>UO2S>VO2S>WO2S>XQ8aQ=bQ=d!%2#`:>Q3RQ!+F&'!%1t;=b!%3?h!t>%!$-;%cO2!tFDd!tF'!#4s$=gQ>W!s/$fQ3=!#D5/!tf_g047!tn%!v|$!#TE$!%|]C=f!%Ah6!tcl!'MK%!+3K'!tV<3=!%C@74S>Z!vI$jQ>V!s/$hQ=!-k4,8!/qe%>[!$Uh-8!/qe->\!$Uh@>[!so'!+|#fg!tK$!+<?$g!$Uh;\O4S>]Q>\!$Uh/^O4S>^!$Uh2aO4S>_!#K3W!x3-!%DH/!$l/~!$l/\!y}2!#]9l!{r&N!#\x\=ef1!#\w;p!+{?$NO2p!'NZ+!#]$,=ep!'NW$!#Su~!#Su~!#SuV!{D%!{4%!z|~!z|~!z|~!z|$!#\u<:XO7S>`!{C+:X!#[fT:ZO2S>aQ1O!zt8:\!zj7!'V3%1NO2S>b!#Ls~!#Ls~!#LsV!#=/'UQ!#9g%mQ>T!s/$kQ=l!#;Vl>!%jV,!#JC+>c!#=>Ck!#=>~?Q>c!#=>H=l!#=>:d!vL$oQ>SQ8aQ:mQ=!'8OD:l!t7<:m!#C4'!#3$-!#C@`k!u[$E!u[Dn!u[9Q8aQ;>Q>RQ8a!'f]$!t^D;<!t4<7@!t4'S>e!#59/!s{D=!#A~<5!wf;f!u4'QQ!s2%=rQ>P!s/$pQ=q!#7Xf!%+_~!%+_t!#?V_s!#?+SD!#7/7>bp+01!s'$`!#tu/C!#7B$!#>s~!#>s~!#>s~!#>s>!zA~!zA~!zAL!#>T,!#t[E!#5@'!zkP>a!#e4$6!%2H:;C!zr7E!zo$!s\$!#>x~!#>x~!#>x\sQ>O!#8c%7IQ>e!#:RO:F!#8r<I!#7u:g!tF'NQ!s2,M!s2&;>Q>L!#85&sQ>K!sJ-J!s2-I!s2-H!s2'uQ>G!uB&=tQ>e!#UWf=!'4qC=t!#Xt+S>h!tX'FQ!s2&sQ>E!t|-D!s2-C!s2-B!s2-A!s2-@!s2'wQ>?!uT'v!uTg3R!uTGv!#[J1zQ>>!s/$xQ=y!#E5x!#e?+>i!tnDx!#E5~?Q>i!#E5Iy!#BX<=mQ>=Q!#E>%sQ><!xA'|Q>;Q!#gI$!$B'-!$BO,!#ff&012CS>j!-4=&>O2!-4:,>!#e[$1C!sU$S>k!#sB-!-470>!-472!0^3/={!#67/!'lUD!#Oq9!+,gI!+kz-6!-N{%!#w7&!w,:!#ko$>k!%{v8S>lQ=4Q=6O6!#q?/8aQ=}Q>:Q!#jo$!w2+>jQ>lQ=IQ=J!sX6~Q>9!sX$N!wd;!#jq&012C!#67O!vV=:F!y{?s!{S8=^Q=_!u75>4Q>8!{&$!%qj~!%qj~!%qj]!wG3!0,r51Q3C!0:UO!$#V`!0+2,!$#V+c!%LDT!$1[%CO2O2f!#`i9!#qc3YO3S>m!#qc%mQ!#q[$fYfX!'2u4!sZ+XO3S>n!sZ&n!sZ&!#AX~!#AX~!#AXU!|^45Q>7!#?:f!&2z%5!#q8D>!#Rs'!0o^&C!#8H$7@Q>7!#85;!0if$!#85;>6!#85Q!#7sMg047n!$Q,CQ>7!#;u8!s$eQ!#}I'8hQ8h!#pi$8hg01:@S>oO2O2Q>XO2e!sO/g02;@Q<LO1S>!-A#%>pQ!sT&!sN+=eg048L!sN&q!|$&qQ1N!sN51j<!sN&r!sN&r!sN849e!sN&s!sN&s!sN9;B!sN&t!sN&t!sN41Cg04<\!sN&u!sN&u!#:E%!sN1272!sN&v!sN&v!&0~%!sv2>5!sN&w!sN&w!sN81OQ!sN&x!sN&x!tF81S^!sN&y!sN&y!sN9RD!sN&z!sN&z!sN9U8!sN&{!sN&{!sN84?O!sN&|!sN&|!uf9@h!sN&}!sN&}!v^9<Y!sN&!-Do%>~!sN9!tF'?!$B>$Q?0!sN9E4!sN&!$83$Q?1!sN,g006OS?2p-0g04BA!sP$Q=N!~P$8i323ofsn01!-hz$31013!s0$Q1AQ!s\'C]!s\1!sU:!t`-Gj!t`&!%?9$Q?3!u09Jc!sN&!$-[%?4!sN9MX!sN&!1##%?5!sN9O!zX&?6!sN&6!sN9PK!sN&7!sN&7!sN9Q!|p&?8!sN&8!sN9Z=!sN&9O!~`$?9!$<<&!sN+!~8$Pk!sN&:!sv&:!}h9E:!sN&;!sN&;!}h82B!~8&?<!sN&<!tn/!$2_1!1F/$Q=9!$1y5!sV&!$2Q/L!sV&L!sV>!$2N-a!sV&!#X^$!sV8!#?l,>0!0Um$Y]S?=!%<$+{Q!%<$9z!s1+!%<$~|f{fzOV!,r%$!ve&!uT%3Q1?Q?=!$=1+?!#MR%?>Q!$4#4!s_$!~`$!1-r&>|!$3y%>}O2!s$ieQ8e!$=}$!-bH1!%~'$4g04FS!,u3&O6i336C7160bpB213!#CD$Ei344C7!#B9$34!s:'54C24!s:%5!s:'63C8!s9%!#<y$EpB0133i37!s}%a!s6$7!0v/$n21110!s#$12!s/&i385!sP$!sk$8!sk'!s2%0134i394C72!so%9!so'0!so6:3C72!sa$:!sm-:!s_$5i3;4C24!sm%;!t^?<3C2!uj$3<!sm-<!s_$6i3=3C8!sl%=!sl?>2C!uC$3>!sk->i3?2J!tr%?i3@2J!sJ%@i3A2J!tC%Ai3B3J!wB&Bi3C3J!w$&Ci3D3J!wH&Di3E3S8!vU%Ei3F2NB!s2$Fi3G2SZ!s2$Gi3H2L!sJ%Hi3I2B'!s2$Ii3J3LBD!s3$!$JN$8i3K4C!wN$013Ki3L4C!#JN%3Li3M4C!/{M%3Mi3N4C104!s4$Ni3O3C9!#P<$Oi3P3C8!sN%P!s+$:i3Q3C6!so%Qi3R3C6!s`%Ri3S3C5!s`%Si3T3C4!sM%Ti3U3C32!s3$U!s+$<i3V3C!tP&Vi3W3C1!s`%W!s+$>i3X2C!sE%Xi3Y3PVR!s3$Yi3Z2S!#HK$Zi3[2S!sK%[i3\2AG!s2$\i3]1B!s1$]i3^3IW!sb%^i3_4IWR!s4%_i3`2iw!s2$`i3a3iwr!s3$ai3b1b!s1$bi3c2pv!s2$ci3d1S!s1$di3e2m'!s2$ei3f2m!sU%fo").
Qed.

Section Init2P.
  Context {rc : runConstT}.

  (** a z_stream cell across a hook call: the z_stream is a client block, off the hook's statics *)
  (** r13: the z_stream lies in a heap block of LB ++ LBL, or in the caller's frame (at or above the entry sp): a
      client range / write / address goal for its cells, by the case at hand *)
  Ltac plcPi PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| lia]
    | left; cbn [fst snd]; simpl_sizes; lia ].
  Ltac zs_over_hookPi C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| plcPi PLC
                                                     | simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia].
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.

  Hypothesis ZFR : zfree_hook_raw.

  (** ZiStmtDP.inflateInit2_stmtP on ZiRepP.srep_inf, r12b's text: the z_stream lies in a block of LB ++ LBL *)
  Definition inflateInit2_stmtP2 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      -2^31 <= wb < 2^31 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                              /\ ZiRepP.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells'
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT2_) fc None m (seg_rom psegs)).

  (** init2_P2_refused:      split of the walk lemma init2_P2 (              for G10): the text of base l.528-847 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  (** init2_P2_refused2:      split of the walk lemma init2_P2 (              for G10): the text of base l.700-806 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_refused2 :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (NOK : ~ H_reset2U.ir2_ok wb)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : rw_cells psegs m3 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv3])
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ3 : rw_cells psegs m3 (pv + 80) [C8 z64])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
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
      (m7 : mem)
      (MI5 : mem_inv psegs m7)
      (FR5 : rw_cells psegs m7 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs m7 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF5 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ5 : rw_cells psegs m7 (pv + 80) [C8 z64])
      (MU5h : munch [(S + 8, S + 8 + 7168)] m3 m5)
      (WM5h : wmono psegs m3 m5)
      (LZ : length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12)] m5 m7)
      (WM6 : wmono psegs m5 m7)
      (Z56m : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegs m7 (S + 8) [C4 (Z_to_bv 64 16180)])
      (y11 : word)
      (y14 : word)
      (y15 : word)
      (y16 : word)
      (MU37 : munch [(pv + 56, pv + 64); (S, S + 7176)] m3 m7)
      (WM37 : wmono psegs m3 m7)
      (FR7 : rw_cells psegs m7 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ZZF7 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 z64])
      (MI7 : mem_inv psegs m7)
      (ST7 : stk psegs m7 lo (bv_unsigned sp + -32))
      (L1 : block)
      (EL1 : L1 = ((q1, A1, req_fa 1 7176) : block))
      (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL)) [(pv + 56, pv + 64); (S, S + 7176)])
      (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7)
      (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3])
      (AUX7 : rauxv_ok m7 ab)
      (pst8 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a0a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (m8 : mem)
      (HP8 : RHEAP pst8 (LB ++ LBL) m8)
      (SO8 : ps_so pst8 = ps_so pst3)
      (m9 : mem)
      (MI8 : mem_inv psegs m9)
      (AUX8 : rauxv_ok m8 ab)
      (RP8 : rpres (LB ++ LBL) (bv_unsigned sp - 32) (fun _ : Z => False) m7 m8)
      (NIN : ~ In q1 (map blk_id (LB ++ LBL)))
      (LBR : lb_remove q1 (L1 :: LB ++ LBL) = LB ++ LBL)
      (ERR8h : hide (rw_cells psegs m8 RERRNO [C4 errv3]))
      (MU9 : munch [(pv + 56, pv + 64)] m8 m9)
      (WM9 : wmono psegs m8 m9)
      (Z56c : rw_cells psegs m9 (pv + 56) [C8 z64])
      (ST8 : stk psegs m9 lo (bv_unsigned sp)),
    exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6a) TEmpty) (Some a5a) TEmpty) (Some t2a) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1a) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7a) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0a) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3a) (TNode TEmpty (Some t4a) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6a) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2a) (TNode TEmpty (Some t3a) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some s10) TEmpty)) (Some t1a) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some t5a) TEmpty))))) FR' (ret_pc ra) fc' None m9 (seg_rom psegs) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR)))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1)) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1)))) /\ d_alloc_n d <= d_alloc_n (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1))) <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1)))) /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP pst8 (LB ++ NL ++ LBL) m' /\ ps_so pst8 = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1))) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR) < 2147483648 /\ zr_rc (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR) <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR))) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)].
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 OPQ3 LBODY PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m7 MI5 FR5 ST5 ZZA5 ZZF5 OPQ5 MU5h WM5h LZ MU6 WM6 Z56m C0 CM y11 y14 y15 y16 MU37 WM37 FR7 ZZF7 OPQ7 MI7 ST7 L1 EL1 WK37 HP7 ERR7 AUX7 pst8 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m8 HP8 SO8 m9 MI8 AUX8 RP8 NIN LBR ERR8h MU9 WM9 Z56c ST8.
        (* ---- the post: Z_STREAM_ERROR, the grant freed again, the z_stream fresh ---- *)
        (* a z_stream cell to the end, from wherever its last fact lives (m3, m0 or m): across the three steps (MU37),
           the zfree hook (RP8; the z_stream's block), then the epilogue's store (MU9). Patterns cannot name the local
           memories, so the memory is matched as ?mm and compared by constr_eq. *)
        Ltac zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB :=
          match goal with K : rw_cells psegs ?mm ?A ?cs |- rw_cells psegs _ ?A ?cs =>
            let Ca := fresh "Ca" in let Cb := fresh "Cb" in let Cc := fresh "Cc" in let Cd := fresh "Cd" in
            first
              [ constr_eq mm m3;
                assert (Cc : rw_cells psegs m7 A cs) by tr37b K MU37 WM37 ARB;
                assert (Cd : rw_cells psegs m8 A cs)
                  by (eapply rpres_rw_cells; [exact RP8| exact Cc| plcPi PLC| intros a Ha []]);
                eapply rw_cells_transport; [exact Cd| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]
              | constr_eq mm m0;
                assert (Cb : rw_cells psegs m3 A cs) by zs_over_hookPi K RP3 PLC;
                assert (Cc : rw_cells psegs m7 A cs) by tr37b Cb MU37 WM37 ARB;
                assert (Cd : rw_cells psegs m8 A cs)
                  by (eapply rpres_rw_cells; [exact RP8| exact Cc| plcPi PLC| intros a Ha []]);
                eapply rw_cells_transport; [exact Cd| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]
              | constr_eq mm m;
                assert (Ca : rw_cells psegs m0 A cs) by zs_to_m0 K MU WM;
                assert (Cb : rw_cells psegs m3 A cs) by zs_over_hookPi Ca RP3 PLC;
                assert (Cc : rw_cells psegs m7 A cs) by tr37b Cb MU37 WM37 ARB;
                assert (Cd : rw_cells psegs m8 A cs)
                  by (eapply rpres_rw_cells; [exact RP8| exact Cc| plcPi PLC| intros a Ha []]);
                eapply rw_cells_transport; [exact Cd| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia] ]
          end.
        clear Z56m ZZA3 ZZF3.
        assert (FRESH1 : rw_cells psegs m9 pv fresh_zstream_cells').
        { unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK''.
          apply fresh_join.
          (*     speed: fresh_join's 17 premises one sentence each (independent goals, no evars; was one `all:` sentence) *)
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ]. }
        assert (MSG1 : rw_cells psegs m9 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB.
        (* the client addresses the run keeps: off the z_stream, the grant's block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ziiX pv a ->
                        ~ (pv <= a < pv + 112) /\ ~ (A1 <= a < A1 + 7208) /\ ~ (bv_unsigned sp - 64 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 (req_fa 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            unfold req_fa, ZRepP.HOOK_HDR in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3 ES. repeat split; try exact I; lia. }
        unfold hide in ERR8h.
        do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
        split; [reflexivity|]. split; [exact FRM3|].
        split; [clear; destruct d; cbn; rewrite ?N.eqb_refl; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
        split; [intros b []|]. split; [constructor|].
        split; [exact I|].
        split.
        { cbn [app]. eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP8| exact MU9| exact WM9|].
          constructor; [plcPi PLC| constructor]. }
        split; [rewrite SO8; exact SO3|].
        split.
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E4)). unfold PAEF_BLOCK, PAEF_EXT in E1, E2, E3, E4.
          unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks dd_tick] in E2, E3, E4 |- *.
          split; [| split; [| split; [| exists rst; split; [exact RL3|]]]].
          (*     speed: the three small cells as before; the extent cell (last goal) with its size named 4096 first *)
          1-3: eapply rw_cells_transport; [| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB RL3; unfold hide in ARB; lia].
          1-3: eapply rpres_rw_cells; [exact RP8| | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| intros a Ha []].
          - tr37b E1 MU37 WM37 ARB.
          - tr37b E2 MU37 WM37 ARB.
          - tr37b E3 MU37 WM37 ARB.
          - eapply rw_cells_transport; [| exact MU9| exact WM9| cbn [disjoint_from]; sz4096Pi; simpl_sizes; clear - ARB RL3; unfold hide in ARB; lia].
            eapply rpres_rw_cells; [exact RP8| | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; sz4096Pi; cbn; lia| intros a Ha []].
            tr5bE E4 MU37 WM37 ARB. }
        split; [exact MI8|]. split; [exact ST8|].
        split; [unfold RERRNO in ERR8h |- *; eapply rw_cells_transport; [exact ERR8h| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]|].
        split.
        { eapply rauxv_ok_frame; [exact AUX8| exact MU9| exact WM9|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        split.
        { eapply rpres_trans; [eapply rpres_trans; [eapply rpres_trans; [eapply rpres_trans|]|]|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|
                          constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; clear - Ha; lia| constructor]].
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7.
          - eapply rpres_weaken; [exact RP8| clear - LOSP; lia| auto| intros a []].
          - eapply rpres_of_munch'; [exact MU9| exact WM9|]. intros a Ha HC HX.
            assert (NA : ~ (pv <= a < pv + 112)) by (intros H; apply HX; left; exact H).
            cbn [outside]. clear - NA. repeat split; try exact I; lia. }
        cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm].
        split; [unfold Z_STREAM_ERROR; lia|].
        split; [unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact FRESH1|].
        exists 0. split; [reflexivity| exact MSG1].
  Qed.
  (** init2_P2_refused1b:      split of the walk lemma init2_P2 (              for G10): the text of base l.892-1049 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_refused1b :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (NOK : ~ H_reset2U.ir2_ok wb)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (Z56 : rw_cells psegs m3 (pv + 56) [C8 z64])
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ3 : rw_cells psegs m3 (pv + 80) [C8 z64])
      (FR1 : rw_cells psegs m3 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (C0m3 : rw_cells psegs m3 S [C8 v0])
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
      (MU5 : munch [(S + 8, S + 8 + 7168)] m3 m5)
      (WM5 : wmono psegs m3 m5)
      (MI5 : mem_inv psegs m5)
      (ZB : rw_cells psegs m5 (S + 8) [CB (Z.to_nat 7168) (repeat (Z_to_bv 8 0) (Z.to_nat 7168))]),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; d0 <- getD;; match blk_lookup (Z.to_N (d_alloc_n d)) (d_blocks d0) with | Some (p1, _) => liftP (raw_free p1);;; modify (fun d1 : DS => sd_blocks d1 (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks d1)));;; ret () | None => ret () end | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (m32 (d_alloc_n d + 1)));;; ret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (S + 8)) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) fc' None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 OPQ3 FR1 LBODY PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5b FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5b Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr5b ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr5b ZZF3 MU5 WM5 ARB.
      assert (OPQ5 : rw_cells psegs m5 (pv + 80) [C8 (Z_to_bv 64 0)]) by tr5b OPQ3 MU5 WM5 ARB.
      assert (C0 : rw_cells psegs m5 S [C8 v0]) by tr5b C0m3 MU5 WM5 ARB.
      clear FR1 Z56 C0m3.
      assert (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      change (Z.to_nat 7168) with 7168%nat in ZB. change (repeat (Z_to_bv 8 0) 7168) with (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) in ZB.
      assert (LZ : length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) = 7168%nat) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 (S + 8) [CB (length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)]) by (rewrite LZ; exact ZB).
      clear ZB.
      zc4b ZBl LZ S 0%nat CM.
      clear ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      (* + 0x9c: mv a2,s1 ; sd s0,56(s1) (strm->state) ; lui a0,4 ; add a0,a0,-204 ; ld a1,64(s1) = zalloc ;
         ld a3,72(s1) = zfree ; sd s1,0(s0) (strm) ; sw a0,8(s0) (mode := HEAD) ; li a0,-2 ; beqz a1 (zalloc is set) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      match type of MU6 with munch _ _ ?mm => rename mm into m7 end.
      (* the plain build has inflateReset2 INLINED here. The refusal's tail (+ 0x148: the zfree call) is stated once
         for the decode's four refusing paths: a1 / a4 / a5 / a6 are whatever the decode left *)
      (* (the stepper holds the registers as their tree, so the state is written out with mkR: ra = the memset's
         return, s0 = the state, s1 = a2 = strm, a0 = -2, a3 = zfree, s2 = windowBits; the others as the memset left
         them) *)
      lazymatch goal with
      | |- evt _ ?Q _ =>
          assert (BADTAIL : forall (y11 y14 y15 y16 : word),
                    evt psegs Q
                      (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m
                               (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) y11 (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))
                               y14 y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m)
                          FR' (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x148)%Z))) fc' None m7 (seg_rom psegs)))
      end.
      2: { (* the decode, refusing (as H_reset2P.ir2_enter_bad steps inflateReset2's own copy): + 0xc4 mv a1,s2 ;
              bltz s2. Each branch's refuted side is closed over the few facts it needs (brlia: the 64-bit masks as
              mod, then the division equations) *)
        zstep. zstep. unfold H_reset2U.ir2_ok, H_reset2U.ir2_wb in NOK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
        - br_t_by DN ltac:(clear - DN WBR WN; brlia DN). clear DN. rewrite (proj2 (Z.ltb_lt _ _) WN) in NOK.
          (* + 0x104: li a4,-15 ; bltu a1,a4 *)
          zstep. zstep. destruct (Z_lt_le_dec wb (-15)) as [W15|W15].
          + br_t_by D1 ltac:(clear - D1 WBR WN W15; brlia D1). apply BADTAIL.
          + br_f_by D1 ltac:(clear - D1 WBR WN W15; brlia D1).
            rewrite (proj2 (Z.ltb_ge _ _) W15) in NOK. cbv beta iota zeta in NOK.
            assert (WS : 1 <= - wb <= 7).
            { destruct (Z_le_gt_dec 8 (- wb)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
            (* li a4,0 ; negw a1,a1 ; add a5,a1,-8 ; li a6,8 ; bltu a5,a6 (not taken) ; + 0x120 bnez a1 (taken) *)
            zstep. zstep. first [rewrite (negw_land wb) by lia | rewrite (H_reset2U.negw_small wb) by lia].
            zstep. zstep. zstep. br_f_by D2 ltac:(clear - D2 WBR WS; brlia D2).
            zstep. br_t_by D3 ltac:(clear - D3 WBR WS; brlia D3). apply BADTAIL.
        - br_f_by DP ltac:(clear - DP WBR WP; brlia DP). clear DP. rewrite (proj2 (Z.ltb_ge _ _) WP) in NOK.
          (* + 0xcc: li a5,48 ; srlw a4,a1,4 ; bgeu a1,a5 *)
          zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
          destruct (Z_lt_le_dec wb 48) as [W48|W48].
          + rewrite (proj2 (Z.ltb_lt _ _) W48) in NOK. cbv beta iota zeta in NOK.
            br_f_by D1 ltac:(clear - D1 WBR WP W48; brlia D1).
            (* and a1,a1,15 ; add a4,a4,5 ; add a5,a1,-8 *)
            zstep. zstep. zstep.
            assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
            assert (LH : Z.land wb 15 <= 15).
            { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
              pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
            assert (WS : 1 <= Z.land wb 15 <= 7).
            { destruct (Z.eq_dec (Z.land wb 15) 0) as [E0|E0];
                [exfalso; apply NOK; split; [reflexivity| left; exact E0]|].
              destruct (Z_le_gt_dec 8 (Z.land wb 15)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
            (* li a6,8 ; bltu a5,a6 (not taken) ; j + 0x120 ; bnez a1 (taken) *)
            zstep. zstep. br_f_by D2 ltac:(clear - D2 WS; brlia D2).
            zstep. zstep. br_t_by D3 ltac:(clear - D3 WS; brlia D3). apply BADTAIL.
          + rewrite (proj2 (Z.ltb_ge _ _) W48) in NOK.
            br_t_by D1 ltac:(clear - D1 WBR WP W48; brlia D1).
            (* + 0xdc: add a4,a4,5 ; add a5,a1,-8 ; li a6,8 ; bltu a5,a6 (not taken) ; j + 0x120 ; bnez a1 (taken) *)
            zstep. zstep. zstep. zstep. br_f_by D2 ltac:(clear - D2 WBR W48; brlia D2).
            zstep. zstep. br_t_by D3 ltac:(clear - D3 WBR W48; brlia D3). apply BADTAIL. }
      intros y11 y14 y15 y16.
      unfold hide in MU5h, WM5h.
      (* the two steps since the hook (the memset, the init stores) as ONE write set *)
      assert (MU37 : munch [(pv + 56, pv + 64); (S, S + 7176)] m3 m7).
      { eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
        eapply H_ir2RunP.munch_sub; [| exact MU6]. intros x H. cbn [outside] in H |- *. lia. }
      assert (WM37 : wmono psegs m3 m7) by (eapply wmono_trans; [exact WM5h| exact WM6]).
      (* the frame, the stack, the z_stream's state / zfree / opaque cells at m7 (the stepper kept them) *)
      match type of FR5 with ?T => assert (FR7 : T) by exact FR5 end.
      assert (Z56b : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by exact Z56m.
      assert (ZZF7 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by exact ZZF5.
      assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]) by exact OPQ5.
      assert (MI7 : mem_inv psegs m7) by exact MI5.
      assert (ST7 : stk psegs m7 lo (bv_unsigned sp + -32)) by exact ST5.
      (* + 0x148: ld a1,80(a2) = opaque ; mv s2,a2 ; mv s1,a0 (= -2) ; mv a0,a1 ; mv a1,s0 ; jalr a3 (the zfree hook;
         ra = + 0x160) *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
        (* the replay: the grant's block joins the table, then ZF takes it out again: ONE raw_free, the zfree hook *)
        cbn [fst snd].
        apply implM_modify_seq.
        apply implM_getD'. cbv beta. cbn [d_blocks sd_blocks blk_lookup]. rewrite N.eqb_refl. cbv beta iota.
        apply implMD_bind_cps.
        (* the heap and the cells the hook reads, at m7 *)
        set (L1 := (q1, A1, req_fa 1 7176) : block).
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL)) [(pv + 56, pv + 64); (S, S + 7176)]).
        { constructor; [plcPi PLC|].
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1, req_fa; cbn [blk_addr blk_size fst snd]; clear - ES; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        unfold hide in ERR3h. unfold RERRNO in ERR3h.
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr37b ERR3h MU37 WM37 ARB).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        replace (Z_to_bv 64 S) with (Z_to_bv 64 (A1 + HOOK_HDR)) by (unfold HOOK_HDR; rewrite ES; reflexivity).
        eapply implMD_liftP.
        { eapply ZFR with (st := pst3) (LB := L1 :: LB ++ LBL) (p := q1) (A := A1) (n := req_fa 1 7176) (lo := lo) (ab := ab) (errv := errv3).
          - exact HP7.
          - left; reflexivity.
          - exact ERR7.
          - exact AUX7.
          - exact MI7.
          - rewrite USP. replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia. exact ST7.
          - exact ATL.
          - rewrite USP. unfold HOOK_STACK_P. clear - LOSP. lia.
          - rewrite USP. clear - SPAB. lia.
          - exact AB.
          - exact TP. }
        cbv beta. intros [] pst8 ms8
          (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m8
           & E8 & HP8 & SO8 & MI8 & ST8 & ERR8 & AUX8 & RP8).
        subst ms8. rewrite USP in RP8, ST8.
        apply evt_done. apply implM_modify_seq. apply implMD_ret.
        (* the heap after the free: the grant's block out again (its id is fresh: NoDup) *)
        assert (NIN : ~ In q1 (map blk_id (LB ++ LBL))).
        { pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND3. cbn [map] in ND3.
          inversion ND3 as [| ? ? NIN' ND']. exact NIN'. }
        assert (LBR : lb_remove q1 (L1 :: LB ++ LBL) = LB ++ LBL).
        { rewrite (HookUProof.lb_remove_cons_drop q1 L1 (LB ++ LBL) eq_refl). apply HookUProof.lb_remove_notin'. exact NIN. }
        rewrite LBR in HP8, RP8.
        (* the cells the epilogue reads / writes, across the zfree hook (RP8: client memory of the heap without the
           grant, X empty): the frame (stack), strm->state (the z_stream's block) *)
        match type of FR7 with rw_cells _ _ ?A ?cs =>
          assert (FR8 : rw_cells psegs m8 A cs) by (eapply rpres_rw_cells; [exact RP8| exact FR7| left; lia| intros a Ha []])
        end.
        assert (Z56c : rw_cells psegs m8 (pv + 56) [C8 (Z_to_bv 64 S)]).
        { eapply rpres_rw_cells; [exact RP8| exact Z56b| plcPi PLC| intros a Ha []]. }
        clear Z56b.
        assert (ERR8h : hide (rw_cells psegs m8 RERRNO [C4 errv3])) by exact ERR8. clear ERR8.
        pose proof (munch_refl [(pv + 56, pv + 64)] m8) as MU9.
        pose proof (wmono_refl psegs m8) as WM9.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x160)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x160)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* + 0x160: mv a4,s1 (= -2) ; sd zero,56(s2) (strm->state = NULL) ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a4 ;
           ret *)
        zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR8 ST8 (bv_unsigned sp). zstep. zstep. zstep.
        match type of MU9 with munch _ _ ?mm => rename mm into m9 end.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        exact (init2_P2_refused2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 OPQ3 LBODY PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m7 MI5 FR5 ST5 ZZA5 ZZF5 OPQ5 MU5h WM5h LZ MU6 WM6 Z56m C0 CM y11 y14 y15 y16 MU37 WM37 FR7 ZZF7 OPQ7 MI7 ST7 L1 eq_refl WK37 HP7 ERR7 AUX7 pst8 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m8 HP8 SO8 m9 MI8 AUX8 RP8 NIN LBR ERR8h MU9 WM9 Z56c ST8).
  Qed.
  Lemma init2_P2_refused :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegs m pv [C8 z64] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 z64] /\ rw_cells psegs m (pv + 24) [C8 z64] /\ rw_cells psegs m (pv + 32) [C4 z64] /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 z64] /\ rw_cells psegs m (pv + 56) [C8 z64] /\ rw_cells psegs m (pv + 88) [C4 z64] /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 z64] /\ rw_cells psegs m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (NOK : ~ H_reset2U.ir2_ok wb),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}) (fun p : inflate_state * zstrm * Z * zghost => (let '(s, z, ret) := p.1 in if negb (ret =? Z_OK) then fun s12 : zghost => ZIface.sret (None, zret0 z ret) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} else ZIface.sret (Some s, zret0 z ret)) p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK.
      (* windowBits refused: inflateReset2 answers Z_STREAM_ERROR and the state is freed again *)
      rewrite (ir2_init_badPi _ _ _ wb) by first [reflexivity| exact NOK].
      cbn [Prog.mbind fst snd negb Z.eqb Z_OK Z_STREAM_ERROR Pos.eqb].
      cbn [ZIface.sbind ZIface.sret zfree hooksD zg_log zg_tick zg_sched32 zg_cfg Prog.mbind fst snd].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block, the state struct S = A1 + 32 and its 7176 junk bytes *)
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plcPi PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (K56' : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hookPi ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hookPi ZZF RP3 PLC.
      assert (OPQ3 : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi ZOP RP3 PLC.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* the grant's own bytes: the first 8 (the strm cell, stored after the memset) and the 7168 bytes the plain
         memset zeroes *)
      assert (BODYS : rw_cells psegs m3 S [CB 7176 body1]) by (first [exact BODY1 | rewrite ES; exact BODY1]).
      assert (LBODY : length body1 = 7176%nat) by (destruct BODYS as [[[W _] _] _]; exact W).
      rewrite <- LBODY in BODYS.
      pose proof (piece_cb m3 S body1 0 8 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as P0.
      pose proof (piece_cb m3 S body1 8 7168 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as PT.
      change (Z.of_nat 0) with 0 in P0. rewrite Z.add_0_r in P0. change (Z.of_nat 8) with 8 in PT.
      destruct (cells8_c8 _ _ _ P0 eq_refl) as (v0 & C0m3). clear P0 BODYS.
      (* + 0x80: beqz a0 ; mv s0,a0 ; add a0,a0,8 ; li a2,7 ; sll a2,a2,10 ; li a1,0 ; jal memset (zlib 1.4's zmemzero;
         the plain build zeroes the state from its second field on: [S + 8, S + 7176)) *)
      zstep. first [ br_f_by B7 ltac:(pose proof (@ATOP_hi rc) as AHq; clear - B7 ES RA1 RA4 AHq; brlia B7); try clear B7 | bf B7 ].   (*     speed: beqz on S = A1 + 32, refuted over its range only *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply memset_Z0 with (D := S + 8) (n := 7168) (junk := ZiInitCellP.sl body1 8 7168);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact PT| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
        exact (init2_P2_refused1b d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 OPQ3 FR1 LBODY PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB).
  Qed.
  (** init2_P2_tail:      split of the walk lemma init2_P2 (              for G10): the text of base l.1071-1230 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_tail :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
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
      (m6 : mem)
      (MI5 : mem_inv psegs m6)
      (FR5 : rw_cells psegs m6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs m6 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegs m6 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF5 : rw_cells psegs m6 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16m : rw_cells psegs m6 (pv + 16) [C8 z64])
      (Z40m : rw_cells psegs m6 (pv + 40) [C8 z64])
      (Z48m : rw_cells psegs m6 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegs m6 (pv + 88) [C4 z64])
      (Z96m : rw_cells psegs m6 (pv + 96) [C8 z64])
      (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5))
      (WM5h : hide (wmono psegs m3 m5))
      (LZ : length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (ZBh : hide (rw_cells psegs m5 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); ( S + 16, S + 24); (S + 64, S + 72)] m5 m6)
      (WM6 : wmono psegs m5 m6)
      (Z56m : rw_cells psegs m6 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegs m6 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegs m6 (S + 8) [C4 (Z_to_bv 64 16180)])
      (y15 : word)
      (y16 : word)
      (Q16 : rw_cells psegs m6 (S + 16) [C4 (Z_to_bv 64 wr)])
      (Q20 : rw_cells psegs m6 (S + 20) [C4 (Z_to_bv 64 wr)])
      (Q64 : rw_cells psegs m6 (S + 64) [C4 (Z_to_bv 64 w)])
      (Q68 : rw_cells psegs m6 (S + 68) [C4 (Z_to_bv 64 w)])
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
      (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32)
      (m7 : mem)
      (z11 : word)
      (z12 : word)
      (z13 : word)
      (z14 : word)
      (z15 : word)
      (MU7 : munch ((bv_unsigned sp + -32 - 32, bv_unsigned sp + -32) :: (S + 68, S + 72) :: H_reset2U.ir_body_W pv S) m6 m7)
      (WM7 : wmono psegs m6 m7)
      (MI7 : mem_inv psegs m7)
      (ST7 : stk psegs m7 lo (bv_unsigned sp + -32))
      (N68 : rw_cells psegs m7 (S + 68) [C4 (Z_to_bv 64 w)])
      (NEW7 : H_ir2RunP.ir_new pv S m7 wr z64),
    implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) z64 z11 z12 z13 z14 z15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z)))) fc' None m7 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM y15 y16 Q16 Q20 Q64 Q68 Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR7 : rw_cells psegs m7 A cs) by tr7b FR5 MU7 WM7 ARB end.
        assert (N20 : rw_cells psegs m7 (S + 20) [C4 (Z_to_bv 64 wr)]) by tr7b Q20 MU7 WM7 ARB.
        assert (N64 : rw_cells psegs m7 (S + 64) [C4 (Z_to_bv 64 w)]) by tr7b Q64 MU7 WM7 ARB.
        apply implM_prefix'.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* + 0x13c: beqz a0 (taken, to + 0x184) ; li a4,0 ; j + 0x168 ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a4 ; ret *)
        zstep. bt B9. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR7 ST7 (bv_unsigned sp). zstep. zstep. zstep.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        (* ---- the post ---- *)
        unfold hide in ZBh, ERR3h, MU5h, WM5h, BODYh. unfold RERRNO in ERR3h.
        assert (EI : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w) by exact Eist1.   (* split: ist1 is a premise now *)
        set (L1 := (q1, A1, req_fa 1 7176) : block).
        destruct NEW7 as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                          & P16 & P40 & P48 & P88 & P96).
        (* the three steps since the hook (the memset, the init stores, inflateReset2) as ONE write set *)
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
          do 4 (constructor; [plcPi PLC|]).
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1, req_fa; cbn [blk_addr blk_size fst snd]; clear - ES; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr37b ERR3h MU37 WM37 ARB).
        assert (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 (dd_tick d)).
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E4)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [tr37b E1 MU37 WM37 ARB|]. split; [tr37b E2 MU37 WM37 ARB|]. split; [tr37b E3 MU37 WM37 ARB|].
          exists rst. split; [exact RL3| tr5bE E4 MU37 WM37 ARB]. }
        (* the client addresses the run keeps: off the z_stream, the fresh block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ziiX pv a ->
                        ~ (pv <= a < pv + 112) /\ ~ (A1 <= a < A1 + 7208) /\ ~ (bv_unsigned sp - 64 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 (req_fa 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            unfold req_fa, ZRepP.HOOK_HDR in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3 ES. repeat split; try exact I; lia. }
        (* the z_stream's cells at m7 *)
        assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]).
        { assert (C : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi ZOP RP3 PLC. tr37b C MU37 WM37 ARB. }
        Ltac zs_m7b K m0 m3 MU WM RP3 PLC MU37 WM37 ARB :=
          match type of K with rw_cells _ _ ?A ?cs =>
            let C := fresh "C" in let C' := fresh "C" in
            assert (C : rw_cells psegs m0 A cs) by zs_to_m0 K MU WM;
            assert (C' : rw_cells psegs m3 A cs) by zs_over_hookPi C RP3 PLC;
            tr37b C' MU37 WM37 ARB
          end.
        assert (Y0 : rw_cells psegs m7 pv [C8 (Z_to_bv 64 0)]) by zs_m7b K0 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y8 : rw_cells psegs m7 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m7b K8 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y24 : rw_cells psegs m7 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_m7b K24 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y32 : rw_cells psegs m7 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_m7b K32 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y104 : rw_cells psegs m7 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_m7b K104 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y56 : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7b Z56m MU7 WM7 ARB.
        assert (Y64 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr37b ZZA3 MU37 WM37 ARB.
        assert (Y72 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr37b ZZF3 MU37 WM37 ARB.
        (* isk_wr r7 (pc-inflate): the z_stream's 112 bytes are writable at m7, piece by piece (the padding at 12 / 36 / 92
           carried as the other fresh cells are) *)
        assert (WZ7 : wr_at psegs m7 pv 112).
        { assert (Y12 : rw_cells psegs m7 (pv + 12) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_m7b K12 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y36 : rw_cells psegs m7 (pv + 36) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_m7b K36 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y92 : rw_cells psegs m7 (pv + 92) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_m7b K92 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          apply ZiRepP.wr_at_strm_parts;
            [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
            | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
            | exact (proj2 OPQ7)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
        (* the state struct at m7: the init stores' cells, inflateReset2's, and the memset's zeros elsewhere *)
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m7 (wa x) = m5 (wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx ES RA1 RA4 AH; lia).
          transitivity (m6 (wa x)).
          - apply MU7. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2P.ir_body_W. cbn [outside].
            clear - Hx PVS ES RA4 ATL LOSP. repeat split; try exact I; lia.
          - apply MU6. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
            clear - Hx PVS ES. repeat split; try exact I; lia. }
        assert (C0' : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)]) by tr7b C0 MU7 WM7 ARB.
        destruct (init_rep2Pi m5 m7 S pv (Z.to_N (d_alloc_n d)) wr w ltac:(clear - WRR; lia) ltac:(clear - WOK; lia) ZBh AG
                    ltac:(clear - ES RA1; lia) ltac:(clear - ES RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                    C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
        assert (WA5 : wr_at psegs m5 S 7176).
        { (* the plain memset leaves the first 8 bytes: the whole block is writable since the grant *)
          eapply wr_at_transport; [| exact WM5h].
          eapply rw_cells_wr_at; [exact BODYh|]. change (Z.of_nat (cells_size [CB 7176 body1])) with 7176. lia. }
        (* the post, conjunct by conjunct *)
        do 16 eexists. exists m7, errv3, [(Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))], [L1].
        split; [reflexivity|]. split; [exact FRM3|].
        split; [rewrite d_alloc_n_sd; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZI_TICKS; clear - AN0 AN1; lia|].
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
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|
                          constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; clear - Ha; lia| constructor]].
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7. }
        cbn [zr_rc zr_strm zret0].
        split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
        rewrite EI.
        split; [unfold inf_blks; rewrite init_st2_selfPi, init_st2_wblkPi; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
        split; [| apply init_st2_headPi].
        unfold ZiRepP.srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x, ZiRepP.srep_inf_x_hz.
        (* the twin is the model's own state: zlib 1.4 zeroes the grant, so neither reads its bytes *)
        exists (init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w).
        split; [split; [apply seq_init2Pi; [clear - WRR; lia| clear - WOK; lia]| reflexivity]|].
        exists S, 0, 0. unfold ZiRepP.srep_inf_at, ZiRepP.srep_inf_at_hz.
        split.
        { unfold ZRepP.zsrep, ZRepP.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ7|].
          split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [destruct (wr =? 0); exact P96|].
          split; [exists 0; split; [reflexivity| exact P48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
          assert (LA : 0 <= Z.land wr 1 <= 1)
            by (pose proof (Z.land_ones wr 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E; rewrite E;
                pose proof (Z.mod_pos_bound wr (2^1) ltac:(lia)); lia).
          clear - PV0 PV8 PVB AH LA. destruct (wr =? 0); repeat match goal with |- _ /\ _ => split end; lia. }
        split; [rewrite init_st2_headPi; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [exact IS3|].
        split.
        { unfold ZiRepP.isk_blocks, ZiRepP.isk_blocks_hz. rewrite init_st2_selfPi, init_st2_wblkPi. split; [| exact eq_refl].
          unfold ZRepP.grant_at, ZRepP.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
          unfold L1, ZiRepP.IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, req_fa. cbn [blk_addr blk_size fst snd]. clear - ES. lia. }
        split.
        { unfold ZiRepP.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ7]].
          unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE.
          eapply wr_at_transport; [eapply wr_at_transport; [exact WA5| exact WM6]| exact WM7]. }
        split; [unfold ZiRepP.isk_apart, ZiRepP.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
        unfold ZiRepP.isk_inv, ZiRepP.IS_SIZE, ISLayout.isl_SIZE. rewrite init_st2_wblkPi, init_st2_wsizePi.
        split; [clear - ES RA2; lia|].
        split; [clear - ES RA1 RA5; lia|].
        split; [clear - ES RA4 AH; lia|].
        split; [split; intros _; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [left; reflexivity|].
        split; intros H; exfalso; apply H; reflexivity.
  Qed.
  (** init2_P2_acc2:      split of the walk lemma init2_P2 (              for G10): the text of base l.1513-1569 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_acc2 :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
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
      (mm6 : mem)
      (MI5 : mem_inv psegs mm6)
      (FR5 : rw_cells psegs mm6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs mm6 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegs mm6 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF5 : rw_cells psegs mm6 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16m : rw_cells psegs mm6 (pv + 16) [C8 z64])
      (Z40m : rw_cells psegs mm6 (pv + 40) [C8 z64])
      (Z48m : rw_cells psegs mm6 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegs mm6 (pv + 88) [C4 z64])
      (Z96m : rw_cells psegs mm6 (pv + 96) [C8 z64])
      (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5))
      (WM5h : hide (wmono psegs m3 m5))
      (LZ : length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (ZBl : hide (rw_cells psegs m5 (S + 8) [CB (length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (ZBh : hide (rw_cells psegs m5 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (Q16 : rw_cells psegs mm6 (S + 16) [C4 z64])
      (Q20 : rw_cells psegs mm6 (S + 20) [C4 z64])
      (Q64 : rw_cells psegs mm6 (S + 64) [C4 z64])
      (Q68 : rw_cells psegs mm6 (S + 68) [C4 z64])
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); ( S + 16, S + 24); (S + 64, S + 72)] m5 mm6)
      (WM6 : wmono psegs m5 mm6)
      (Z56m : rw_cells psegs mm6 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegs mm6 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegs mm6 (S + 8) [C4 (Z_to_bv 64 16180)])
      (y15 : word)
      (y16 : word),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 w) (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z))) (Z_to_bv 64 wr) y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x124)%Z))) fc' None mm6 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 mm6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBl ZBh Q16 Q20 Q64 Q68 MU6 WM6 Z56m C0 CM y15 y16.
      (* + 0x124: sw a4,16(s0) (wrap) ; sw a4,20(s0) (reqwrap) ; sw a1,64(s0) (reqbits) ; sw a1,68(s0) (wbits) ;
         mv a0,a2 ; jal inflateReset *)
      (*     speed: the run below writes only Q16 / Q20 / Q64 / Q68: the other eleven cells ride hidden, carried after it by MUs *)
      pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] mm6) as MUs. pose proof (wmono_refl psegs mm6) as WMs.
      hideQi FR5. hideQi ZZA5. hideQi ZZF5. hideQi Z16m. hideQi Z40m. hideQi Z48m. hideQi Z88m. hideQi Z96m.
      hideQi Z56m. hideQi C0. hideQi CM.
      zstep. zstep. zstep. zstep. zstep. zstep.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      unfold hide in FR5, ZZA5, ZZF5, Z16m, Z40m, Z48m, Z88m, Z96m, Z56m, C0, CM.
      trQPi FR5 MUs WMs ARB. trQPi ZZA5 MUs WMs ARB. trQPi ZZF5 MUs WMs ARB. trQPi Z16m MUs WMs ARB.
      trQPi Z40m MUs WMs ARB. trQPi Z48m MUs WMs ARB. trQPi Z88m MUs WMs ARB. trQPi Z96m MUs WMs ARB.
      trQPi Z56m MUs WMs ARB. trQPi C0 MUs WMs ARB. trQPi CM MUs WMs ARB.
      clear MUs WMs.
      (*     speed: the fourteen cells the runs did not write, cut out of the zero block (at m5) and carried by MU6 *)
      unfold hide in ZBl.
      zc4b ZBl LZ S 4%nat Q12. trQPi Q12 MU6 WM6 ARB.
      zc8b ZBl LZ S 16%nat Q24. trQPi Q24 MU6 WM6 ARB.
      zc4b ZBl LZ S 24%nat Q32. trQPi Q32 MU6 WM6 ARB.
      zc8b ZBl LZ S 40%nat Q48. trQPi Q48 MU6 WM6 ARB.
      zc8b ZBl LZ S 48%nat Q56. trQPi Q56 MU6 WM6 ARB.
      zc8b ZBl LZ S 64%nat Q72. trQPi Q72 MU6 WM6 ARB.
      zc4b ZBl LZ S 72%nat Q80. trQPi Q80 MU6 WM6 ARB.
      zc8b ZBl LZ S 80%nat C88. trQPi C88 MU6 WM6 ARB.
      zc8b ZBl LZ S 88%nat Q96. trQPi Q96 MU6 WM6 ARB.
      zc4b ZBl LZ S 96%nat Q104. trQPi Q104 MU6 WM6 ARB.
      zc8b ZBl LZ S 112%nat Q120. trQPi Q120 MU6 WM6 ARB.
      zc8b ZBl LZ S 120%nat Q128. trQPi Q128 MU6 WM6 ARB.
      zc8b ZBl LZ S 152%nat Q160. trQPi Q160 MU6 WM6 ARB.
      zc8b ZBl LZ S 7152%nat Q7160. trQPi Q7160 MU6 WM6 ARB.
      clear ZBl.
      (* inflateReset:        's run re-cut on the 1.4 code (H_ir2RunP.ir_run_keep): reqbits = wbits = w, no window (the
         memset's zero at S + 88), so nothing is freed *)
      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      eapply (H_ir2RunP.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - ES RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL LOSP; lia) ltac:(clear - ES RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - ES RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := w) (wbits := w) (rqw := wr) (za := (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) (zf := (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z))) (mode := 16180)
             (p96 := Z_to_bv 64 0).
      + unfold H_reset2P.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact Q20.
      + exact Q64.
      + exact Q68.
      + exact C88.
      + lia.
      + clear - WOK; lia.
      + clear - WOK; lia.
      + clear - WRR; lia.
      + intros (NE & _). apply NE. reflexivity.
      + eexists. exact Q16.
      + unfold H_ir2RunP.ir_old.
        split.
        { apply (cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [eexists; exact Z88m| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        exact (init2_P2_tail d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM y15 y16 Q16 Q20 Q64 Q68 Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7).
  Qed.
  (** init2_P2_accepted:      split of the walk lemma init2_P2 (              for G10): the text of base l.1347-1513 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  (** init2_P2_accepted1b:      split of the walk lemma init2_P2 (              for G10): the text of base l.1889-1980 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_accepted1b :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (Z56 : rw_cells psegs m3 (pv + 56) [C8 z64])
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16 : rw_cells psegs m3 (pv + 16) [C8 z64])
      (Z40 : rw_cells psegs m3 (pv + 40) [C8 z64])
      (Z48' : rw_cells psegs m3 (pv + 48) [C8 z64])
      (Z88 : rw_cells psegs m3 (pv + 88) [C4 z64])
      (Z96 : rw_cells psegs m3 (pv + 96) [C8 z64])
      (FR1 : rw_cells psegs m3 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (C0m3 : rw_cells psegs m3 S [C8 v0])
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
      (MU5 : munch [(S + 8, S + 8 + 7168)] m3 m5)
      (WM5 : wmono psegs m3 m5)
      (MI5 : mem_inv psegs m5)
      (ZB : rw_cells psegs m5 (S + 8) [CB (Z.to_nat 7168) (repeat (Z_to_bv 8 0) (Z.to_nat 7168))]),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (S + 8)) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) fc' None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1 LBODY BODYh PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* what the walk needs across the memset: the frame, the stack, the z_stream's cells *)
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5b FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5b Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr5b ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr5b ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegs m5 (pv + 16) [C8 (Z_to_bv 64 0)]) by tr5b Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegs m5 (pv + 40) [C8 (Z_to_bv 64 0)]) by tr5b Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegs m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5b Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegs m5 (pv + 88) [C4 (Z_to_bv 64 0)]) by tr5b Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegs m5 (pv + 96) [C8 (Z_to_bv 64 0)]) by tr5b Z96 MU5 WM5 ARB.
      assert (C0 : rw_cells psegs m5 S [C8 v0]) by tr5b C0m3 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96 C0m3.
      (* the memset's own facts, hidden from the stepper: it is to find one munch / wmono ending at m5 *)
      assert (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      (* the zero block (at S + 8), and the cells of it the walk stores into or inflateReset overwrites *)
      change (Z.to_nat 7168) with 7168%nat in ZB. change (repeat (Z_to_bv 8 0) 7168) with (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) in ZB.
      assert (LZ : length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) = 7168%nat) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 (S + 8) [CB (length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegs m5 (S + 8) [CB 7168 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)])) by exact ZB. clear ZB.
      (*     speed (              for G10): only the cells the two store runs below write (CM, Q16, Q20, Q64, Q68) are cut
         out here; the zero block rides hidden, and the other fourteen are cut out of it after the runs and carried across
         them by MU6 (they lie outside its ranges), one sentence each. Every store of the runs carried all nineteen. *)
      zc4b ZBl LZ S 0%nat CM. zc4b ZBl LZ S 8%nat Q16. zc4b ZBl LZ S 12%nat Q20.
      zc4b ZBl LZ S 56%nat Q64. zc4b ZBl LZ S 60%nat Q68.
      let T := type of ZBl in change (hide T) in ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      (*     speed: the run below writes pv + 56, S, S + 8 and reads pv + 64 / 72: the other ten cells ride hidden, carried
         after it by MUr (MU6 cannot carry Q16 .. Q68: its ranges hold them) *)
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12)] m5) as MUr. pose proof (wmono_refl psegs m5) as WMr.
      hideQi FR5. hideQi Z16m. hideQi Z40m. hideQi Z48m. hideQi Z88m. hideQi Z96m.
      hideQi Q16. hideQi Q20. hideQi Q64. hideQi Q68.
      (* + 0x9c: mv a2,s1 ; sd s0,56(s1) (strm->state) ; lui a0,4 ; add a0,a0,-204 ; ld a1,64(s1) = zalloc ;
         ld a3,72(s1) = zfree ; sd s1,0(s0) (strm) ; sw a0,8(s0) (mode := HEAD) ; li a0,-2 ; beqz a1 (zalloc is set) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      (* the plain build has inflateReset2 INLINED here. The accepted decode's tail (+ 0x124: the four stores and
         `jal inflateReset`) is stated once for the decode's three accepting paths: a1 holds w, a4 holds wr *)
      match type of MU6 with munch _ _ ?mm => rename mm into mm6 end.
      unfold hide in FR5, Z16m, Z40m, Z48m, Z88m, Z96m, Q16, Q20, Q64, Q68.
      trQPi FR5 MUr WMr ARB. trQPi Z16m MUr WMr ARB. trQPi Z40m MUr WMr ARB. trQPi Z48m MUr WMr ARB.
      trQPi Z88m MUr WMr ARB. trQPi Z96m MUr WMr ARB. trQPi Q16 MUr WMr ARB. trQPi Q20 MUr WMr ARB.
      trQPi Q64 MUr WMr ARB. trQPi Q68 MUr WMr ARB.
      clear MUr WMr.
      (* (the stepper holds the registers as their tree, so the state is written out with mkR: ra = the memset's
         return, s0 = the state, s1 = a2 = strm, a0 = -2, a3 = zfree, s2 = windowBits; the others as the memset left
         them) *)
      lazymatch goal with
      | |- evt _ ?Q _ =>
          assert (OKTAIL : forall (y11 y14 y15 y16 : word), y11 = Z_to_bv 64 w -> y14 = Z_to_bv 64 wr ->
                    evt psegs Q
                      (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m
                               (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) y11 (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))
                               y14 y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m)
                          FR' (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x124)%Z))) fc' None mm6 (seg_rom psegs)))
      end.
      2: { (* the decode, accepting (as H_reset2P.ir2_enter_ok steps inflateReset2's own copy): + 0xc4 mv a1,s2 ;
              bltz s2. Each branch's refuted side is closed over the few facts it needs (brlia) *)
        pose proof WBD as OK.
        zstep. zstep. unfold H_reset2U.ir2_wb in OK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
        - br_t_by DN ltac:(clear - DN WBR WN; brlia DN). clear DN.
          rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. cbv beta iota zeta in OK.
          assert (Ew : (wb <? -15) = false /\ wr = 0 /\ w = - wb) by (repeat split; congruence).
          destruct Ew as (EB & EWR & EW). clear OK.
          assert (W8 : 8 <= - wb <= 15) by (clear - WOK EW WN; lia).
          (* + 0x104: li a4,-15 ; bltu a1,a4 (not taken) ; li a4,0 ; negw a1,a1 ; add a5,a1,-8 ; li a6,8 ;
             bltu a5,a6 (taken, to + 0x124) *)
          apply Z.ltb_ge in EB. zstep. zstep. br_f_by D1 ltac:(clear - D1 WBR WN EB; brlia D1).
          zstep. zstep. first [rewrite (negw_land wb) by lia | rewrite (H_reset2U.negw_small wb) by lia].
          zstep. zstep. zstep. br_t_by D2 ltac:(clear - D2 WBR W8; brlia D2).
          apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
        - br_f_by DP ltac:(clear - DP WBR WP; brlia DP). clear DP.
          rewrite (proj2 (Z.ltb_ge _ _) WP) in OK. cbv beta iota zeta in OK.
          assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
          destruct Ew as (EWR & EW). clear OK.
          (* + 0xcc: li a5,48 ; srlw a4,a1,4 ; bgeu a1,a5 *)
          zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
          destruct (Z_lt_le_dec wb 48) as [W48|W48].
          + rewrite (proj2 (Z.ltb_lt _ _) W48) in EW.
            br_f_by D1 ltac:(clear - D1 WBR WP W48; brlia D1).
            (* and a1,a1,15 ; add a4,a4,5 ; add a5,a1,-8 *)
            zstep. zstep. zstep.
            assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
            assert (LH : Z.land wb 15 <= 15).
            { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
              pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
            (* li a6,8 ; bltu a5,a6 *)
            zstep. zstep.
            destruct (Z.eq_dec (Z.land wb 15) 0) as [L0|L0].
            * (* w = 0: not taken ; j + 0x120 ; bnez a1 (not taken) *)
              br_f_by D2 ltac:(clear - D2 L0; brlia D2).
              zstep. zstep. br_f_by D3 ltac:(clear - D3 L0; brlia D3).
              apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
            * assert (W8 : 8 <= Z.land wb 15 <= 15) by (clear - WOK EW L0; lia).
              br_t_by D2 ltac:(clear - D2 W8; brlia D2).
              apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
          + rewrite (proj2 (Z.ltb_ge _ _) W48) in EW. exfalso. clear - WOK EW W48. lia. }
      intros y11 y14 y15 y16 -> ->.
        exact (init2_P2_acc2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 mm6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBl ZBh Q16 Q20 Q64 Q68 MU6 WM6 Z56m C0 CM y15 y16).
  Qed.
  Lemma init2_P2_accepted :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegs m pv [C8 z64] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 z64] /\ rw_cells psegs m (pv + 24) [C8 z64] /\ rw_cells psegs m (pv + 32) [C4 z64] /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 z64] /\ rw_cells psegs m (pv + 56) [C8 z64] /\ rw_cells psegs m (pv + 88) [C4 z64] /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 z64] /\ rw_cells psegs m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (BF : bad = false)
      (WOK : w = 0 \/ 8 <= w <= 15),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}) (fun p : inflate_state * zstrm * Z * zghost => (let '(s, z, ret) := p.1 in if negb (ret =? Z_OK) then fun s12 : zghost => ZIface.sret (None, zret0 z ret) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} else ZIface.sret (Some s, zret0 z ret)) p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD BF WOK.
      subst bad.
      pose proof (H_ir2RunP.ir2_wb_wrap wb wr w WBR WBD WOK) as WRR.
      rewrite (ir2_init_keepPi _ _ _ wb wr w) by first [reflexivity| exact WBD| exact WOK].
      cbn [Prog.mbind fst snd].
      (* inflateReset's result by reset_init2Pi, over the model's ZERO oracle (zlib 1.4's zmemzero) *)
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (init_pre2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite reset_init2Pi.
      set (ist1 := init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block, the state struct S = A1 + 32 and its 7176 junk bytes *)
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plcPi PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
      (* the placement facts, hidden: the context's other lia calls do not split their disjunctions *)
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      (* the z_stream's cells the walk reads and inflateReset overwrites, at m3 *)
      assert (K56' : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hookPi ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hookPi ZZF RP3 PLC.
      assert (K16' : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM.
      assert (Z16 : rw_cells psegs m3 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM.
      assert (Z40 : rw_cells psegs m3 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegs m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi Z48 RP3 PLC.
      assert (K88' : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM.
      assert (Z88 : rw_cells psegs m3 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_over_hookPi K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM.
      assert (Z96 : rw_cells psegs m3 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* the grant's own bytes: their length, the whole block (kept hidden, for the writability at the end), the first
         8 bytes (the strm cell, stored after the memset) and the 7168 bytes the plain memset zeroes *)
      assert (BODYS : rw_cells psegs m3 S [CB 7176 body1]) by (first [exact BODY1 | rewrite ES; exact BODY1]).
      assert (LBODY : length body1 = 7176%nat) by (destruct BODYS as [[[W _] _] _]; exact W).
      assert (BODYh : hide (rw_cells psegs m3 S [CB 7176 body1])) by exact BODYS.
      rewrite <- LBODY in BODYS.
      pose proof (piece_cb m3 S body1 0 8 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as P0.
      pose proof (piece_cb m3 S body1 8 7168 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as PT.
      change (Z.of_nat 0) with 0 in P0. rewrite Z.add_0_r in P0. change (Z.of_nat 8) with 8 in PT.
      destruct (cells8_c8 _ _ _ P0 eq_refl) as (v0 & C0m3). clear P0 BODYS.
      (* + 0x80: beqz a0 ; mv s0,a0 ; add a0,a0,8 ; li a2,7 ; sll a2,a2,10 ; li a1,0 ; jal memset (zlib 1.4's zmemzero;
         the plain build zeroes the state from its second field on: [S + 8, S + 7176)) *)
      zstep. first [ br_f_by B7 ltac:(pose proof (@ATOP_hi rc) as AHq; clear - B7 ES RA1 RA4 AHq; brlia B7); try clear B7 | bf B7 ].   (*     speed: beqz on S = A1 + 32, refuted over its range only *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply memset_Z0 with (D := S + 8) (n := 7168) (junk := ZiInitCellP.sl body1 8 7168);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact PT| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
        exact (init2_P2_accepted1b d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 eq_refl q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1 LBODY BODYh PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB).
  Qed.
  (** init2_P2_zrefused:      split of the walk lemma init2_P2 (              for G10): the text of base l.1272-1331 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_zrefused :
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
      (a4 : word)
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
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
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
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegs m pv [C8 z64] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 z64] /\ rw_cells psegs m (pv + 24) [C8 z64] /\ rw_cells psegs m (pv + 32) [C4 z64] /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 z64] /\ rw_cells psegs m (pv + 56) [C8 z64] /\ rw_cells psegs m (pv + 88) [C4 z64] /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 z64] /\ rw_cells psegs m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => fun s : zghost => Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb s) (fun p1 : inflate_state * zstrm * Z * zghost => (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p3 : () * zghost => ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* + 0x80: beqz a0 (taken, to + 0xfc) ; li a4,-4 ; j + 0x168 ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a4 ; ret *)
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep. zstep.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      (* the z_stream at m2: fresh as it was, msg = 0 *)
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (FRESH2 : rw_cells psegs m2 pv fresh_zstream_cells').
      { unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK''.
        apply fresh_join.
        - assert (C : rw_cells psegs m0 pv [C8 (Z_to_bv 64 0)]) by zs_to_m0 K0 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K8 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 12) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_to_m0 K12 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K24 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K32 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 36) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_to_m0 K36 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM. zs_over_hookPi C RP' PLC.
        - zs_over_hookPi Z48 RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM. zs_over_hookPi C RP' PLC.
        - zs_over_hookPi ZZA RP' PLC.
        - zs_over_hookPi ZZF RP' PLC.
        - zs_over_hookPi ZOP RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 92) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_to_m0 K92 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K104 MU WM. zs_over_hookPi C RP' PLC. }
      assert (MSG2 : rw_cells psegs m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi Z48 RP' PLC.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in ALLOCINJ'; exact ALLOCINJ'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia| constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; lia| constructor]].
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact FRESH2|].
      exists 0. split; [reflexivity| exact MSG2].
  Qed.
  Theorem init2_P2 : inflateInit2_stmtP2.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiInit2P ()) [] "#`Ycp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp%dp%ep%fp%gp%hp%ip%jp%kp%lp%mp%np%op%pp%qp%rp%sp%tp%up%vp%wp%xp'2p'3p'4p'5g04Ggg04I3S10g04J<S11g04K=S12O3S13g04L@S14g01?LS15g04MIS16O1Q15Q16O1g0000S17g005mS18Q17O1pB1000g02^<S19g02^_S1:g00`mS1;Q!s%1g0043S1<O1O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CQ18Q19Q1:Q!sK%DO1S1E!t@'S1FQ1C!s%qg04NWQ!u4$3NS1G!u'$!t{&HO1S1IQ1CO2S1J!tg'!u&$KO1S1LQ17!s%-Cg04OCS1Mp,2rcfVg04PSS1NQ16fUfTO3fRO4g04Q0S1Og04RAS1PQ10Q11Q12fXO4fUO2g04SMS1Q!s<%g02`CS1Rg04T^S1Sg04UkS1TfTfYO7g02_=S1UQ1RfUg04W6S1Vg02aKS1Wg02akS1Xg02k;S1Yf3O1g01>@S1ZQ1XO1O3!t]$XDS1[!u%&f7O3g04YUS1\Q1RfW!t^$ZYS1]Q1RfXf:g03c[S1^Q1BfVO2O4g0026S1_g04[[S1`!sp$O1f;O2Q1_g0155S1af<g04\aO2Q!sa%XO2!sF$!s5&YO2f<!s7$f=g01[8S1bg0030S1c!wX/dQ1cQ1G!s%'!wg$eO1S1fO1S1gO1S1hO2S1iO2S1jg0053S1kQ17g03]4S1l!t>&[O2!sp$!zC$mO2g002RS1nO3Q1kQ1CfZg02jUS1oQ1Bg04^8O2S1p!sE&7Q!so+^O2Q1dO2Q1n!vX$_DS1qfC!|G$1[S1r!uZ$ng04`DS1s!x\,fO4S1t!tH$hhS1uQ1tQ1bQ!uX&!yz$vO2S1w!vG+ng04aQS1x!sk,gO4O2Q1uQ1aQ!s>/h!xG$b^S1yO2!s}-G!s%-!vp&zO1S1{O1S1|O1S1}O2S1~!xd$d3S20!{B'!u>&f0!t>$f0Q!w^&;Q!}u$21O1S22O1O2O2i201bpB0120S23g04dTS24!tl,iO4!vJ$e]Q!{f/jO4!u;0j!uS%!{C$ffFg04fhS25O4!wJ+fG!tU$>O1S26!wJ&!v+$nfH!vx$eaS27g04hIS28Q16!s%$rg04hcS29Q16f0Q!}V%mflO3O3!u_%g04i:S2:f0O1fJ!wE&afJg04jKS2;O2S2<Q1aQ!sI%g04kcS2=f0O1O2S2>O2O2O2!ux%O2!v['!yF$gO2fI!sx+IQ2;O2fJ!sW%Q1_Q2<fK!sY'g046nS2?Q1~O1S2@!tY%ufJQ1~!sV%r!v=&lQ1SQ1WQ1Xg04m4Q1oQ1D!v:$<!wY$1Q!~Q+S2AO4!s`0a!sc$cQ1=O1S2BO2S2C!ss%Q1Y!sq$BQ!zx/qO4!sy%!sI2x!sI6!#3o'3!tC8mO2S2D!u0'2iPS2EQ!}&'n9S2Fg04oAS2Gg050NS2HQ!y_/qO4!z0%!t904Q28Q15Q1EO1S2IQ2I!tH$kg02lbS2Jg02mAS2KQ1Ef0O2S2Lg051`S2Mg03>US2NQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg030ZS2OO1O1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2XO1S2YO1S2ZO1S2[O1S2\!si%]O1!s$1S2^!s95_!s93!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$KS2`Q2KQ2GQ!%a\1rO4O1S2aO2O2O3!%ba%mQ1T!%bV'c0S2bQ2`Q1NQ1Eg0527S2cQ17Q1!%bm$DO1S2dQ2aO4f0O3O2!%bM-O2i214restpB012!%bo$2g052SS2eQ14Q1Rg005MS2fQ2fQ18g01^:S2gO1g053XS2hO2S2iQ13O2S2jg054jS2k!sa$!u<&g0565S2lg057DS2mQ2ig058QS2ng059\S2og05:cS2pg05<7S2q!t+$=DS2rg01cdS2sQ2qf0g05>_!u6$7O1Q1ng01e=O3S2tfMO5i222hk!u?$2frO;fqQ2jQ14g05@2S2uQ2fQ!tx$p-0f2!uE%Q2gO1Q2hp-0f1Q28!%vZ%!s/~!s/AJQ1J!s/$LQ1L!s/$FQ1F!sJ15Q2fg05A9S2v!u<$0Q17O2S2wO2S2xO1S2yQ2y!sR&!%{X-!%gs$Q2ufHg05AWS2zg05BYS2{p+01Hp+01Gp+01Fp+01EfCfBfAp+01!s'$@!%iU&5C[S2|fD!%mI$}f@f?f>f=f<f;f:fzfyfxfwfvfuftfsfrfqf9f8f7f6OOf5g05DlS2~!t?$O1f4g00]CS30Q1CO1S31f3g05F2S32Q1RO1O7!%oA%qf4!u8+13fFg05G;S33!y~/HIS3!z7,p+01NQ1NQ2xf1!%qf-!s?$O4O3O5!%lj/FO4S35O5!t@&!%ob$x!s]3S36Q35!%oZ$35Q1aQ36Q1y!%oo&rQ2vQ29Q2vf0Q2cQ2xQ2vg01]]S37!sB$wO2S38f2O4S39O3S3:!t:9PO4g05IVS3;f1O1!%v,$!s2%!u,0HO4O2S3<O2!&#R$pB1120Q1rg05J4!tA$!tU&Q38f1!sT%=!tB$Of1f0O2S3>!s5$!%~=%I!%s`$p+01L!%sk%0p+01KO3O3f!%ov&kg05JPS3?g05K[S3@fIO1Q3@p+01MO1!vc&!%~K%Q1RQ1SQ1Tf3fFO7S3A!sD$\Q1Rf3O2S3B!s6$]!s6$fj!%sy$!zN$O2S3C!%q9-3Q1V!%qx'f!%pO1S3D!sP$!%~T%3fi!tV$g05LaS3E!uO-!uG&Q3Cg05MnS3FfhO1p+01If!y/$!xp'2@Q!{T'Q1u!s2&!%tv%S3G!#3L$p-0fE!z\'7Q2|fEO1g024HS3HO3S3I!tT%O?!wM$9g05Ojf0O1O3S3J!sB%Q7S3Kf4g05RFS3L!zx&2!zx3OO4O3!w]&!t~$LO3O!s@$Kfig05STS3MfEO1f0O6!t^%g05Tgf0O1Q1nO3S3N!zk+g01VRS3O!u-,DO1Q3HO3O1S3P!uH&2yf!w+$2x!u#%Q!u`'!#3^$f0!wI$6!sC%R!wq-fhQ25!%u,%!%||'kQ!&0[%g05V@g05WRQ!u$%O1O1g03CGS3SQ17f0O2O3S3T!su&4Q1afi!%}V,!s%%!%~P'3UO1S3VO1S3WO1S3XO1S3YO2!yD&!%wG&!s}$!%yN-3Z!#;Q$32mapB0123!v>%O2O2i242osi253istn10112400021112501!sO,!s$9i262NL!s{$6O2i272n!&#F$7O2i285errv'!s7$8O2i292m!s4%9O2i2:3fc!s5%:O2i2;3FR!s5%;O2i2<3t6!s5%<O2i2=3t5!s5%=O2i2>3t4!s5%>O2i2?3t3!s5%?O2i2@3a7!s5%@O2i2A3a!sq&AO2i2B3a!sq&BO2i2C3a!sq&CO2i2D2a3!s4$DO2i2E2a!%~m$EO2i2F2a1!s4$FO2i2G3t2!s_%GO2i2H3t1!s5%HO2i2I3t0!s5%IO2i2J3resi2K2zrn200112J00012112412Ki2L1ri2M2d'!sE&L!sE'J12Mi2N3ms!su%Ni2O3st!s3%O!s+$LQ2zQ2{flfkfjfifhfgfffefd!y$&MO2!s0&L!s0'g05XdO2S3[!%~d%2;O2S3\fcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfROOfQ!sl+ZDO2S3]fPQ31fmQ!#:v+7fG!{?&nQ1SQ!&$l0oQ!&$Y@t!&$YDt!&$Y@oQ!&$N&!|$+Q2F!#E\5t!&$:<!&$2,Q2JQ2LQ2MQ!#FL:uO4O1S3^!sq$!#FL&p!#FL'Q!#FG,Q!#FB'2dQ3^!#F:8!xH$!}8&!uM,p!vWBu!vWEu!vWAp!vW<!uR&!vEav!vE%_!vE0q!vEF_!vECQ!#IJ&Q2jQ!#Hs0Q2lQ2mQ2iQ2nQ2oQ2pQ2qO1Q2rQ!#HK%Q2tfQO5!st$2fvO;fu!#H-$Q!#H%~!#H%~!#H%3!#G^E!#3N$!#?#+p+01J!#>s$!#GT'Ep+01DQ!#G@3~f}f|f{!#GH/!#G@,Q!#G;$LO1f4Q31f3Q!#G%BQ!#F|,Q!#Fw1R!#Fw:R!#Fw%!#FgARO4S3`!#Fg2`!#Fg2!#F::TO4Q!#F5'!#Eq5Q!#EW$!#EN;P!#EN-O!#EN0Q3?Q!#ED/Q!#ED&!#E+$!#Dz0n!#Dz+KO2S3a!sm%!#DV2m!sh&!#DQ,P!tJ&Q3aQ3Ffl!#DL$M!#DL&!#D%33!~A$3J!s+$Kf4Q!#CJ<S!#CJ2P!#CJ&OfmQ!#CE,!#C1,Q!#Bm$!#B[$!#BD0l!#BD4!#Ak0mQ3YO2Q!#@w$!}y$!#@q,!#@dT!sh$6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&IO2!#?#6!#>t6!sV$N!s+$!#>f0pfofnfm!#>n+!#>\%Q!#>f'PO2Q3[Q3\!#?0&!#>V>OOfUQ3]fTQ31fq!#>A/0!wm&r!#:UAw!#:UDw!#:U@s!#>-Jx!#>-iy!#:g$b!sq$!#:g&t!#:gEb!#:gC!uK+t!#<z<b!u9fz!u9%c!u90u!u9Fc!u9A!#<xcU!#<x'zO;fy!#<x~!#<x~!#<xg!#7N$p+01N!#7G$!#<x'Ip+01H!#<x3p+01Cp+0!#8d$!#]s$!#=4/!#=+4P!#=+hV!#=+:V!#=+HVO4S3d!#=+2d!#=+JX!#=+aT!#=+-S!#=+AU!#=+>r!#=++OO2S3e!#=+8q!#=+4T!tJ&Q3eQ3Ffp!#=+$Q!#=+fW!#=+2T!#=+&Sfq!#=+Tp!#=+Bq!#=+~!#=+~!#=+~!#=+=!#gu&!#=4'!#<z%U!#=+'T!#=+'!#U>1!#=46OOfYQ3]fXQ31fu!#=+7v!#;zJ{!#;zi}!#9g$f!sq$!#9g&x!#9gEf!#9gB!tWR~!tW%g!tW0y!tWFg!tW?!#;>cY!#;>'~O;f}!#;>~!#;>~!#;>g!#5`$p+01R!#5Y$!#;>'Mp+01L!#;>7!#r>,p+01Dp!#;R:!#;J4T!#;JhZ!#;J:Z!#;JHZO4S3h!#;J2h!#;JJ\!#;JaX!#;J-W!#;JAY!#;J>v!#;J+SO2S3i!#;J8u!#;J4X!tJ&Q3iQ3Fft!#;J$U!#;Jf[!#;J2X!#;J&Wfu!#;JTt!#;JBu!#;J~!#;J~!#;J~!#;J=!#|I2p!#;@%Y!#;J'X!#;J'!#Qz1!#;R6OOf]Q3]f\Q31fy!#;J1!#8|Kp+01A!#9#$j!wN$!#9#&{!#9#Ej!#9#8!tI-KQ1Ef1O2!tPBB!tP%k!tP0|!tPFkO4f1!tP3!#:Ic]!#:I&p+01CO;!tq$!#:O~!#:O~!#:Og!#4e$p+01V!#4^$!#:O'Qp+01P!#:O7!#e9,p!$,{5p!#:c0!#:U5X!#:Uh^!#:U:^!#:UH^O4S3l!#:U2l!#:UJ`!#:Ua\!#:U-[!#:UA]!#:U>z!#:U+WO2S3m!#:U8y!#:U4\!tJ&Q3mQ3Ffx!#:U$Y!#:Uf_!#:U2\!#:U&[fy!#:UTx!#:UBy!#:U~!#:U~!#:U~!#:U=!#o^2t!#:K%]!#:U'\!#:U'!#OK1!#:]6OOfaQ3]f`Q31f}!#Ny2!#9+,3!#9+CD!#Nx'!#9%%p!$:J$!#9+B!sp5E!sp$4f4!#9A2g05[!'2;&!~9$!$-?1!s%\G!s%:!sA>!s%%|!$/V$n!s,%o!$E/:!s$YS3pQ!'4{'O2Q27!|W$!',Y%Q!',T/p!#7o'!',Z+!',2%fbO!'+[&b!vQ4zO1S3q!t<%rO1S3sO1S3tO2S3uQ!',]>!xL$O2faO2S3v!t-&aQ!sa%wfbO2S3x!u'%!s\%3u!uC3!s;&!x3=22O1S3y!v+'!tz${O1S3!w=&}O1S3~!uT&!xzJ!xD-3UO1S40O1S41O1S42O!wS?43!uK$44O2!v$5AO2!sD%5!ud+fcO2S4!wp$1_fcQ1i!s]%44!s`$!':C'b!#4n-fG!xQA!#=G$!xQ5c!xQ+c!wI%47!x+5!t$@!#>N$!t$5d!t$+d!t$&8!t$2!xQ,48!xQ648Q!wj'43fdO2S49!va7CO2!t;%!sq&fe!s3'fe!v[,9!v[1d!v[/S4:f0!uV;!#A0$!uV5f!uV+f!uV&;!uV+!so,1!so,!#A~$!so11O1fg!so+g!so&!'7F&1O1Q2=!#?Y$S4=!t$$!vR+1afh!sV&>!v\7>!v\/hO2S4?!v\-3Cfh!vR,>fi!vR+i!vR,?!vR1h!vR/f0!uX&3!uX,!#XD$!uX14O1fj!uX+j!u$$!uU&4!uU%4!uU%@!tl-2:f5O1fk!s^+k!s^/5!s^%5!s^%A!v32l!v3&B!v37B!v3/lO2S4C!v3/afl!v3,Bfm!v3+m!v3,C!v31l!v32!u4%7O1!sd%!ta$n!u4/8!u4%8!u4%DO2g05\iS4E!u9,o!u9&F!u97F!u9/oO2S4GO!{|6NO2fo!uC,Ffp!uC+p!uC,G!uC1o!uA,g05]C!s>$p!#n6+p!#^-'O3p+01Pf9flf5O7g05^f!sT$Q2:f9!uY%9!#FC&1uQ1nQ2:f:!u?$1!#Ie$7Q1l!s;&Q1!vK$n!yO+1nQ2=!sU-_!v[&:!t$%!s?$S4H!v>7H!v>-!tB+!s$'!w&,q!w&&I!sj7I!w&/q!xJ,!u>'<!u>7=!u><=!u>4=!u>%!s?$S4J!tR7J!u>2=!u>4!tJ->!tJ<>!tJ4>!tJ%!s?$S4K!tJ7K!tJ2>!tJ,!v`,u!v`&L!sh7L!v`/u!v`,!u&-@!u&<A!u&4A!u&%!s?$S4M!t@7M!u&2A!u&5!t'$B!t'4B!t'%!s?$S4N!t'7N!t'2BO1!v,3y!v,&O!sf7O!v,/y!v,,!tc'D!tc4E!tc%E!tc%P!s{7P!tc2E!tc4Q2:fF!so%F!so%Q!so7Q!so2!sR$!uR/}!uR&R!sd7R!uR/}!uR0!tO$H!tO%H!uY%!sf4!sK%I!sK%I!s?$!t\1!s:$O2g033:S4S!#J|/UO2S4T!#K#Af!#K#$S4!sT$VO!'Rg%g033aS4WQ4TO1S4Xg03DTS4YQ1ng03QRS4ZQ1cQ3zO1S4[Q4WQ4UO1S4\!uY$3S4]g034AS4^Q2J!{=$kQ2JO1Q4W!t/%O1!tw$Jg0371!{a&4Wf1!sI$!$V9$!sZ%f1f0O3g037N!$Zm$O3i2P1ypB012Pi2Q1x!s1$QS4_Q4TQ4Xg01;VS4`!sy$XO2Q4V!#S/%!u6$Q4Z!so&2i2R1m!sd$Ri2S1n!s1$SS4aQ4[Q4\!vv$5HS4b!tz%!uA'7!$Vs$`=S4c!uq$!s%%ag05`]S4dQ2`!sg$!tP%[O2S4eQ4UQ4\!s:'\O2OBO<fQO4Q!vI$81S4f!wk<g!wk'g!#Na%n!t?$g!y#$!s^%1EfWO2S4h!sH0hO1!u;$E^S4i!ur%!th$W!t9<i!#Q#%!t=$j!#>}+u!sd$jO2!wr'Y!s7'S4kQ4j!#Pd$!{z$4jQ1n!sO,kQ1nO3!|B$!wF'!tRBj!tR,O2!w2%aDS4l!#=W+dO2S4m!#5x%!ud%!s1,1mO2S4n!s4'!s]-fO2S4o!sG$O!#]9+000g038VS4pQ1dQ1vO2S4q!ui&!t9%!#5y&1vO2!s?'w!si1S4s!sK'!sY$tg01<iS4ug039>S4v!t&%f1O3pB0000i2T2H!$Z0$TS4wQ4tQ4u!si'!t'/!sF$xQ!tl&hO2S4yQ!ta,h!ta,i!ta3z!s|&!tL&h!tL,!tF'{!tF1i!tF3|Q4lQ2:fT!#:/'!#7=$!s8$O2Q!w-/2:fV!sM&!tW1!u2'}O2S4}!u2-}!u2,~!u23~!u21}!u2450!u21~!u2251Q4lp+01NQ!'\4$_Q1n!#D,%!u='6O2S5!yO+!sT$P!s<$!u73!y\-nO2S53!'aT%!s_$53O2Q4t!z0520O2S54!y%%55!z34\6S56!t$,oO!'bS%!$c9'1d!$c[$57O1S58!s<&54Q1ag03\WS59Q1dg03SLS5:Q!t9&O2Q55O2O3!t7+]TS5;!sE'!wG$r!t|61O2S5<!t|&=!wb%5=!sy&!sr+^;S5>Q!sN&!x,$!ts$2S5?!#31&d!s}02O2S5@!s}&A!vT%5A!sZ$!s}/bS5BQ!sN&Q57!ub':!so,3O2S5C!'en+!sb+_HS5DQ!sA'!sb+!tS/4O2S5E!sG&E!sb,1=ES5Fg03_nS5GQ!sI&S5HeQ5HQ56p+01V!yW%!$go+6!w\&IO1S5J!s<%p+01WQ1aQ59Q26Q5:!s7%!yc%!yr&!s5'!tM'Q5;!s=,!#Gi&!zR$K!wh/p+01X!s?&L!w]&L!ze0Q5>!sK,Q1u!tq&2S5M!wZ&26!so&Y!so&!{l&5N!wO0Q5B!sK,Q5I!wL+p+01Z!t,&!wA+Q5D!s>-!sT+!t7%[!s<$!s0$!sV,FQ5G!sC,S5OeQ5OQ56Q2:fe!#3j&!{e,m!w/&PO1S5Q!wE':ffO1!w1&1mQ5:!s9+m!w3&!s71!w5-!s?/!#4%&mO2S5R!{y02:fg!sL&S5S!w9&S!#51/Q5>!sM/!ss$m!w;&T!{o'm!ss&h!ss+U!w=&U!w=3!sM/Q5P!{e,2:fi!#J,-!wA+!s@0!sX+!t?%j!s>'!s2%!wG1!sG/S5VeQ5VQ!#46,2@O2!s{&!w9'!sA+AO2S5W!wB05W!w>-!s3+!w:/!s;&Q!w'2!s{+BO2S5X!t]&Y!w4&Y!w44!sI&Q!v}2!sm+CO2S5Z!sm&[!w-&[!w-4!sI&!w&0!sj+DO2S5\!w37!s<'!w//!s]+EO2S5]!sG&]!w42!s?&S5^eQ5^Q17!s%@Wg01>`S5_g03F@S5`g03FlS5a!#He$H_S5b!{l$XO2S5cQ!s?$Q!s:&UO2S5d!s4'OO2S5eO3S5fO3g03IHS5gO2Q1WQ!t,$h^S5hQ!t$'GUS5i!t3&>!s-$0`OS5j!'n'%S5k!s~'[O2S5lO3!tJ'i!s+$!sE+SO2S5mO3Q!tJ%nO3Q5`!t5+jQS5o!s1%k:S5p!sY$6O2!sT&q!uG1\O2S5r!s:'l!sC1VO2S5s!s4'TO2S5tO3!s$%Q5g!zR%WQ5_Q!u]'!si-m!s^'NQ2O!uW%u!s_%!tz&Q!tZ,!uW+r!uk,!tZ2WO2S5v!sQ-tO3S5w!t]:`!sc1YO2S5x!s:'sQ5f!sZ+Q1ZQ5_O1!so+15!s6$g01InS5y!sX$!s+,g01?lS5zQ17O1f4!s;+JLS5{Q17f9O2S5|f8Q!sJ&O4O4f2!si'!sI$6O2S5}f5!s;0:O2f:!s[/O4f1!sH'!t=&3!sX07O2S5~!s[3g01@JS60!${j%1@hS61g01ALS62!s;'B7S63g01BVS64Q64g01C6S65Q61Q!sL&Q63Q!sB$Q65g03iJS66!sB91KNS67!sB:L2S68!vA%L]S69Q17!}c%6:g03J4S6;Q!s<&nO2S6<!u8$NJS6=O7O6S6>Q30Q64O1Q!t29Q!t,'MgS6?!so$=O2S6@Q6;g039bS6A!{t%inS6BQ17Q6:Q!sP&;Q1eO1S6CO2O3!s;&3UO2S6DO3O4Q!tS$8!tP,!v<8!s=<!vN8!u=@!v%&26O2S6EQ6;Q6<!tU'6S6F!v&H!uS'<O2S6G!sk$A!s=$!us%E!us-;!++9$6!s'$IO2S6J!u~+6HO2S6K!u~Mg01CVS6L!ulVA!u,-eO2S6M!wS'VO2O3S6Ng01M@S6O!v@&3~O2S6P!ti&!vrG43O2S6QQ6OQ6M!uI'7!xID!t#@N!st$!vl+!#7m$6R!td'!t&`<g01NjS6S!t},S6T!sza!vY%pO2S6U!u1$!ty'S6V!t$a!x/%G!t1'tO2S6WO3S6X!t6$N!v1hM!sr$G!v}iQ6S!sr,S6Y!suaK!}b0S6Z!suaD!su2[!wdg!zf%G!zf+\!#6w&cQ3|O1S6]O2S6^O3S6_!w0$@!tN+`!tNaR!su$\!su+a!su'g01JjS6b!szVX!{#2cQ!#4$W!sm%!#3OIQ!z?0S6dO7S6eO7O8!s$;g01Fj!sy,5O2S6fg01GLf0f2Q4`g00bmS6gg00cmS6hO2S6iQ1kQ6gg01H>f0f2O2Q6hO3dg01Hj!wx$nf1O3O4S6ji2U4__ffpB212Ui2V8__varmap!s8$Vi2W5__wit!s5$Wi2X4__x!%5}$Xi2Y4__x!$%I$Yi2Z4__x!%6]$Zi2[4__x4!s4$[i2\4__x!$Ej$\i2]4__x6!s4$]i2^4__x7!s4$^i2_4__x8!s4$_i2`4__x9!s4$`i2a5__x1!#\P$aQ1!#Hx?5Pg01<LS6k!#Id$S6l!#J8$f4!#M6'f:O2f!#Z%,Q5IQ!sV,m!sV&2!#V5'!sV$7!sV-!#lv&f8f9!#ll/f8!#D~$!sC$9!s^$!+>2&nf:O2S6nQ1_Q3pf6O2S6o!sP&6!#|]&f<f!$%k$1_f=f7!sa+8O2S6p!tg&>!#T,$6qQ6q!sg&=Q!}>%rf>!sc'>O2S6s!#ox+=!#6_%t!sI$!u8%6t!u2/!tH$!#^L0!s+h12X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$af0!#Ol/GO2S6u!#O5%:p+01i!#Kj$2=frO1Q2:!s,$!#X6$!sA&1lQ!sY'6up+01k!#r/+!sM$f6fBfXfYfefwfifjp!$r<&Qp+01[p+01^p+01_OGi2b7__arith!{~$b!v{+p+01!$-Y%6v!#s856v!w--!sS$!w1%ei2c3H23!su$ci2d3H22!s3$di2e3H21!s3$ei2f3H20!s3$fi2g3H19!s3$gi2h3H18!s3$hi2i3H16!s3$ii2j3H15!s3$ji2k3H14!s3$ki2l3H1!tC%li2m3H1!tC%mi2n3H1!tC%ni2o3H1!tC%oi2p2H!tB%pi2q2H!tA%qi2r2H7!s2$ri2s2H!tL%si2t2H!tK%ti2u2H!tJ%ui2v2H!tI%vi2w2H!tH%wi2x2H!tG%xi2y2H!tF%yi2z1H!s1$zi2{7__sat!ue&{i2|!s7&!tg%|i2}!s7%!vI&}i2~!s7&!t%%~i30!s7&!tF$30i31!s7&!tc$31i32!s7&!u$$32i33!s7&!uE$33i34!s7&!ub$34i35!s7&!v#$35i363z1!s3%6i373H!s3&7i385cstr!tn$38i394cstr!s4$9i3:3RL!sA%:i3;3QB4pB013;i3<3QB3!s3$<!#u~$n201100001012!s/$0!#5w$zi3=3QB2!sS$=!sSE>3QB1!sS$>!sSE?3QB!s3$3?!sS?212zO3i3@3P!t&&@i3A3P!sb&A!sb+0!t7;B4PBin!sT$B!sTEC2pb!sR$C!sR712Q!sR+!%P`$rQ45Q4!~~$!}x%!#lZ&BO2!$>_&47fdO2Q!$;o$!sI-DO2!$<^$_Q4;fgO2g05b5S6w!#vg&<!$#Y6<!#6g-gO2S6xO2!tN5FO2!$;d$!sq&!$:Q+fh!$4r'6x!sZ$!$4r'!$p?$!$%~$!$#T1<O2S6y!$#TAM!#zg%6zO2S6{!$#T&Q4WQ6yO1S6|!#xr26zO1S6!$%p$3S6~Q!$#8>4_Q6yQ6|!#|U%6|O2Q6{Q!#}f$6}O2Q!#}a6Q!#}\0Q!#}W+eQ6zQ6}!su'}!#}L%8O4Q6~Q!#}G=N!u^&7!xr$_!uH$WQ70!#}G0>O2S71!sH01!sH%!#}BHP!#}B,72!#}B1!s7$!v|&Y!s7'S73Q72!#}B,72Q!#}B,73Q!#}BRQ!#}B1Q4lQ3a!#dn%!uM$3a!#xu1!zA+MO2!#fb/!#A%%4yQ4zQ4{Q4|Q4qQ4sQ4wQ4xQ4}Q4~Q50Q51Q4lfs!#<e%_Q1nfsO2Q!#wn,fu!#p+/!t#'!tJ-TO2S74!#wk-74!#wk91VO2S75!#rv$76!s{2!#wf-UO!#wf%!#wP'75!#D9&dQ5:Q!sl&O2Q76!#jA0!s@&!#wA23m!tE&!#C#%77!#w4/Q5>!sI'Q!#v|91XO2S78!sm&9!ue%79!#j43!sI&!#vw71YO2S7:!#vw2Q5DQ!s<'!#vr61ZO2S7;!sG%7;!#j41!s?&S7<eQ7<Q56f{!#g-%!#vO%f|!#vL-f|!xA&Q1l!s2+!v`-!s:&Q!#v80f}!#]C$7!#zl%7=!y/0Q5>!sH&Q!#v#0f~!s^&!#Fc$Q7>!vO3!sH&!#uy2@!zT&!#uy2@!sT2!#Di$A!s<$!s0$!#uy4!sC%S7?eQ7?!y~0`O!#qV:1aO2S7@!#qV/7@!|t&Q1l!s3,!z;0!s;%!#qV:1bO2S7A!#dF$7B!vh&B!}r0Q5>Q!sI&!#qV:1cO2S7C!sm&D!vw&D!zH5C!#pw15:Q!$1c'!z;0!s<'!#qI61eO2S7E!sG%7E!z;3!s?%S7FeQ7FQ!#OO>!#kw1d!#l$0PO2S7G!s:'u!#o'$7HO3S7I!#l0'!#nA1!#m9'cO3S7JQ!#p0/!#n4,!#m#'c!#m0,!s/%t!tT1QO2S7KQ7G!#m:$S7L!#n41!#mZ+!#mV&!#mK-!#kw%4O2S7M!#l{+!s+%|f!#lO'O4f6!#mN/!sl2!sr-8O2S7Nf9!sa-5!s2-3!sm/Q!#l|%!#i6R!#kAHQ!#h25!#k#-G!+cg$7OO1S7!x=$QO3S7RQ!#k&g!#j1JR!#i~<G!+i@$7S!#ls$!#ihM!tBBU!#_+/!#`QfRQ6WO3S7T!#_707U!t'aG!#_207V!#e2f!su,W!suD!#d]D!#d0a\Q6Og03:ES7X!s7$!#d$$dO2S7YQ1:Q1gO1O3S7Z!u++!#eJmHO2S7\Q6^O3!#i9m@Q6OQ7\!sr4!#d|87V!s@<U!s@<[Q!#erWQ!yf2]!u@G!sV-^O7!s$&!#e'7Q6fQ6jpB212U!s+$V!s+$WpB012X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`Q!#:;=!#bP'!$4|+f9O2S7_f!#E6-!#bG'3!#bG+9O2f8!sJ-!#ab$5O2S7`Q1_Q1af4Q3t!#cE$Q1_f4!sC%a!#a^%6O2S7b!s~&<!#a^$7cQ7cQ1_f:!#PP%_Q6rf9O2Q!#aU&f;f<O2S7d!#?O&af<!t4%=O!#KZ$j!#QH&3!+~7&>f<O!#Q,'!t|%!s+b!#a]U!#aW01gO2S7e!#?d%:p+01I!#a<&!s30Q!sK&p+01K!#aF0!$ir$Q7ef6f<fWfQfRfofpfzf{f}f~OD!yK$!#a0&4op+01HO!$V7+!s6$!vZ$!so$!s@'!s|%!#To&!#a='!s`$_!tP1H!vu,e!t;$i!s+$!zx%k!s+$l!s+$m!s+$n!s+$o!s+$!#l+$q!s+$r!s+$s!s+$!#l5$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#]'$1!s+$!#^x$!#^m$!#^b$!#^F$!#]y$8!s+$9!s+$:O3i3D2F!#[I$Di3E2F!#[H$E!#ZrBf0O1!sD-21100!#\X$!#SV&_Q3w!#Y`53w!#Y`-aO2S7f!#BL$rQ3v!s+$x!{\&b!wW+7f!wM0fa!wJ,!#Z~$Op+01CfbfK!$`G%!$}L&Cfb!%N'21nO2S7gO1S7h!$}%+S7i!%c`,!sa$Q1afb!zR&!%dQ&7gO!&'m-7j!s[91cQ3VO1S7k!sc+2bQ2Rg02gGQ2R!v/$!sm-l!sm:mO2Q!tg;1cQ3WO1S7!sK@vO2Q!tt>1;Q7PO1S7nO1S7oO2Q!tZ<!sS$6IO1S7pO1S7q!tE>3Y!u/BrO1S7r!sKA1AO1S7sO!&0;2g05cb!&0>17t!uY@!uT$uO1S7v!su7eA!su3w!su@!uv$xO1S7y!u9B;!vS$CO1S7zO1S7{O1S7|!wZD1;Q1f!$}D%7}!w\D3XO1S7~O1S80!t_+!t#<;Q40O1S81O1S82O1S83O1S84!s`&!|j/!s$7!tU0Dfc!uv5DQ1afc!|H%!u^4!sC&!|$$!uL4!sC&!{^9!s`'!sC?!{V9!s`'o!tB>!{69!sC&!{69!s`'r!sC?sO2Q!z\4!sC'!t|$w!sC:y!s}?|!u^?}!u^>!y86!s@'!xpI!%FDcd!%FD-J!%FD$I!%FD~!%FD~!%FDg_p!#ze&]p+01\!%FD+!%F^$!%FD7!x%$!%Fd$p!%nl0p!&+z6!%FD4_!%FDhe!%FD:e!%FDHeO4S85!%FD185!%FDJg!%FDac!%FD-bO!%FD@d!%FD=p+01B!#Fk+^O2S86!sp%!%FG1p!#cA$Q!%FJ1c!tP&Q86Q3Fp+01@!#EI$`!%FMff!%FM2c!%FM&b!t^$!%FPS!to$!%FSA!t$&!%FV~!%FV~!%FV~!%FV:p+!%dq>|f{!%F[%dO!%Fe&c!s0'!#=z&!%C;1!%>54?!%=s=87O2S88!sx&3tO2S89!&Y97!%Gu1OO!&-R&!#?R,G!tP-!s/5;Q7SO1S8:O1S8;!tM%<O1S8=!s2%>O1S8!t{12S8@fgQ3!{%$E!%pp6p+01Ffe!#<%4GQ1aff!#?}9!sC&!#?}8!sC&!#?}8!s`'!sC?!#?}8!s`'o!tB>!#?}8!sC&!#?}8!s`'r!sC?!#?}7!sC'!#?}7!sC'y!s}?|!u^?}!u^>!#?}5!s@'!#?}I!s{/HQ1afg!xY:!sC&!xY9!sC&!xY9!s`'!sC?!xY9!s`'o!tB>!xY9!sC&!xY9!s`'r!sC?!xY8!sC'!xY8!sC'y!s}?|!u^?}!u^>!xY6!s@'!xYG!#EVch!#EV-N!#EV$M!#EV~!#EV~!#EVg!#?`$p+0!#=H$`!#EV+!%_F$!#EV7!%eG$p!%y+5p!&5X6!#EV4c!#EVhi!#EV:i!#EVHiO4S8A!#EV2A!#EVJk!#EVag!#EV-f!#EVAh!#EVAFQ7!&ZQ%!#EI5E!#EI4g!tC&Q7A!#EI%D!#EI$d!#EIfj!#EI2g!#EI&f!t^$!#EIWD!#EIEE!#EI~!#EI~!#EI~!#EI@!%okAp!&vq1!$@G$o!,ds%Q88Q89!&VL7!#D[1OOflQ8@fk!#CH%I!#CH:JQ1afi!#=X9KQ1afj!#=X9!sC&!#=X8!s`'!sC?!#=X8!s`'o!tB>!#=X8!sC&!#=X8!s`'r!sC?!#=X7!sC'!#=X7!sC'y!s}?|!u^?}!u^>!#=X5!s@'!#=XG!sy/LQ1afk!x::!sC&!x:9!s`'!sC?!x:9!s`'o!tB>!x:9!sC&!x:9!s`'r!sC?!x:8!sC'!x:8!sC'y!s}?|!u^?}!u^>!x:6!s@'!x:E!#Bjcl!#Bj-R!#Bj$Q!#Bj~!#Bj~!#Bjg!#=%$p+01ep+01d!#Bj+`p+01_!#Bj7Zp+01Yp!&%G5p!&=+6!#Bj4g!#Bjhm!#Bj:m!#BjHmO4S8B!#Bj2B!#BjJo!#Bjak!#Bj-j!#BjAl!#BjAJQ4o!sc%!#Bj5I!#Bj4k!tC&Q4o!#Bj%H!#Bj$h!#Bjfn!#Bj2k!#Bj&j!t^$!#BjWH!#BjEI!#Bj~!#Bj~!#Bj~!#Bj@!#l&2p!#B~:!#B`%l!#Bj'k!#Bj&p+!&\>A!#B~1OOfpQ8@fo!#Bv%M!#Bv:NQ1afm!#=E9OQ1afn!#=E9!sC&7!sC?!#=E8!s`'o!tB>!#=E8!sC&!#=E8!s`'r!sC?!#=E7!sC'!#=E7!sC'y!s}?|!u^?}!u^>!#=E5!s@'!#=EE!sw/PQ1afo!ws:!sC&7!sC?!ws9!s`'!ws8!sC'q!s}>!ws9!s`'r!sC?!ws8!sC'!ws8!sC'y!s}?|!u^?}!u^>!ws6!s@'!wsC!#B8cp!#B8-V!#B8$U!#B8~!#B8~!#B8g!#<O$p+01ip+01h!#B8+dp+01c!#B87!#}+,p!$y#&!#BL<!#B85k!#B8g21!#B8921!#B8G21O4S8C!#B82C!#B8I23!#B8ao!#B8-n!#B8@20!#B8AN!#|T+jO2S8D!sp%!#BE5M!#BE4o!tP&Q8D!#BE%L!#BE$l!#BEe22!#BE2o!#BE&n!t^$!#BEWL!#BEEM!#BE~!#BE~!#BE~!#BE@!$/]Fp!#n[$oQ1B!&,F$!s0$o!#BE-!&cEK!#BY1OOftQ8@fs!#BQ%Q!#BQ:RQ1afq!#=?9SQ1afr!#=?9!sC&!#=?8!s`'!#=?7!sC'q!s}>!#=?8!s`'r!sC?!#=?7!sC'!#=?7!sC'y!s}?|!u^?}!u^>!#=?5!s@'!#=?C!su/TQ1afs!wT:!sC&!wT9!s`'!wT8!sC'q!s}>!wT9!s`'r!sC?!wT8!sC'!wT8!sC'y!s}?|!u^?}!u^>!wT6!s@'!wTA!#Akct!#Ak-Z!#Ak$Y!#Ak~!#Ak~!#Akg!#;u$p+01mp+01l!#Ak+hp+01g!#Ak7!#yA,p!$@,5p!#B#0!#Ak5o!#Akh5!#Ak:5!#AkH5O4S8E!#Ak2E!#AkJ7!#Ak`23!#Ak,22!#AkA4!#AkARQ5!sc&!#A^5Q!#A^323!tC&Q53!#A^%PO1p+020!#A^f6!#A^123!#A^%!}1%Q!#A^WP!#A^EQ!#A^~!#A^~!#A^~!#A^@!$'eFp!#mM$oQ1Bft!#A^'s!#A^-!&jTPp!#Ar7OOfxQ8@fw!#Aj%U!#Aj:VQ1afu!#<w9WQ1afv!#<w9!sC&!#<w8!sC'q!s}>!#<w8!s`'r!sC?!#<w7!sC'!#<w7!sC'y!s}?|!u^?}!u^>!#<w5!s@'!#<wA!ss/XQ1afw!w5:!sC&!w59!sC'!w58!sC&!w59!s`'r!sC?!w58!sC'!w58!sC'y!s}?|!u^?}!u^>!w56!s@'!w5?!#A+cx!#A+-^!#A+$]!#A+~!#A+~!#A+f!#;C%p+02!#;9%!#A+'lp+01k!#A+7!#w[,p!$;[5p!#A@0!#A+423!#A+h9!#A+:9!#A+H9O4S8F!#A+2F!#A+J;!#A+a7!#A+-6!#A+A8!#A+AVQ5@!sc%!#A+5U!#A+47!tC&Q5@!#A+%T!#A+$4!#A+f:!#A+27!#A+&6!t^$!#A+WT!#A+EU!#A+~!#A+~!#A+~!#A+@!$&#Fp!#l?$oQ1Bfx!#A+'w!#A+-!#\NFp!#A@MOOf|Q8@f{!#A8%Y!#A8:ZQ1afy!#<d9[Q1afz!#<d9!sC'!#<d7!sC&!#<d8!s`'r!sC?!#<d7!sC'!#<d7!sC'y!s}?|!u^?}!u^>!#<d5!s@'!#<d?!sq/\Q1af{!vn:!sC'!vn8!sC&!vn9!s`'r!sC?!vn8!sC'!vn8!sC'y!s}?!vn8!sC'}!u^>!vn6!s@'!vn=!#@Rc|!#@R-b!#@R$a!#@R~!#@R~!#@Rg7!#9N&25!#:_$!#@R&20p+01o!#@R7!#uu,p!$9C5p!#@f0!#@R57!#@Rh=!#@R:=!#@RH=O4S8G!#@R2G!#@RJ?!#@Ra;!#@R-:!#@RA<!#@RAZ!#uE'26O2S8H!sp%!#@_5Y!#@_4;!tP&Q8H!#@_%X!#@_$8!#@_f>!#@_2;!#@_&!yd$Y!#@_WX!#@_EY!#@_~!#@_~!#@_~!#@_@!$$NFp!#k1$oQ1Bf|!#@_'{!#@_-!#[OFp!#@sSO!si$AQ8@p+01@!#@k%]!#@k:^Q1af}!#<^9_Q1af~!#<^9!sC&!#<^8!s`'r!sC?!#<^7!sC'!#<^7!sC'y!s}?!#<^7!sC'}!u^>!#<^5!s@'!#<^=!so/`!|c&@!vR:!sF,!vU9!sf-r!sFB!v[8!sF-!v^8!sF-y!t-B!vd8!sF-!vg8!sF,!vj6!sC-!vm;!#@Kbp+01A!#@N-f!#@N$e!#@N~!#@N~!#@Ng;!#9=&29!#:N$!#@N'4p+023!#@N7!#tX,p!$7Y5p!#@b0!#@N5;!#@NhA!#@N:A!#@NHAO4S8I!#@N2I!#@NJC!#@Na?!#@N->!#@NA@!#@NA^!#@N+:O2S8J!sp%!#@N5]!#@N4?!tP&Q8J!#@N%\!#@N$<!#@NfB!#@N2?!#@N&>!t^$!#@NW\!#@NE]!#@N~!#@N~!#@N~!#@N@!$#1Fp!#jQ$o!$=t%A!#@Q&p+01@!#@T-!#ZwFp!#@hS!#@T$E!#@T%D!#@T%a!#@T:b!x{&B!#<f9c!sF&C!#<f9!sF,!#<f8!sF-!#<f7!sF-!#<f7!sF-y!t-B!#<f7!sF-!#<f7!sF,!#<f5!sC-!#<f;!ss/d!sV&D!vK:!sF,!vK9!sF-!vK8!sF-!vK8!sF-y!t-B!vK8!sF-!vK8!sF,!vK6!sC-!vK9!#@1fE!#@1-j!#@1$i!#@1~!#@1~!#@1g?!#8x&2=!#:1$!#@1'8p+027!#@16!#s]-p!$5w5p!#@E0!#@15?!#@1hE!#@1:E!#@1HEO4S8K!#@12K!#@1JG!#@1aC!#@1-B!#@1AD!#@1Ab!#@1+>O2S8L!sp%!#@15a!#@14C!tP&Q8L!#@1%`!#@1$@!#@1fF!#@12C!#@1&B!t^$!#@1W`!#@1Ea!#@1~!#@1~!#@1~!#@1@!#~6Fp!#j-$!#?|&E!#@1-D!#@1-!#ZIFp!#@ES!#@1$I!#@1%H!#@1%e!#@1:f!x{&F!#<D9g!sF&G!#<D9!sF-!#<D7!sF-!#<D7!sF-y!t-B!#<D7!sF-!#<D7!sF,!#<D5!sC-!#<D9!sq/h!sT&H!v%:!sF-!v%8!sF-!v%8!sF-y!t-B!v%8!sF-!v%8!sF,!v%6!sC-!v%7!#?EfI!#?E-n!#?E$m!#?E~!#?E~!#?EgC!#84&2A!#9E$!#?E'<p+02;!#?E7!#rP,p!$485p!#?Y0!#?E5C!#?EhI!#?E:I!#?EHIO4S8M!#?E2M!#?EJK!#?EaG!#?E-F!#?EAH!#?EAfQ5XO!#?8:e!#?84G!tC&Q5X!#?8%d!#?8$D!#?8fJ!#?82G!#?8&!t9$e!#?8Wd!#?8Ee!#?8~!#?8~!#?8~!#?8@!#|tFp!#ht$!#?'&I!#?8-H!#?8-!#Y3Fp!#?LS!#?8$M!#?8%L!#?8%i!#?8:j!x{&J!#;m9k!sF&K!#;m9!sF-!#;m7!sF-y!t-B!#;m7!sF-!#;m7!sF,!#;m5!sC-!#;m7!so/l!sR&L!u_:!sF-!u_8!sF-!u_8!sF-!u_8!sF-!u_8!sF,!u_6!sC-!u_5!#>LfM!#>L,22O;p+021!#>L~!#>L~!#>LgG!#7H&2E!#8Y$!#>L'@p+02?!#>L7!#pN,p!$225p!#>`0!#>L5G!#>LhM!#>L:M!#>LHMO4S8N!#>L2N!#>LJO!#>LaK!#>L-J!#>LAL!#>LA!,HY+2FO2S8O!#>Y;i!#>Y4K!tP&Q8O!#>Y%!,H1$2H!#>YfN!#>Y2K!#>Y&J!t^$!#>YWh!#>YEi!#>Y~!#>Y~!#>Y~!#>Y@!#{#Fp!#gB$!#>L&M!#>Y-L!#>Y-!#W[Fp!#>mS!#>Y$Q!#>Y%P!#>Y%m!#>Y:n!x{&N!#;X9o!sF&O!#;X9!sF-!#;X7!sF-!#;X7!sF-!#;X7!sF,!#;X5!sC-!#;X5!sm-20!sP&P!u=9!sF/!u=7!sF/!u=7!sF/!u=7!sF-!u=5!sC/!u=3!#=mfQ!#=m-6!#=m$5!#=m~!#=m~!#=mgK!#6\&2I!#7m$!#=m'Dp+02C!#=m7!#n2,p!$/Q5p!#>%0!#=m5K!#=mhQ!#=m:Q!#=mHQO4S8P!#=m2P!#=mJS!#=maO!#=m-N!#=mAP!#=mA!,AL+2JO2S8Q!#=m;!,AO42O!tP&Q8Q!#=m%!,AR$2L!#=mfR!#=m2O!#=m&N!t^$!#=mWl!#=mEm!#=m~!#=m~!#=m~!#=m?!#xcGp!#eh$!#=`&Q!#=m-P!#=m-!#V8Fp!#>%S!#=m$U!#=m%T!#=m$21!#=m922!x{&R!#;693!sF&S!#;69!sF-!#;67!sF-!#;67!sF,!#;65!sC-!#;63!sk/!{8'T!ts:!sF-!ts8!sF-!ts8!sF,!ts6!sC-!ts1!#=%fU!#=%-:!#=%$9!#=%~!#=%~!#=%g!#73$p+02Mp+02L!#=%+Hp+02G!#=%7!#kn,p!$+I5p!#==0!#=%5O!#=%hU!#=%:U!#=%HUO4S8R!#=%2R!#=%JW!#=%aS!#=%-R!#=%AT!#=%@22!#=%+NO2S8S!#=%:21!#=%4S!tP&Q8S!#=%$20!#=%$P!#=%fV!#=%2S!#=%&!~P$1!#=%V20!#=%D21!#=%~!#=%~!#=%~!#=%@!#vGFp!#dC$!#<t&U!#=%-T!#=%-!#T`Fp!#==S!#=%$Y!#=%%X!#=%%5!#=%:6!#9G%V!#:l97!sF&W!#:l9!sF-!#:l7!sF,!#:l5!sC-!#:l1!si/8!sL&X!tQ:!sF-!tQ8!sF,!tQ6!sC-!tQ/!#<=fY!#<=->!#<=$=!#<=~!#<=~!#<=g!#6G$p+02Qp+02P!#<=+Lp+02K!#<=7!#i_,p!$%A5p!#<Q0!#<=5S!#<=hY!#<=:Y!#<=HYO4S8T!#<=2T!#<=J[O4S8U!#<@_W!#<@-V!#<@AX!#<@A!+=F,RO2S8V!#<@;5!#<@4W!tP&Q8V!#<@%4!#<@$T!#<@fZ!#<@2W!#<@&V!t^$!#<@W4!#<@E5!#<@~!#<@~!#<@~!#<@@!#t;Fp!#bl$!#<3&Y!#<@-X!#<@-!#S3Fp!#<TS!#<@$]!#<@%\!#<@%9!#<@::!#9H%Z!#:M9;!sF&[!#:M9!sF,!#:M5!sC-!#:M/!sg/<!sJ&\!t/:!sF,!t/6!sC-!t/,!#;Tf!,C8-2B!#;T$A!#;T~!#;T~!#;Tg!#5[$p+02Up+02T!#;T+Pp+02O!#;T7!#gF,p!#~I5p!#;h0!#;T5W!#;Th]!#;T:]!#;TH]O4S8W!#;T2W!#;TJ_!#Pka[!#;Q-Z!#;QA\!#;QA!'~8,VO2S8!$=8;29!#;Q4[!tP&Q8!$=8%28!#;Q$X!#;Qf^!#;Q2[!#;Q&Z!t^$!#;QW8!#;QE9!#;Q~!#;Q~!#;Q~!#;Q@!#qwFp!#a:$!#;D&]!#;Q-\!#;Q,!#Q[Gp!#;eS!#;Q$a!#;Q%`!#;Q%=!#;Q:>!#9C%^!#:$9?!sF&_!#:$6!sC-!#:$,!se/@!sH&`!se7!sC-!se'!#:efa!#:e-F!#:e$E!#:e~!#:e~!#:eg!#4o$p+02Yp+02X!#:e+Tp+02S!#:e7!#e&,p!#{A5p!#:y0!#:e5[!#:eha!#:e:a!#:eHaO4S8Y!#:e2Y!#:eJc!#:ea_!#:e-^!#:eA`!#:eA>!#:e+ZO2S8Z!#:e;=!#:e4_!tP&Q8Z!#:e%<!#:e$\!#:efb!#:e2_!#:e&^!t^$!#:eW<!#:eE=!#:e~!#:e~!#:e~!#:e@!#o[Fp!#_`$!#:X&a!#:e-`!#:e-!#P$Fp!#:yS!#:e$e!#:e%d!#:e%A!#:e:B!#9A%b!#9^6C!sC&!'JT,g05f_S8[!~O$n!->h-p!$\}&\O2S8]Q1uQ8\Q1w!#:w1D!te%!#ec3D!t:&d!&sT8!sF-!&W|7!sF-!&<q7!sf/!sFB!%`[7!sf/o!tNA!%,}7!sF/r!sFB|!tNB}!tNA!x76!sC-!$Sx6!s$/S8^Q!x+%!xJ2JO4!x<%!xk%!{r$1eO2S8_Q1u!s3$Q1~!x\2Fp+01f!ud5F!t_&!'=?9!sF-!x\9!sF,!x\9!sf-!sFB!x\9!sf-o!tNA!x\9!sF-rO2S8`!sI@|!tQB}!tQA!x_6!sC-!x_CQ!x-+f!x-$g05g<S8aQ2!,Y5=!#@i%O!,V]2p+0!'oE&!tO%i!'E3%b!,Z=3S8c!sa&8Op+0!,6'$_Q6v!sj&O2S8d!uh0H!sM$!vh5H!t:&h!yc:!sF,!yc9!sF,!yc9!sf-!sFB!yc9!sf-o!tNA!yc9!sF-r!sFB|!tNB}!tNA!y`6!sC-!y`EcQ8a!xC'b!'m-58b!+SI1iO2S8e!x[%f!s`&!+U9$!s@$g!ss+p!&VE&h!s9%!s6$!'mQ'8e!z0$!+Uj/!tf,S8i!uf0I!sF$!vf5I!zr+!y^9!sF,!y^9!sF,!y^9!sf-!sFB!y^9!sf-o!tNA!y^9!sF-r!sFB|!tNB}!tNA!y^6!sC-!#9yDjQ8f!#9^%!s\%!,_g$S8!+[?,O2S8l!yn'k!yn2!yA$m!#:'1J!sp%!un4J!t3+!xf9!sF,!xf9!sF,!xf9!sf-!sFB!xf9!sf-o!tNA!xf9!sF-r!sFB|!tNB}!tNA!xf6!sC-!xfEnQ!xA+!s\%!,do$S8o!xN2kO2S8pO2S8qQ8a!sV,!,dt%8r!+xu$8s!sY,lO2S8t!u/0L!sY%!v/4L!st+!y#9!sF,!y#9!sF,!y#9!sf-!sFB!y#9!sf-o!tNA!y#9!sF-r!sFB|!tNB}!tNA!y#6!sC-!y#EuQ8sp!$N@&oO1Q!/'H'04XS8v!s},!sH$n!su$S8w!t]0N!t@&n!x=,S8x!sI:!x@+S8y!sI:!xC+S8z!sl;!sI,{!sl;!xI'S8|!sl;!xL'S8}!sI;!xO'S8~!sI;!xR'S90!sI;!xU'S91!sI;!xX'S92!sI:!x[+S93!sF8!x^'S94O2S95O2S96O2S97O2S98O2S99O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?fwQ8vQ8xQ9>fs!s1$yQ9=fo!s1$zQ9<fk!s1${Q9;fg!s1$|Q9:fc!s1$}Q99f_!s1$~Q98f[Q8vQ90Q97fS!s1$1Q96fC!s1$2Q95f?!s1$3Q94f;f:!,5|$!s$5pB212sS9@pB012uQ8tQ!s2'f0O!+v%$s!s+$tf0!#e:%uQ8i!#;$&!#]0&H!'1a%O2S9A!w&$_Q8kp!#5E%9!#]j$_!s6$!#A0+m!#A03j!|M'Q8nQ!so,op!#5[$!sl,l!sl,p!sl4k!};+9C!tw&8rp+01mO2S9D!sl,!,sj+8t!sl4!,sm%S9EQ8uQ!s]/n!+6G4!t$$F!sj4m!sj'G!tV%p!$gn$iO2S9H!sg0nO2S9I!sg4n!se%J!tr$wQ9?O2S9KQ!sc2o!#K}%!s`/o!s`%L!uw&!sO$20O2S9M!sR3!s=%N!|%0P!s>$!{Y&O!sA1!{|%20!#4B,9P!sI:!#4B+9Q!sI:!#4B+9R!sl;!sI,S!sl;!#4B'9T!sl;!#4B'9U!sI;!#4B'9V!sI;!#4B+W!sI;!#4B+X!sI;!#4B+Y!sI:!#4B,Z!sF8!#4B+[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gQ!y$61O2S9hp!$=s&4!#:]+Q!#:X-!sC$3!#;l%!u;-S!ts&3!y9/i!sI:!y9-j!sI:!y9-k!sl;!sI,l!sl;!y9,m!sl;!y9,n!sI;!y9,o!sI;!y9,p!sI;!y9,q!sI;!y9,r!sI:!y9-s!sF8!y9,tO2S9uO2S9vO2S9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2f|Q8vQ9iQ9~fx!s1$jQ9}ft!s1$kQ9|fp!s1$lQ9{fl!s1$mQ9zfh!s1$nQ9yfd!s1$oQ9xf`!s1$pQ9wfX!s1$qQ9vfH!s1$rQ9ufD!s1$sQ9tf@f?!#:R?qpB012p!s+$r!#:9'!s<%s!s6+r!#:i'5!#:i8fv!#;'%vQ8dQ8[Q8gQ8hQ8jQ8gQ9B!#Uj,o!#Uj/8qO2S:!#?z$!#;M,I!#;M$kO2Q9CO2S:!#?y0K!sC$!|=5K!ww%1k!#I'9!sF,!#I'8!sF,!#I'8!sf-!sFB!#I'8!sf-o!tNA!#I'8!sF-r!sFB|!tNB}!tNA!#I'5!sC-!#[LC:0!#>n'!#T\/:2Q27Q8sQ8tO2Q8uQ:2!#OR/m!#Nz$:3!#OR$9FO2!#OB/!-3U$S:4!#OB$:5Q9IQ9KQ:5p!#<Z&1!#6a09OQ9ffy!s1$PQ9efu!s1$QQ9dfq!s1$RQ9cfm!s1$SQ9bfi!s1$TQ9afe!s1$UQ9`fa!s1$VQ9_f]!s1$WQ9^fU!s1$XQ9]fE!s1$YQ9\fA!s1$ZQ9[f=f<!}5@rS:!|F'9IQ!s2'!#Da'r!}>2vQ:1!vx'Qp!#B;$S:7Q1rQ9DQ9E!vs&7!|^&:!#AI&Q9G!#k|':4p!#@e$S:8!s_$HQ9JO2!ve$!s7$1_p!#>H$iO2Q9L!s_'!v{$!#BR$:9!s_$MQ9NO2Q9gQ!s7%!#AU'1O2Q9h!t@+!s;%2O2S::!#;h3!$B}2!s'$!{B6R!#73%2!~::!sF,!~:9!sF,!~:9!sf-!sFB!~:9!sf-o!tNA!~:9!sF-r!sFB|!tNB}!tNA!~:6!sC-!~:E!x25!$$;%Up+026!#@q9!sC$5!uN5U!tI&5!#@q,:;!sI:!#@q+:<!sI:!#@q+:=!sl;!sI,>!sl;!#@q':?!sl;!#@q':@!sI;!#@q':A!sI;!#@q':B!sI;!#@q':C!sI;!#@q':D!sI:!#@q+:E!sF8!#@q':FO2S:GO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:OO2S:PO2f~Q8vQ:;Q:Pfz!s1$<Q:Ofv!s1$=Q:Nfr!s1$>Q:Mfn!s1$?Q:Lfj!s1$@Q:Kff!s1$AQ:Jfb!s1$BQ:IfZ!s1$CQ:HfJ!s1$DQ:GfF!s1$EQ:FfBfA!#6b?!#@k$o!#@g$!#6I'!#A%8v!#A%1!#6y,fx!#7;%!/sw$!#AC+vp+01N!sC&w!s+$xp+01J!sF&!-4{$zp+01RO5g05gXS:QQ8^O1S:ReQ:Rp+01_Q:Q!w^,E!/gO-p+01cO!/'c/O1g05hkQ1WQ2f!$1W$O2S:Sg011>S:T!$1j%4ZQ5\!{3%5\O4Q1WQ:SQ!sE+!xj$1!+8m%8`O4Q1ZQ:SO1S:UO3O3S:Vp+02FO2g05j4S:WQ!s8&!s=%3g05k8!u%&G!sL$lAS:X!s8'!s=%3g05mE!$>7$g05n_S:Y!$>H%2qO2S:Zg05ol!$?V0iO5S:[!$?G'g0614!$?c$O2S:\!$?U%hg062?S:]!$90-f0O4!/EV/0O4!/,6/!sF$Zg063LS:^O1O4O6!t_+Q:[f0g064VS:_!tb064Q2ig065a!$AQ4g066mQ:^g067ES:`!2b3$O7Q64Q!sm:8P!s=013!$<w-!tQ$9\S:af2O1O5i3F1dpB013FO5Q64g06:h!vP2f3!zB$000O8!s-'i3G2a0i3H1ai3I1g!$4\$3G!$4\%3H13IS:bg06<1!wG6cQ!s%$i3J2bsi3K1ki3L4code!$8'$Q00041113G2013J13K1013L1013K!t|%p!$@W'!$D4~!$D4~!$D4gbp+02ap+02`p+02_!$D4+!$DN$!$D47!$XF$p+!$m04p!%&[6!$D44b!$D4hh!$D4:h!$D4HhO4S:!/D$2:!/D$J2j!$D4af!$D4-e!$D4Ag!$D4AE!#Q[+aO2S:!/D'8p+02D!$D44f!tP&Q:e!$D4%C!#Aw$c!$D4fiO4S:f!$D70f!$D7&e!ta$!$D7WC!$D7ED!$D7~!$D7~!$D7~!$D76S:g!%bH<p!$wg:!$D,+hO2S:!%?y,gO2S:i!$D@+!%KwPp!$DcIOOS:jp!#wX$@p+01!+7=%2H!#3_+S:kg06=;Q2jQ:YQ:ZQ:[g06>WS:lQ2q!{>$fg000NS:m!ya%!~#%O2S:nO1S:o!#;_$?hS:pQ2qQ:\Q1!2uc$g06A:S:qO4S:rQ:oQ18Q:ng06B`Q2qQ2iO2S:sf0Q2fQ!t'1Q!s=$!tP%2f!s%$gg01_[S:tO2S:u!#Ap%v!tJ%CnS:w!#?Y$Q:\g00JPS:xg00WNS:yg00XkS:zg00ZLS:{g01bLS:|Q2sO1!tD$n!#<g$f1O3Q30Q:mO1O2g00]e!sE%!,'P$:}!s;$_9S:~O2S;0g01ngg020=g06EHQ2tO1O2S;!#q=%6Q:v!uQ$uQ17Q!u_'2gQ:tQ:sf1Q6gQ:sg01iAS;2g01i_S;3f2Q3HO2O1S;4!ux&!#?b&F[S;5!uZ%f6O3!#?7$GlS;6!vm%Q:T!#=',Q30!s1$g06I<S;7f1f3O2O4S;8O!-I'%O5Q!sb;SQ2gf1O2Q;7!,nM$O4O3S;9n!+~R$0020000i3M1pi3N1si3O1z!#@6%M!#@6&N13Oi3P2r2i3Q3ret!sG&P!sG'M13QpB013PS;:O5!sf22013IQ!uTAQ;7Q;1g06JM!tr';!#4h$L!#4h%3M0!,$d$LQ:]Q8N!$F]2M!#E>0!s9'1ZQ!#E<$S;<O6Q:bQ!#B6&!#A{E!sj$!|y$LQ:gQ!|r$KdS;=Q1RQ2u!$`B/!}+'!x[&!|^$Q!|>-Q!|1E!{n$Q!{i-Q;0Q!zE%lO6Q!vy=!vI@!#=g1N!#Hn0!s9'!vY2N!vY/!vVWNO1S;>!v`$!#ER~!#ER~!#ERgcp!#EW0!#ER+\p+02!+Tc7!$vw-p!#EWD!#ER5!+Tc8S;!#YE$!#EUN!+Tf+:f!#EE,S;!#Ym$!#Da6iO4S;!+TY2;!+TY+S;BQ!#EK@!+T\?S;CQ!#END!+T_-2!+T_'S;!#DY$!#EQ4hO1O3S;!#C}$!#ET8F!#ET+bO2S;FO4S;GQ!#EW8EO3S;HQ!#EZ1g!t\&Q;F!#EZ%!+Tx$2df3O5S;!#EF$!#E]]!+T{22!+T{&!#F}$!+T{W2!+T{E2!+T{QS;JO2!s$A!sk$!#E]~!#E]~!#E]?f0O!-&P$NS;KQ!#CbAg06LnS;LQ1KQ1c!+qb9!+sU1!s%>!sG$!/7_&S;M!+sZ,;N!+qz/!s9$O!s95Pg06MQS;QQ1KQ;PO2O3S;Rg06NDS;Sg06O0S;TQ;LQ1IQ1cQ3qO1Q;Q!s4&!sx$2O3!sF'n!sA-N!sA-:!,<I$;U!s@$MO1S;VQ;QQ;UQ;!->W$;WO4S;XQ2BQ2zg06O\S;YQ1CQ!s+@g06PI!0OY$;ZQ3SQ!'&9$mO2Q;ZO4!s8+2=O2S;[!s;2AO2S;\!sv'!sf,25!sf&S;]!sV/EO2S;^!tT1!s\-9!s\+_!s;%Q:iO2!sO61!sO+`O4!t//GO2S;a!uc7!sd-;!sd+b!s;,?O2S;c!sT63!sT+d!t8/CO2S;e!t2<7!s\+f!uA&89O2S;g!sR51o!sR+h!#gP$Q31!w|=!t3-<!s_+i!s;,@O2S;j!sT64!sT+kO4S;l!s@,DO2S;m!t5<8!s_+n!uB'8O2S;o!sR60!sR+p!w`1FO2S;q!uGB:!sd+r!t8&:h!xo82!sO+sO4S;t!s@,BO2S;u!t0<6!s_+v!t0&1oQ1BQ5jQ3U!|~$2S;w!wk6n!s_+x!#l?&S;y!#4Y$!si%1!0L}38?O1S;zO1S;{!#37+|O2S;}!#Qo:;~Q4`Q18Q1LO1S<0!tP$LQ;RO2S<1O2Q1kQ<0g06Q6S<2Q1RQ8@O2Q<1O3dQ4`Q!-<-$MS<3O2S<4Q!-<-%6R8S<5Q;RO1Q<3!sR&!#Rd%6S8S<6!#Q2$<7O1S<8Q3SQ<7Q:TQ!s?$Q;XQ2BO4O2S<9!tR&8g06SdS<:!s{&9O3dg02maS<;!#3_$TUS<<g06U]S<=g06VBS<>Q;UQ;WO2S<?O2!wF$kg06VjS<@Q2uO1g06X2S<AQ2uQ2z!{m=!s+%x!xH,>O2S<B!#4O$;uQ;vO4Q;qQ;t!zD/HO2S<!sd+lQ!{\,nQ;gQ!zs%O4S<D!}:B!#5a%S<EQ;\Q;]O4Q!#5/+_Q;oQ!#4I$S<FQ!#4?2b!z8/p!$`j&Q;dO4S<GQ!#3\+!#3A%f0O2S<HQ!~}'O4S<Ip+01mg06Y:S<JQ1BQ8!+i[%Q!{i$<K!/8%$l!yy&!+i%-2Q!v}2!ud/!t~/!t[2;w!tQ0L!tQ$Q!{1%!t68S<MO!-Az$0Q!y'$!|8'aQ1nQ<!/@W%C!ye$!xl%!th,!uX&!t,?Q!t,-4`!si2;!3QV%!t?+^Q1BQ7gO2S<N!tJ&g06Y_S<O!t\+6g06[1S<PQ;TQ!zr$[YS<QQ;UQ1BQ;WO3O3g06\DS<RQ<=!{2&3!s^$]NS<S!#Rg5!#O\~!#O\~!#O\]!#Mn2!#M3$!#LU$!#Kt4!#KJ$!#K14!#Jj-!#JY$!#J-$!#M9$2?!#6o3!s%C3}!#CD2!s$3S<TO1!0bD6<TO2O2S<UQ!#Hw~!#Hw~!#HwpQ!#;A&!#:g9Q!#Ho8;!#Hc6!,=C7!s;'3sO1S<VO1S<WO1S<X!wo'YO!x:DZQ!#Hc$<ZO2O3S<[g06^[S<\g06_GS<]!#HC%7k!#HC+!s~$!#H^8<V!#H^/40O1S<^!zD4{!tQ/_Q;QQ<^Q<_!tQ%`O4S<a!#Hr$!vb+6g!#;v$`9S<bQ1BQ88Q7gO3S<c!#?A9!vW/GQ8!0eL$<d!uy5eO2S<f!sl4GQ!#?w,<gO2S<h!#d10S<i!#@09Q4`Q!#?}'<[O2S<!/6j%<0Q!#?x$;}O2Q<jO3dQ!#?h&Q<5Q<[!#?c-!#?K4!v7$!#?K$k!#?K&Q<:!s^&kO3dg06`fS<lQ1C!#8x,!#:#$!+Nd$!#8w7!zr$P!w-%Q!w%+<=O3Q!#<&$;}Q<!wn$1BQ<`O3!s?0KO3!v:-101Q<ig06b0S<mQ<cQ;|Q<eQ<gQ2B!xY$`!-=[%!wC%n!s4'gO2O9O4Q<cQ6g!#C0$!#=o$o!v@'cf0O3S<p!s3$pg06c>S<q!#e2~!#e2620!#e2kR!#e24R!#e24R!#e2bR!#[z$!+w$~!+w$~!+w$g!#_1%p!#|L&!+w$+!$'k%!#e/7!%IA,p!%]<5p!#eC0!#e/5!+w$h2!+w$:2mO4S<r!$'^F!sP$s!#e<1<s!$'^J!+w'a2!+w'-2!+w'A2!+w'A2J!#e0+fO2S<t!$'^;!+w842k!tP&Q<t!#e&%!+w8$2!+w8'<U!#e#\!+w822!+w8&2j!t^$!#e#W!+w8E2!+w8~!+w8~!+w8~!+w87!#C',!#SFD`Q;\!#S9%^Q;_!#S1-IO2S<!#Y?&<E!#Qj2kO2O2Q;]O4S<v!s^/KO2S<w!t;7ZQ;c!#S<%xQ;eQ;fO4S<y!#R~,bQ;gQ;d!#^DG;j!sr&zQ;mQ;nO4Q!#U0+iQ;oQ;k!#\q0JO2S<{!st9!#V8%S<|!u_3l!u_%!#VM&!sW%rQ;wQ;s!#Rk&p+020!#?F$f1Q<fQ!#B,2p+01!+zD%2L!#6%-i3R2B0pB113Rf1!#>H'Q6hO3g01=aS<}Q!#>C~!#>C81o!#>C\8P!#>32Q!#>34Q!#>3bQ!#5'$P!#>3~!#>3~!#>3g!#>-,p+02c!#>3+!%ZB$!#>37!#>-K!v~$!#>35f!#>3hl!#>3:l!$BhHlO4S<~!#>02~!#>0Jn!#>0aj!#>0-i!#>0Ak!#>0AI!#>0+eO2S=0!#>0;H!#>04j!tP&Q=0!#>0%G!|'%g!#>0W<r!#=x0j!#=x&i!tN$!#=xWG!#=xEH!#=x~!#=x~!#=x~!#=xcp!#;o&!#;l7!#;21jO2O2!#;~&!#;q1<|!#ju/!#;N'g!#;N'!#=G2!#=q2o!#=q%Q!#?=+v!#jT0w!#jT%!#<B%1oQ<fp!$p9$!zI$K!#3w/!#S_$87O!-g{&8!-]4%!#tN$=1O3S=2dS=3Q=2Q<;Q17Q=!$@i$kQ6gQ;3f0Q<NO2S=4Q6h!#gr$3Of1Q87!{E$!sM'Q87!sN&5!sN$!tH&1nO2S=!1By%Q1nQ<NO3S=7dS=8Q=7!t@&<N!t@/!t%%2S=9!t@11n!t@4!t,%:!t@%!|E+!u1+1!sn%;!sF&kQ17f2f!uj$<!#4y$S==!s>&1f0O3S=>!sd,2f1O2S=?!sd$S=@!#>[%=@!sX&3f2O3S=A!s>%g06d!-ur%f!-@P+0012!s-%!#><$R!s+$SS=B!t}&==pB1!s>$1!s>$Cf0!uO%!tu%D!w}-nO3S=E!-rH1p!-sC$S=F!-rK@2V!-ok%=GO2S=HO!-rK,=FO1S=I!-m{2=GO1S=!#fJ$3S=K!-rKB=FQ=I!xf&=IO2Q=H!-rK%=J!-rKU=GQ=J!su'J!-rK$p!0SA$Q=K!-rN=2W!ua'LO!-r+,=LO1!-rN,p!'<s$S=M!sK0M!sK%!-rQG2Y!-rQ,=NO!-rQ0!s7$!w&&Y!s7'S=OQ=NO!-rQ+=N!-rQ-=O!-rQR2Z!-rQ5!#;o'TO2S=P!$p2$!uZ%=P!-r^18!/Y}$O!#=r+0!-rTKp!&NA$6!t+'!s6$O!-rZ/p!'5X$!-r]?2]O2S=Q!-r]-=QO2S=R!/kM8_O2S=S!-Z-$=T!s~2!/^8-!4Nu'!-r`'=SQ!-r`-!sl&O2Q=T!-kK0!s@&!/j{;`O2S=U!tR&VO2Q1uQ=V!-rm3!sI&!-rm2:e!s`&W!uh%=W!-k>3!sI&!-r`/;F!-rS6!s<'!/jG7cO2S=X!sG%=X!-k>1!s?&S=YeQ=Y!/j=$2E!x?%!/j#,2FQ!/j#02F!x@&!xO&!s5'!v_-!s=,Q!/it32G!s?$S=Z!vV&Z!y70!/it$!sK&Q!/ii32H!sd&!/aJ%=!/aJ3!sK,!-rn12!-U`&!-rn1!s>'!-rn02J!s<$!s0$!-rn3!sC&S=\eQ=\!z40iO2S=!/at&!/eI3jO2S=^Q!-rq-=^!}9&Q1l!s3,!zL0!s;%!/eI;kO2S=_!sJ$S=`!vt&`!~70!zL$!sI%!/eI;lO2S=!-~m$S=!0LA%=b!zY4!sI&!/eI8!sb$!-H8%!zf1!s<'!/eI7nO2S=!%w/%=d!zf3!s?%S=eeQ=ep-0!-pQ&Q!-pM'!-n~$!-nzC!-b7?9Q!#Ab%S=f!/M%/Q!/J_+FFS=g!sk7f2O6S=h!-bN<i3S4__p!-Xb$Sp-0Q=Ef!4cy%pB113Sf0Q6kfQO2S=!-[B$bQ6k!-[R~!-[R3i3T!/:0$5!-[?$Ti3U!s7&!-[J$Ui3V!s7&!-[U$Vi3W!s7&!-[`$Wi3X!s7&!-[k$Xi3Y!s7&!/;O$Yi3Z!s7&!-\/$Zi3[!s7&!-\:$[i3\!s7&!-\E$\i3]3z4!-\L$]i3^3H!s3&^p!-\k3!s+$R!uG%!s2;!#K&$3RQ!#\<'<3O3Q!#G,:=4!sF$!#F{8=5!sc&!#FP9=9!sc1!#FF/=:!sc%!#F;1=;!s=%3OQ=<!4j7'=j!s7$>O!#^D&=?!sM$S=!/KK%Q=k!sH$A!4l++6d_!#ElCP!s+$QS=l!tV&=jpB1!s>$1!s>$mQ=D!t#$EO1!$3m%<<Q<=Q!$9c%LQ;UQ3t!$GT%3t!#D`$!~2$oO!$4-&1Cf0Q89!$3V&S=p!sq&7g!sH+Q<<f0Q!s[$!sP,!$5/5=o!#=L$pQ4`Q!$D$%!sG,<N!sG&S=qQ!$4&$!s6$!#KN$CQ=q!t+$e!tB+Q7g!tC,e!$4E$e@S=rO6Q!$4X&Q!$4S'=nO!w;$sQ!$4Q'!s9$!t,+sQ89Q1CeO3Q!$4^7!#z;~026!#z;kX!#z;4X!#c-4X!#c-b!+W_%W!#c-~!#c-~!#c-gmp+02lp!#tL'!#c-+!#cH$!#c-7!#zV$p!&=O&]p!$`s'p!#zY5!#c-5m!#c-g33!#c-933!#c-G33O4S=t!#c-1=t!#c-I35!#c-`31!#c-,30!#c-@32!#c-APQ=a!#by;O!#by331!tC&Q=a!#by%N!{v%n!#z'e34!#z'131!#c1%30!t^$!#c1WN!#c1EOQ3YO2S=u!#c4~!#c4~!#c4~!#c4;S=v!#c4BfQ;a!#c4$<wQ<x!#wd-OO2S=!#yN1ZQ;e!#w^$=x!#cR1!1V_%;bO4S=y!so/QO2S=!#df7ZQ;^!su&{Q<uQ<E!s^/MO2S=|!sX4!#|-$S=}Q;gQ;_O4O4S=~!#z]Dq!s^%>0Q<{Q<|O4S>1!t;,NO2S>2!s[4u!s[&3Q;oQ;r!#z~0PO2S>4!t=:m!s`&5!vF3!z=$Q;iO4S>6!ss,LO2S>7!sg&<zQ;wQ;n!#ep$S>8!#{9$6Q<hp+025!#eu%R!$CEA!s//!$e6?<W!$?B%>9!$?z3>:!s95;!$C0%>;O2O3S><Q;SQ!$dc-1{O1S>=!$Bk+!sl$!$C-8!tB$2O3Q=nO4S>>!$BL&!x:;!s+%f!xm$!zx/=wQ!z7$=zQ!x~'>8O4S>?!vZ%!$By5GQ;zO1S>@!uQ,AO2S>B!w+8!$B&1><O2S>CO!$B&0<hO2Q>C!$B&2><!$B&@!um$O4O2S>DO!$B&,!s^$>D!$B&$fFS>E!yc$CQ!$YhJnQ<H!vF%>7Q<zO4Q>4Q>6!{-/RO2S>F!sW&>1Q!{n+>3!w'$!{]$S>G!|rE!#3R$S>H!w[/!sE%=x!|Q$b!|Q$!~m2={!|33!#c<$!~n$!~a+=}!{{$_!{{'I!{{%7Q!wu%6!wu&S!$Dx-i3_1tpB013_!#Gp$f0O5!#Gn%=vQ!y1'!x_:!$M+KG!s+-!s5/!s//!s%$3qO1S>J!z''K!|c/L!|v3!s$3S>M!}-'M!}-%NQ<\g06gPS>O!}3,40O1S>P!|p-L!}30!}N0K!sA,!$M31!tu,QO1S>R!$M1%>R!tJ%SO4S>T!}c&!vg'!$I%$;2!$I+&9Q89O3O1S>UQ!$LF7!}1/VO2S>W!$LF1>X!}BHNO2S>Y!}B2>BO2Q>Y!}B4N!}BBT!}B+Z!}B0NO1Q>Z!su$!$LA0!}:D!#4Z&!}:3>FQ!|f'!{6+!$$p$!{58pB!$M/,>U!$Lc%>B!$L|+>S!$L|,>B!$L|6>XQ<mQ>UQ>AQ<eQ>V!$Lw%>SQ!$Ll'>V!$Ll%>U!vS$!$Lb&>Uf0O3S>[!s3$[!$5@~!$5@92:!#QHk\!#QH4\!#QH4\!#QHb!+hY%[!#QH~!#QH~!#QHf!#K_%p+02op+02n!#QH+!$/t$!#QH7!$5{$p!%Qy5p!#Q\5!#QH431!#QHh7!#QH:7O4S>\!#QKF!sP$]!#QK1>]!#QKJ9!#QKa5!#QK-4!#QKA6!#QKAT!#k0'30O2S>^!#QX;S!#QX45!tP&Q>^!#QX%!$Ue$32!#QXf8!#QX25!#QX&4!t^$!#QXWR!#QXES!#QX$>_!$5f~!$5f~!$5f~!$5f^b!#<&'=wQ=!#QX/SO2S>`!sO&>H!#Dr25O2O2Q<xO4S>a!s^/UO2S>b!t;7ZQ<!#OX&cQ=|Q=}O4S>d!#F-+={Q;gQ<EO!$L`F<{!sr&eQ>2Q>3!#>-$!t}&0Q;oQ<|!#P`0TO2S>f!st:C!st&g!u_3!#|+$!#?>&!t-&5Q;wQ;i!$7D,2:Q!$L`,!#BG2p!'27$1p+02V!$L`0`2B1pB113`!$L`'>U!$4u$!$L[~!$L[;29!$L[]U!#>12[!#>14[!#>1b[!#>1$Z!#>1~!#>1~!#>1g!#>+,p+02m!#>1+ip+02h!#>17!#>+K!v~$!#>150!#>1h6!#>1:6!#hSH6O4S>!1p{2>!1p{J38!#>-a4!#>--3!#>-A5!#>-AS!$&8+oO2S>i!#>-;R!#>-44!tP&Q>i!#>-%!$U`$31!#>-W>\!#=v04!#=v&!#=@%!#=vVQ!#=vER!#=v%j!#=v~!#=v~!#=v~!#=v^r!#Rz+!#;j5!#;01!'Ro$!#;|%!#;o1>g!#Sd-!#;L+g!#;L'!#=E2!#=o2o!#=o%Q!#?;+a!#]W0w!#]W%!#<@&9!$L^$28!#<#%U!$L^5!0M'$k!s1%!$L^&9O2S>kO3S>ldS>mQ>l!$'r%>!$4;$!$Im$2Q;3f0f0O2O1S>n!$KH,S>of1Q3t!$KK-2Q;3Q3t!&?L$>pO1S>q!$JM$>rg06hBS>sQ>!$+C&>p!$'t$>t!#<i%>tQ>r!$'o'h]S>uQ>p!|Z$4Q>tQ=lQ=mf0!t0%f1O3S>v!0|=+!tF%3S>wO1!$J45OO2S>x!$J4A_!$GQ%>yO2S>zO!$J4,>xO1S>{!$E^2>yO1S>|!|_$3S>}!$J4B>xQ>{!#X1&{O2Q>z!$J4%>|!$J4U>yQ>!0>P&!tT$!$J4%KO4Q>}!$J4>`O4S>~!ud$?!0=_/?0!$J73QO2S?!0=b/?1!$J7Nb!$J7,?2!$J71!s7$1!$J7,?2O2S?3Q?!0=b-?!0=b/?!0=bS2c!$J75=Q!$<P%R!$Iz/=S!$Iz`F!$Iz1F!$Iz-=[!s~3lQ<t!$Ic-<tO2S?4!$Ic8hO2S?!0=E%?6O!$Ic<gO!$Ic2?5!$Ic/?!0=E'?!0=E1?!0=E8=]!tE&!0=E%?!0=E4!sI&!$IV2=^!s`&8!u[%?8!$A{4^!$IV4=_!$IV6!s<'!$IV-=a!$II%a!$Aa2!s?%S?9eQ?9!$II%N!$II4O!$II2O!$II0O!$II8O!$II:!1;n$S?:!vI&:!$II6P!$II:Q!sd&!5yD$Q?;!$II6Q!$II7R!$II9R!$II7S!$II'S!$II4!sC%S?<eQ?<!yr/3!}W$=!$II933O2S?>!$II/?>!$II,!s3+!z20>!$II?34O2S??!$Fv$?@!vt&@!$II3!sI&!$II:35O2S?!0>'%?B!v}&B!zL4!sI&!$II73!v3$C!$II6?C!$II<37O2S?D!sG%?D!zf2!s?&S?EeQ?E!$II^!0{>VWQ6;Q6W!06x&6!0/5'!$I7>p!$I/'>w!0fu'!$I80Q!$I/~!$I/>pB213T!s+$!u&$3!u&$3W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!$Gn:`!t--`!s8/!#F4$3`Q!#WD'<3O3Q!#B7:>n!$G',S?F!#B%2>q!#AR$?GQ>sQ?G!s='p!#B,$?H!yT&?HQ?G!s2%g06i>S?I!#Ai+?HQ=BQ=CQ>vQ>wQ!%{{~!%{{82>!#p8k`!#p84`O4Q>~!#Xu``O1S?Jp!%:M$!#Xx~!#Xx~!#Xxe5!#S/+p+032!#Xx+!#Y0$!#Xx7hp!%>D5p!#Y9:!#Xx55!#Xxh;!#Xx:;!#XxH;O4S?!,IX2?!,IXJ3=!#Xxa9!#Xx-8!#XxA:!#XxAXQ??!#Xk;W!#Xk49!tC&Q??!#Xk%V!#Xk$6!#osf<O4S?L!#X~09!#X~&8!ta$!#X~WV!#X~EW!#X~$?M!#X~iS?N!sk&!%Y`~!%Y`~!%Y`K!#X~?<x!#X~+`Q>H!#mT-WO2S?O!s[1ZQ<w!#mN$?P!#YD2!2&u$=x!#nB0!w}$Q!tO7ZQ=|!sr&RQ=zQ={O4Q!#pW'>cQ;gQ=}!$6]%?S!#p+A>!%pn%?TQ>FQ>0O4S?U!tU,VO2S?V!t&'eQ;oQ>3!tx1XO2S?W!t+:7!t+&X!ul3:!ul$>5O4S?Y!#\3+>gQ;wQ<z!u3%Z!s,%[p+02>Q>Wp!'gV$!#lD%!$8,C!s%/!$8933VO1S?\!$7B1?!4[:4?^!$7U%?^O2O3S?_g06i`S?`g06jLQ<3!%]g5!sn$!sT$a!sD37k!$7P&;U!$Ax%;!1UB%3S?bO5S?c!&#5'k8S?d!sz$CQ?ag06kh!sv$!6=:$G!0<D$?eO1S?f!t-$DQ?f!sp%gO1S?hQ?[O5!v^%!$Ap5!v''8>O1S?iO1S?jO1S?k!uv+2S?l!w=8!$7a1?_O2S?mO!$7a1WO2Q?m!$7a2?_!$7a@!uw$O4O2S?!#X>%!$7a$!s^$?n!su$!$bP&88!$bP%?bO2S?!$b:+!%nW'@!%vm$lhS?pQ1FO2S?q!sD-g06mQS?rQ?qO1S?sQ<@!s1&tQ18Q2I!s7$sO1S?ug06nXS?v!&b|%[f0!1P+'4S?wQ<AQ?sg06o]S?xQ?qQ:TQ!tC$g070dS?yQ!x<071MS?z!x<$Bg0728S?{!6@Q$7nS?|Q1Dg072aS?}f0O1O4O3S?~!~+=!s+$!$Mh%Z!~s%>cO4Q!#3N'?R!}=3;!#4'${O4S@0O4S@!$Mc,[O2S@2!~79=!#4}%@3!#5W&S@4Q!#5M'?PQ;g!#5&%!#}7C>4!sr&5Q>fQ>gO4S@6Q!#3Y'?XQ;oQ>5!#3|0ZO2S@7!sq0?T!uT3<!#3k$!uO$8Q!#4v/w!#4v%S@9!s,%:O5S@;p+02@!$<f&WQ!%wv%2?Q31!|U%!&iy%2fQ1CQ2JO2S@<Q:T!s4%f1!x},Q1Zg073aS@=O1O3S@>O3O2Q6gQ?ug074fS@?Q1R!yX-3g075nS@!z+&@Ag0776S@B!s6&C!$B21@D!#IV+21113J01!z@$qQ!{4$Q?qf0f1i3a<access_valuei3b?!s6%ed_ranges!sn$3H!$ls$13a13bO2S@EQ@B!{q%@FQ@!{|&@Gi3c6report!#L&+31113c0000Q2f!{Y%!|q'f0!$B@+?pQ1Jf1f4i3d1ci3e6c_regsi3f7c_f!s1%g4c_pci3h6c_fcsri3i!sM$svn0113d00015013e13f13g13h13i!t%+3!sKCCf1f2!sKCLf1f1!sKC8Q1CO1f1f0!sP>f0!$L80j6resul!&Q4&j!#?x%3d129S@HQ@B!#4G$@!v\%!w%2j!w%$!vn,!#3T+Q?h!|s=!s+$<z!~x,!|v%Q?WQ?YO4S@IQ!|[+?U!|81g!|8&O4S@J!~%3!~S3o!#@W&!#3z'@0!#@'0w!#@'%S@K!s|$!|d$?Q!#9\$>!#9\%[!vR/S@L!$rU:87Q?!$rU$!#8B3!#82/Q?sQ!#7u'?uQ!#7Q&Q!#7L0Q?yQ!~b'!t_%!~W1!}z&!}/8@EQ@FQ@G!{z8!xFJ!u_,g078>!#9\%ZQ87Q1WQ1EQ?gQ1ZQ1E!#3X$Mp+022Q!1H=+79KQ1RQ87Q@MO3!1HB$!#_'D!0jiBOQ=f!%%+&!#^F9!#c3%87O2f!16r$b!1}i%7sO2S@N!1}i+7sO!1pf'b!sH,OO!#l5/S@P!1}t/7s!1}t3@Q!1}t/!sh0!sF$R!uqbAQ17Q=f!1Ps+!1Q-%@S!0jd$!0l7$7YQ1BO3S@T!vBG!zq$!sq+!u'$!vO'i3k6__sat!%&F$ki3l!s6%!%&E$l!sf,!#r@$1EQ@M!#r'$!sn$eO8g07:T!yL3!0Zm$!#9Z$!sX$S@U!0V=,@VO4!|e$8Q2IO1S@WQ3SQ2Ig07;ZS@XQ@U!t1%W!|oN!#8B$!|n8!#4a/!#@[B!$]Q%ZO4Q?VQ>eO4Q@7Q@8!#>H-\O2S@Y!#3t&!#>w1g!#>w%!#?kC=z!#?k%Z!#Am&S@[!#Ap/;oQ={!sp$!#AK1@3!#?^2!1MN$!#AL$\!#5w0w!#AL'!#5R&A!#3q%@!#3q']!#?J$!#??,Q88!#?@/Q!#?;$!#?8+Q@?!~X$!sM,3Q@AQ!#>r2!#4fy!#:-:@:!uG%!#6L-!wy$!#8,0]O3i3m1opB013m!#82%?hQ1!&9Z8!t3-f0!t2IQ@]O!&9j5@LO2Q!#HO&Q?{!s+$|Q1DQ?}Q@M!#HA$g07<_Q?gO1O6Q!#Iq+!wY0g07=m!s@,7Q@VQ2OQ@U!}/+88f!tI$18!}/$!yH$!|j$2S@^!#LR$!sA&g07?;S@_!sj%O2Q@^O3eQ4`Q2J!1t:+Q!$'a%!s6%g03SiS@`!}c%!sT%1Cg02hQS@a!#3=,!&Qn$1S@b!tB&CQ88Q@bO3eO<O6i3n5ROimgpB213n!#<W+=1!#<W&<O!#<d'6!#GO%88!%//+?bO3S@c!vU$@AS@dQ88!#N\%3O6!%2G;!#Qt$!s/$O2O3S@eO2S@f!#=o'!#H>$1CO2S@g!{}&1Cf!+bR%Q1^!w{$gO2O2S@hO4!sI+!sG&?fO2S@iQ@iO4S@j!x{'S@k!%372!t,-!%3@$!tT$!sz$!s^,!%3E5@!0m1$@kQ4`Q@gQ@jO!%3E0!sG%S@l!%3E%!s6$6!tA3@l!t:,e!t^5Q7g!t_2eQ<=Q!%3\9@eO3O3S@m!%3\+!s9$!tD5m!sw$S@nQ@jQ@g!%3m~!%3m=?!$J0]Y!#p%2a!$J04a!$J0ba!$J0$`!#p6~!#p6~!#p6a!#=C@!#<:'3SQ1Cf!&Tb&!s5&!&XD'@o!s8&AO2S@p!s]2p+02dO2S@!$~#%@r!#>&,34O2S@s!t>8p!$27%@t!s_&u!t5&@O2S@v!sT6`O2S@!#Wn&!#eU036O2S@y!uU?!&XC'@z!sy,nO2S@{!t:6bO2S@!#f5%@}!v3+CO2S@~!uF<fO2SA0!s\%A!#Z8%f>O2SA!&YT2f!&[4'A3!#@~G!s\%!&_:'A!#B/,oO2SA5!t]6cO2SA6!sW&7!vM/3O2SA8!u><gO2SA9!s_&:!tJ&?O2SA;!t`3!&b''A<!wX15O2SA=!uC>p!%S-%A>!sg&?!s>%Q2}O2SA@!sU6aO2SAA!sU&B!w\+BO2SA!t3=eO2SAD!s\&!&'$%f=O2SAF!uD3!&b-'AG!#C{&!#xG'6!#xGh<!#xG'?L!#x7F<O4SAH!#x71AH!#x7J>O4SAI!#x:_:!#x:-9!#x:A;!#x:AYQ?!0Jd;2X!#x:4:!tC&Q?!0Jd%2W!#x:$7!#x:f=!$i/2:!#x7&9!t^$!#x7WW!#x7EX!#x7$AJ!%;a~!%;a~!%;a~!%;a<AK!}h&!#]pC!#3Q$1E!#EG-!2`r$!sq$0!#J?$2!#^=,!#]v$p!#]t>!%7WE;!#u+?!s%$?e!#t\,A!%,V'SA!&um'SA!&uk4AO!#u,%AOO2O3SAP!%7d/!%,O-A!&u%-!%7\0A!%,j&@eO4SAQ!%7\5!#b:=!vs%@iO2SAR!#bE'!wPBAR!w'&SAS!w-,SATp!'@5+!%,s/!#t|+SAUO2SAV!wS8!#u#1APO2SAW!#u#1?lO2QAW!#u#2AP!#u#@!v7$O4O2SAX!#u#-!s^$AXO3dQ>EQ@gQ@g!%,e8@1!#Vt+!zX837!z^$C!3J&$SAY!#q4;!#Xq1!se$g07ALSAZ!sj,SA[!#}6%!#Yj%9!{4'@Q!v_%!#So7p!%6c$@nQ@j!%6c,AKQ!wf'!wD:!%6cH!%@P:!%6c-!xb%!#}o%SA!#}x,SA!#}t3!s$3SA!#~+&A!#~+$A_Q<\Q!%6V'!#}z-A]!{}0!|@0\O!%6N8GQ4!t:-`!%6K%A`!t:%aO4SAb!|R&!vO'!%6K1!#Q{$3O1SAc!%6K6!uu%jO1SA!&\H'SAeO2SAf!#sG1Ag!{oH_O2SAh!{o2AVO2QAh!{o4!#}pA!uT$!{o%i!{o0_O1QAi!%6SA!{l%AS!{;DAR!zy9!%6S$!zx<!%6S'Ac!#X%%AV!%6S+Aa!%6S,AV!%6S6AgQ<mQAcQAUQ<eQAe!%6S%Aa!%6S+Ae!%6S%AcQ!%6S-A!&\7$Aj!s3$j!$w8~!$w8:C!$EAke!$EA4e!#T>4e!#T>be!'9-%!#T>~!#T>~!#T>y@oQ@pQ@u!#MV-8O2SAk!sS1!#LC,l!#Kp'lQ@vQ@!%RC03:O2SA!',B0!#RV,32O2SAnQA1O4Q!#R-=jO2SAo!t6&pQA2Q!#Qd@A4QA8QA:!tX/7O2SAq!t1<kO2SAr!t1&sQA;Q!#PW29O2SAt!vZ7!sm-mO2SA!%+s%AvQA@QAEO4Q!#O|'A?QAFQ!#O<5:!#O<h@!$H]:@O4SAw!#OOF!sP$x!#OO2x!#OOJBO!$H``>!#OL-=!#OLA?!#OLA]!$[I+!x,$y!#OY;\!#OY4>!tP&QAy!#OY%!%'_$3;!#OYfA!#OY2>!#OY&=!#9Z%!#OYU[!#OYE\!#OY%z!$zj~!$zj~!$zj~!$zj]!$yd%Z!$/E%XO4Q!#yU+!%`V3>O2O2!$9k$A{!#3m,2^O2SA|!#3m8>F!#3`%}!#zu-!sE%?TQARQ>0!#LC$!%cXD>`!sr%B0Q?OQ?P!#z>-@3!sr$H!#5W/2]O2SB!#Au1Z!uN3!'1\$!$>=3;w!#{K%!#B1&CQ!%9D,!#E82p+02B!#BK%_!#5f-i3o2B2pB113o!%9D'Ac!%9D~!%9DBB!#A2kd!#A24d!#A24d!#A2b!-`u%c!#A2~!#A2~!#A2~!#>r$!#>e'AsQ@vQA7!{n$!#>:1!#@U-1O2SB2!#>%$!#@U'A?!#@7H!#A5&!#mL&Ap!#?d,!#BX1AlQA@Q@r!#?9-@u!#?999!#?9h?!#?9:?!$`pH?O4SB3!#?61B3!#?6JA!#?6a=!#?6-<!#?6A>!#?6A\!#?6+8O2SB4!#?6;[!#?64=!tP&QB4!#?6%Z!#?6$:!#?6WAw!#>~0=!#>~&<!tN$!#>~WZ!#>~E[!#>~$B5!#>~~!#>~~!#>~~!#>~]=!$`j+!#=#,@\O4Q!#<d'!$8i1AR!#<D'!#3f+A~!#?^+A{!$:50w!$:5'!#<t$B!%9x%A!#<[%^!#30/!#Vv$?fO!%1q'f!%9x%@iO2SB6O3SB7dSB8QB!&>l&B6Q>of1Q?f!%9S3?f!$/u$B9O1SB!&^$$SB;Q>sQB;!sP&B!&?G$SB!&]k%QB<QB;!s2&>uQB9!$v^%B<!%9I'!s~$f1O3SB=!%9I+!t<%3SB>!%9I7XO2SB?!%9IAh!%9I%B@O2SBAO!%9I,B?O1SBB!%4p2B@O1SBC!{>$3SBD!%9IBB?QBB!w/&BBO2QBA!%9I%BC!%9IUB@QBC!su'C!%9I+TO4QBD!%9I>iO4SB!3Vv$BF!%8|-BFO!%9I2ZO2SBG!sK0GO!%9IMk!%9I,BH!%9I1!s7$1!%9I,BHO2SBIQBH!%9I,BH!%9I-BI!%9ISlO4SBJO!%9L2<t!%+S%4!%9L/?5!%9L`O!%9L1O!%9L-?;!s~3lQ>i!%9L->iO!2Oh8!#?`$K!%5~$BLO!%9I3>^!%9?1BK!%9?/!sb&O2QBL!%230!s@&!%9?2?!3G\$SBMO2Q1uQBM!%9?3!sI&!%9?2?>!s`&!3B~%B!3B~3!sI'!%9?/??!%9?6!s<'!%9?-?A!s:%?!2Ky1!s?'SBOeQBO!%9?%W!%9?4X!%9?2X!%9?0!3F$%BPO!%9B2X!%9B:!3Ej%BQO2SBR!vO$Q!%9E6Y!%9E:!&\>$SBS!vS&S!%9E6Z!%9E7[!%9E9[!%9E7\!%9E'\!%9E4!sC%SBTeQBT!%9E/;O2SBU!%9E:<O2SBV!%9E/BV!%9E,!s3+!z80V!%9E@=O2SB!3BW$SBXO2SBY!vw$X!%9H3!sL&!%9H;>O2SB!3B6%B!&_j%B!3B64B!3B6=3?O2SB!3B67B!3B6=3@O2SB!&_@%B!3B62!s?&SB^eQB^!%9H~!%9H69Q!#>4%SB_Q6;QB_!%9SZB>!%9S~!%9S~!%9SSo!t--o!s8/!#Du$3!#qd+!%9S$!#Aj1?F!#Aj2B!&YD$SB`Q>sQB!%:;&B!&y@$SBa!yH&BaQB`!s2&?I!#AW,a!%97%B=QB>!$G|~!$G|:G!#Xh\;A!#XX2iO4QBE!#XH`i!'FX%!#XH~!#XH~!#XH~QAl!#oS-<O2SB!%u;1!#oM+3!'w^'BcQ@vQ@u!#a`/!#6V$d!t31zQ@yQAp!#rG7@!%uA%Be!#Y%HqQAs!t>/;O2SB!%uO1ZQA5!s|&g!#r,6=O2SB!$ny7ZQB!uT'iQA@QA?!#qx/v!#Ye9>!#YehD!#Ye:D!#YeHDO4SBj!#Ye2j!#YeJF!#YeaB!#Ye-A!#YeAC!#YeAaQBW!#YX;`!#YX4B!tC&QBW!#YX%_!#YX$?!#qhfE!#qh2B!#Yh&!'Y/$!#YhW_!#YhE`!#Yh%k!#Yh~!#Yh~!#Yh~!#Yh<!~96!s+->g!#Ye'@YQ@5O4Q@!&Vn3>f!~g&l!#oN2BO2O2Q?XO4O4Q@!#qf9?V!se&mQ@7Q?TO4Q!#r9'A}QARQ>e!#5B>!so,O!so&nQ@2Q@3!#qM-_O2SB!+0'&B0QARQ?PO4O4SBpQAA!sw9>b!sw&q!uO3CO2SBrO2Q?RO4SBs!#\k,ZQ;wQ>c!#5P&SBtp+02GQAfp+02F!#\2%c!$<IS;!$<F6!s;-7~O1SBuO1SBv!$9Q'Bw!$<22!s$3SBx!$<B%Bx!#Z,$yQ<\Q!'r#'1cQ6HO1SBz!$</+!s|$!$EI8Bu!$<J;8!tB-{!$<J%B{!tB%|O4SB}!$<J%!vP'!'mr-Br!'qu$B~!$Dr5!$?]-!'qh5C0O2SC1!s_6!$<s,C2O2SC3!$<s1C4!w{8!$<s1ByO2SC5O!$<s1fO2QC5!$<s2By!$<s@!u}$O4O2SC6O!$<s,!s^$C6!&LHS!%Db$!}y$B1Q@ZO4QAAQBsO4QA6QBp!|eEW!{l%C7!~b5Bl!|X$!~?8Bm!|D3DO2SC8O2!~C5;w!~C+!#eJ$H!$>K$G!w@&d!$>K;!y5+!'t%,Af!$>V+B|!$>V-f!$>V6C4Q<mQB~QAeQC0QC2!$>V%B!%s~&C0O2!s1'2!$>^%B~!$>^/!tU%C!'y[$f0O3!tm$!sA-!u{+FO2SC9!sN,!#||~!#||9K!#K:\<s!#K:2m!#|l4mO4SC:!#KM`m!#KM$l!#KM~!#KM~!#KM~QBc!#Hs-@O2SC;!}m3@s!}m&<Q@vQAl!#IO0BO2SC!$f/0@zQAmQBe!#KC7An!st&>!#KCGBfQBg!t>/?O2SC?!s|48!s|&@!#KC6AO2SC!#=19A=!s`&BQA@QAv!#KC-Bi!#KC9B!#KChH!#KC:HO4SCC!#KFF!sP$D!#KF1CD!#KFJJ!#KFaF!#KF-E!#KFAG!#KFAe!#`>+!wx$E!#KS;d!#KS4F!tP&QCE!#KS%!,>1$3C!#KSfI!#KS2F!#KS&E!#9L%!#KSUc!#KSEd!#KS$CF!#~=~!#~=~!#~=~!#~=]!%8D$!#KV$wQBlO4Q@!$3N&C7!#?V%C9O2Q@5O4SCGO4QA0!#3I8@!%]U%CHQA|QA}!#@P-BmQARQ?TO4O4SCI!#AZC@!#XZ%CJQBoQB0!#B;$!sr&nQARQ@!%_?$AD!sg9?Q!sg&K!#Ak2GO2SCLO2!#CA'!s|&qQ;wQ?R!#Ak-K!$>,'C1Q!#FJ2p+02J!#B,%g!$>,0p2B3pB113p!'v,+!#@C0EO2SCM!#HQ$CN!$>H~!$>HBJ!#@J]~!#@J2lO4QBJ!#@7`!/IU%k!#@7~!#@7~!#@7~!#>C$!#>6'C@Q@vQAs!{p$!#=p1@zQAt!#=_$!#?d'Bi!#cpH!#@D%!#d{'C>!#?5,!#AP1C<QA@!#fF$!#>o+c!#>o9A!#>ohG!#>o:G!#c4HGO4SCO!#>l2O!#>lJI!#>laE!#>l-D!#>lAF!#>lAdQB]!#>_;c!#>_4E!tC&QB]!#>_%b!#>_$B!#>_WCC!#>O0E!#>O&D!#=q$!#>OVb!#>OE!2w`$SCP!#>O~!#>O~!#>O~!#>O^P!#X++!#<g5!#>O%MO2!#<o9CK!#Xd-!s^&qQAR!#<I'!#3}+CI!#?S,G!#XS/;w!#XS%!#<y&JQC1p!+;i$!s-$f!#3G/!'tz=!$>9$!#<g'HO2O2SCQf0O2SCR!'u7@!sb%CL!$&C$2SCS!sV$g01<0SCTQ17QCQ!t</f0!sO&U!t#/0!tG$g07Ai!s0'C<!s0$!$=y5]O2SCV!$=y2C!4sM$CWO2SCX!$=i-CVO1SCY!$982CWO1SCZ!{A$3SC[!$=iBCVQCY!#Z2&YO2QCX!$=i%CZ!$=iUCWQCZ!su'Z!$=i+YO4QC[!$=i>n!$@L%C\!$=A-C\!$=f3_O2SC]!sK0]!$=fM30!t7'^O1SC!st$`!$=l1!s7$!$=l-C`O2SCaQC`!$=l,C`!$=l-Ca!$=lR31O4SCb!t[%cO1SC!$:z$!&P@%!'gY%!u\%=_O!'sD0!'fR%O!$=zH@NQ@PQ@QQ@R!$>-5V!$>-1V!$>--BP!t23lQ?C!$>--?C!$>-1B!4_P%CeO!$=y3?D!$=y24!$=y0!4^y'Ce!$6g1!4^t8Ay!t;&fO2SCgQ1uQCf!$=|3!sL&!3f\:3:O2SCh!sp&!-W{%Ci!$6Z3!sI&!$>1/BU!$>16!s<'!$>1-B!'tU$QBV!$6@2!s?%SCjeQCj!$>1%^!$>14_!$>12_!$>10!s5'!$>-1_!$>-:`!$;o$CkO2!vV$k!$>'6`!$>':a!sd&l!vM&l!$>'6a!$>'7b!$>'9b!$>'7c!$>''c!$>'4!sC%SCmeQCm!$>'/BO2SCn!$>':CO2SCo!$>'/Co!$>',!s3+!zB/!s;&!$>';DO2SCp!$;U$Cq!vt&q!$>$3!sI&!$>$;EO2SCr!sm&s!v}&s!zL5r!$>$=FO2SCt!$>$6!s<'!$>$7GO2SC!40N%Cu!zf2!s?&SCveQCv!#8_&!3fX07KQ7H!4S;3Q!3d]1!4Q`%1!3cs/2O2SCwf2!3c[O!$>[?X!3Y29!sr:!4Cd`7\!t<$Z!3ZHI!%sXE!4?&+Cx!3`jDSQ!%pl'!3YI&!3Y9F!x5'_Q1af0!&jp$Cyf1O!4:%&1O2SCzQ1_f3!-CN-1nf3!sJ$f3Q@O!#:%2!s++!3U{'!#AE$!~/$kp!,Eq&Rp+02^O!43>$!46]'np!%%}%C{!-h}$2j!t1&!$B]~!$B]ii3q!'vA%!$BP$qi3r!s7%6!%tb$!42[$!$C#;O!{m$|!#Ef,p+02!$V@$SC}!#[z$=BQ=C!vp%J!+9j&C~!#8x+J!~R$SD0!#E@5`O2SD1!#E@%C^O2SD2!#E0-D1O1SD3QCaO3SD4!#DpBD1QD!$_d&D3O2QD2!#Dp&_!#DpV^QC_!#Dp&_!#Dp+\O4QD4Q4fQC!5R@&nQCd!#DK1bO2SD5!#DK-D5!#DKN3!$[3,D6!#DE1D!$#-%!#DE'D6O2SD7QD6!#DE,D6!#DE-D7!#DES4!&mV6d!#D</d!#D<1>^!#D<N!#D04W!#D01W!#D0$BR!sv1l!#CE'!#D$%D!#D$$Cg!sN056!#C3'!#Cm'Ay!#Cm/!#Bn%O2QCf!#<Q0!#C0&!#Cm-!#Bp$uQCi!#C_3!#Bp'!#C_0!#B]%SD!&lv%D!&lv4!#C$3!$UE%!#CR5V!#CR5W!#CR%W!#CR2!s?%SD9eQD!&lv&_!#CR4`!#CR2`!#CR&Ck!#CH3`!#CH4!#BU$uQCl!#C;6a!#C;:!#B@$SD:!v6&:!#C;6b!#C;7c!#C;9c!#C;7d!#C;'d!#C;4!sC%SD;eQD;Q56!#B7+!#C-&Cp!#By0p!#By&Cq!#Bq1p!#Bq4!#Aj$uQCs!#BY4r!#BY7!#AJ%SD!3jK$QD<!#BL4t!#BL4!#A`&!#B?1u!#B?=HO2SD!&o8$SD>QD=!yV2!sB+?eQD?p-!9fa$!$YG2!3~g-!#B&71O2SD@f1!4#N2!s4'!#B6CZ!3xkfK!#@N&DA!$Z'+!+7+83O6SDB!#@CH!$ZN$!#:0$17!#Ys$3SDCQCzf!vl&!s++!#?f%!+7K%p+02lfQp+02S!-3<%!$Zt~!$Zt~!$Zt4p!t--p!s8/O2!vT$pQ!#?8$CN!$Zt$!#^|:CR!&mI,!#^]2CS!sc%!#^E4CU!s]/!#^;$Q!#@W,C}!tE&lQ=mQC~Q3OQD0O1!$[4~!$[4:O!%4vj31!%4v3!s9$Cb!#ud_31!#kc$0!#ud~!#ud~!#ud~QC<!$4M-DO2SD!#~M1ZQAk!#~G$DEQ@vQBcO!$5%/FO2SDF!t%1zQBdQC>!$[:8y!st&G!#vHGC?QC@!t>/CO2SDH!tr4!%}U%DI!$6u6EO2SDJ!v%7ZQA!%}V%DKQA@QBi!#w+-CB!#w+9F!#w+hL!#w+:L!#w+HLO4SDL!#w+1DL!#w+JN!#w+aJ!#w+-I!#w+AK!#w+AiQCr!#w+;h!#w+4J!tC&QCr!#w+%g!~G%G!$6efM!$6e2J!#w<&I!t^$!#w<Wg!#w<Eh!+oE~!+oE~!+oE~!+oE@SDM!~97!#4?-!%My+@qQC7O4Q@t!#4G3Y!~g&N!$4^2JO2O2QBlO4O4SDOQAo!#3Q9!&0?%DPQ@|QBmO4SDQ!$7S+CHQARQA}!#5H>!sr+B!%]M%DRQA6QBnO4SDSQA9!sr'JQARQB!%Nt$DTQA>!sm:1!um%!uH2KO2SDUO2QBqO4SDV!#yz+CKQ;wQ@Z!ts%SDW!#y3$OQC!{%$N!#y3%k!$[3D!$Zp1!%yR4!s8'2!$W~+DX!$X93D!,NA3SD!,N1&D!,N1$D[Q?`g07DCSD\Q6h!%p/5D!,N/%SD!$[L&!$[D-!tE$!&oK+7s!&Cc%7s!sZ%^O5SD_!%yb5!x{/!xY2!w8-!$Zx0!v,5GQ3s!u[3!ua'`O2SDaO2SDb!yQ0DWO4SDc!wb%!%qJ5!t'$?iO1SDdO1SD!%}J+2SDf!x98O7SDg!$[L/D[O2SD!%qA2C3O2QD!%qA3D!,N6A!v_$O4O2SD!%qA/!s^$DiO3dg07DoSDjQ1!+&O'!to%!$X9$DU!&DX+D^O3O3SDkQ2VQ2I!&Lz,BQ!&n<&pB013JSDlQDaQ!$\L$!&U2:D]f0!}D=!s+$@Z!#3J'ADQCKO4QA>QDVO4SDmQArQDT!~3;@x!#3}4DN!}w$!$Qz$!#3W1D!&|b3L!#40$m!$D&-CHQ;w!y&+SDn!&TO&P!vN&C3!&l~'O!&TZ'l!#9N'Q!$_U%DgO2SDog07F@SDp!&O|%!1+\%2!1-i$SDq!41P+DaO1SDr!&Z2,DsQ2OQDaQDkflQ!&PD3DrO2O2g07GQSDtQDkQDqQ1aQDqQ!&OJ'g07H`SDu!uv$k!{8'!,e#&DUO2SD!2U\$O!&Km&DqO2Q@dQDUQ;U!y$$Q<O!u&,O6g07I>SDw!s:'Q7!tv$!#d@$!sI$5O5O:g07JFSDxQDoO1O;!#M[%DMQ!|m'!|>:!$i^?!#5]4!$is7A!~D%y!s,%z!~d9!s$,SD{!#5Q&!$h5$D|g07KOSD}QD\!#506zO!$iN8v!se%~!#5I%3Y!#5I%3Y!s?$E0O4SE1!#5I%!#3n:GQ!#3^+SE2O2SE!#8t'g07L;SE4!vQ%!&U'$!yi'3YO2SE5!xl,SE6O1g07M?SE7Q2V!#[y$3SE8!#4K,E9!#4K0|O2SE:!#4K1DfO2QE:!#4K3|!#4K@!ua$O4O2SE;!#4K/|O1QE;!#4K$N<SE<!#4KEE0O3O3SE=Q2VQ!uF&!{,$<!&_O$E8Q1F!#4=5!~b0mQAr!s2'!#>70Db!#>7%!#8X%n!#=9$!~U'Df!~U2f0!~R4E9O2SE>g07ON!~O+E5Q7iQ2OQ7hQE=ft!~#57hO2SE?O2SE@Q!&[#%VO2SEAQDtQE=QE5QE6Q!}|%E=!}|,D!2a1$!}q+E5!}q/E0!}q-!sN$6Q!}l'3YQ3Y!}l,!sD$5O5O;QDxQE>O1O;g07PaSEB!u?1ft!#I|$!#cN$E!#M9%1aQ!z6$g07QmSECQ7i!z{%D!&hd%O2g07S6SEE!su&l!zz0L!zz&FQ!&]4-EGQ7hp+02DQ5Fg07THSEH!sf+EF!vv,@`Q7hO1SEIfuQE!,/m$!w%&@_!sM%O2QE?O3eSEJ!w&&EIO2SEKO:O7!7Rb$Q!|e%lQEGQ@X!sx&LO3!u3$UWSEM!tK&m!u,&!3/$$SEN!tX,7hfvQEJQEKQ5FO;!#KM$!t#&m!uj&EN!u]/QELO3QENg07VcSEO!sr+!6Fs$7WjSE!/81&N!t?&Q!sg$VO1SER!sr'Q!&l~'ELO2SESO1SETf2Q6iO6!#q@&aQ!sb&!tK%2g07Y8SEUQ=uQ!sq-ETf3!s^,!u'$=u!s^,QET!xF&g07ZFSE!5{?$!tq$PQ1aQ3Y!#43-WO2!xY,P!u9&X!sH/Yg07ZbSEZ!sH'!sC+!uz%[ESE[!#d{$QEYQEXO3!|L%!-mZ/c!#8h3!#8t:GQ7P!z_%\O1SE!&8^;SE^!#:#&!s}D!s;'7OO1SE!8l=1SE`!s51a!s,%b!#5s$cQ18!-oU$EdQ<;!~`%!s+$7!wH,>_!vQ/e!6$N&2QE^!}<%EbQEeO2SEf!#4F%SQ4S!sf-j!sf/g!x3$SEh!x6$!sL01n!xQ/SEiQ4!5b+'_Q17f!#bK$Q!s4%!5VS$:hQ1!+rm%O!5B4$!+rY&EjQEh!t'-!se-nO1SEkO2SEl!s>/ETO1SEm!#}2$!tF&!s%/a!sk0!s19!5B3&4`!tn%;F!ty+;iQ1a!ty&!#7h&!,;D&EnQEgQEl!tH`EnQ>j!w5$!'mc$jO2!|h,kg03<MSEo!$#V0WQ4W!sx:2!,9b&!x_'!vw'pQ2!+t0$6O<SEqOBQETQEm!sT&!v_$!|A&TQEmO3eSErOBQ@OQ@!#8G&!xj%!sK$!s=$!sK$sO<f2O4QEi!yV'n!yo$!#3K+>_!#t+%SEt!y3>Ej!sV$nQ=6QEe!s_&Ek!xGbEnQ>_!{t$!v}%_!v}0QEqOBO<f4O4QEt!u7$!$:g'ap+02T!#4/%uO2SE!6Qr%QEuQERO2SEw!{Z&x!#\g$!sG/26!#:k'SEyg07\GSEzQEvQEx!sO0!x&/6O1SE{O2SE|!#6/&]0SE}!s]$vQ4`p-0QEv!wL$!s1%QEvO3eO3!vvAEwQE|!vecEuQEu!yE'!v-$~QERQE{Q!z]NEpQ2VQ26!sn&26O2O<SF0!z$+EsO<O6f8O4QEy!$1e5jO2SF1!%fz@3:!$LC%F2O2SF3!$2,-F1O1SF4!$-<2F2O1SF5O2O2O3SF6!$2EBF1QF4!u;&F4O2QF3!$2E%F5!$2EUF2QF5!su'5!$2E+fO4QF6!$P7=3;!ua'7!$2E-F7O!$P7%ESO1SF8!}O'TO2SF9!$3'/mO2SF:!sd0:O1SF;!$3-L>!tS'<O1SF=O2SF>!$341!s7$!wL&Y!s7'SF?QF>!$34,F>!$34-F?!$34S?!tX'@O1SFAO!$3:+Ay!$3:-Ay!$3:1!%^F%O!$3:H!$PP@d!$3F1dO!,Dz3f!$-e/!t<'lQCp!$3X-CpO!$PZ0C!'zO$SFB!sa256QCr!$3k1CtQ!$3k-!sb&O2QFB!$,K1t!$3k41lQCu!t;&CO2Q1uQFC!$3v4u!$3v7D!%h7%F!50^%F!50^4!sI&!58$73IO2SF!6-r%FF!$,f1!s?&!,DV73JO2SFG!s`&HQFG!$,f1!sB+IeQFI!$4>%l!$4>4mQ!$4>1m!$4>&!x-%!s5%SFJ!$4K3!s@%!$Pm5!6/k%FK!vl&K!xq0!$4X%!/ko%!$4X4o!sd&L!vp&L!$4X6o!$4&1!u1$3!/_O$SFM!$4[3!sA&!$4[131!sW&N!s3$!$4^3!sF+OeQFO!$Ps/PO2SFP!$4k1!sD+QO2SFQQ!$4x-FQ!$4x&1l!s3,!z[/!s;&!$Ps;RO2SFR!$3+$F!6/;%F!6/;4!sI&!$Ps;SO2SFT!sm&!6/5%F!6/54!sI&!$Ps8TO2SF!%iw$SFW!zu3V!$5]=UO2SF!6,B%FYQF!,LP2!sB+ZeQFZp-0!s%/!ss$!$5i1D@!$5%C!5fw9!$N]8DBQ6eO7!sE;!$4t94O6SF[!s[R5O6SF\!s[R6O6SF]!$Pk;d!s^;7O6SF!5&X+7SF_!$88+!5w;\!s+/!5r>'YO2SF`O3SFaQ6<O3SFbQ6EO3SFcQ6!5wJ&E^O2SFd!'C^'!%l\DEbO2SFeQ6OQFb!$RP,!$9/Fi3s4__p2!s4$si3t4__p!$4b$ti3u4__p!#l1$ui3v4__p5!s4$vSFf!zC627Q1rf1!#Q>%Cy!4zh-0O2SFgO2SF!5U%$f!s'$3Q1rf4Q1rQFgf!#B\$!s$$SFi!#R+/1af!13^%1nO2SF!0--$SFk!#R,-Fj!#<@/!$;1'!s+$s!s+$t!s+$u!s+$vSFlf!5X&$!/O;,3!5KS$p!&yj$!0=#-39!$Ud$Fm!sC$!s@&!}x'WO2SFn!sg,QFm!/[I-p!&wu&GO!5ad$b!uV2p+038!uY/!#7r%!uV/oO!5&3~!5&3q5i3w!5aM%!$=2$!t,$!5&J&i3x5cstr!sd%!tB$!$=Y0i3y3HB!t1%yi3z4dHa!s4%zi3{4dHl!s4%{!vf,EgQER!#X01!z0$pO2e!#Fn$g07]VSFqQ7g!#DU$rg07^VSFs!s8$SFtO6!sw&Eh!so%FpO2SFueQE[QFuO1SFveQFvg07_]SFwQEeQE!,|=$g07`iSF!,4M$!~N'y!s4&7rO2SFzQ3!#7<%!s-'EcO5SF{f4f3Q8v!#8i%EeQ>_!$3:%!#8z$a!t6%O2SF|!#QQ%S!sz$O3SF}Q1rQ4u!s+&!u5%F|!u5%EfO2SF~O2SG0O2SG1O2f2Q8vQF}QG1QDu!t,,!z-$!#S}$!|l$G2!t8+!#`4$!s<%3O2SG4g07alSG5Q!#PX,f!#?5$pB013_SG6!u>%f2O6Q!#a'$G4QG2Q!#`G$S!sx&3O4O6Q8vQ4uQG0Q5F!s2&F~Q5Ff!#k&%O4g07bISG7!sa%EeQF|QF{O4eO7g07cKSG8!wQ-!sA$g07dQSG9!#e^$34!#Sw%!#]m+G:QELp+02TQF{!#UG'7yO2SG;Q7if0fm!#_G:p+02U!sR&<!z6%!s>-!xj$G=!t:/!5Tb%1aQG>!#_t+G<O2!#_f4G:!xZ%G?!#_V1Eu!#_V2G@!#UQ@G?!sa,EkO2SGAQ!#^lcEnQG:QGA!#VQhE~!#Z02!#]1%!#\o,Es!#ZD%G@!#\U+!vr+n!vS$=!#68$GBO2SGC!#\XIG>!sb&!v;%D!v6d=QG=!#Tx%G=!#\[4SGEO<f6O4QGC!#\^5V!yQ&FO2SGG!x}'F!#\^$GH!xb&!5<F%!sG/2!#\^,GJQEzQGGQGI!sJ0E{O2SGK!yj%E}!sH$G!#\D%GGO!#\D&!s=$!#\DEGHQGK!vNdFQGF!vN'!ul$L!#\D%!#[[4:O4QGJ!#[[5lO2SGM!#[[A<O4O1SGNO2SG!vd$P!#[^-GMO1SGQ!#Vf2GOO1SGR!#K[$SGS!#[^BGMQGQ!uE'QO2QGP!#[^%GR!#[^UGOQGR!su'R!#[^+hO4QGS!#[^>=!ud%TO2SGU!#Z{-GUO1SGVO2QF8Q!#[Q1oO2SGW!sT0WO!$gVM@!#Yt%GXO1SG!{/$Z!#[N1G!,5-%!#[N'GZO2SG[QGZ!#[N,GZ!#[N-G[!#[NSA!tX'\O1SG]O2SG^O2SG_!tG$!#[5'!u_&BU!#[T$BY!#Dl'0!#[D[!0`#%1!#[D&f!#[D4!0Ye$!#[D5!+VN/CtO2SG`!#[G+FD!#[<5u!#[<1D=Q!#[<-!#Y^%O2!sd$!#S_-!#Yx&!#[<1!#Yn&GaO2SGbQ1uQGa!#[?3!#Y{'!#[?,F!5IE%FH!#S=4G!#[4=KO2SGc!up&!#S:/!s<'!#[17LO2SGd!t{&eQG!,p|2!sB+feQGf!#[1%!#YV&!#[1,!%%+&!#[1'!#HH$O2QFL!#Z|3!#YX&!#Z|2!#Y[&GgO2!vQ$g!xQ0!#Z|$!#Ye'!#Z|,F!&G8%F!6c86!#Y`%!#Zo2!/xZ%!#Zl32!sT2!th%!05[$SGh!s3$!#Zl4!sF'ieQGiQ56!#Xy+!#Z_&FTQ!#ZR/T!#ZR&FU!#ZJ1T!#ZJ7!#Xb&Gj!v;&j!#Z=4V!#Z=4FY!v9&Y!yf5X!#Y}=VO2SG!0-J%!yf2k!#Yz4F!6dZ%GlQFn!#Ym2!sB'meQG!$_?$!#Y^=!#V,b!#V#&7y!#9c$n!#Ut$Go!#U1/!swA!#VI$Gn!#U^'!#U\@Q!#Td%!#E6%f0!#FP%p!yx&!s;&!#QM+GqO!#FE'q!yO&rQGp!we&12X!$VH$;O!638$b!#GZ13:!t0&s!t0-!s>%!t3-t!t3,t!sN%Gs!#RZ~!#RZsp!#RO3p!#RF9!s+$!t@$3!$hy$!#R/,G;!#Jw$G:!v-,:!s9&;!v-$QFrQ!#Qj,!sZ&D!sZ-G?!sR'!$2~034Q@aQG:!$2q&G;!0$2$!#ME'5QG>!#M5%U!#M5+UQ7vO2SGu!5UL3!+=96!s523rO1!s$9SG!s|$wO1SGx!$Ek,Gyf1fr!#NB>V!t_&z!#NB'G!$7~,SG{!vY,{!#N5,zO!#N56>!#N5%|!#N5-GB!#N,-}!#G:A|!sY$D!#Mzh>QGDQGE!#L}95O4QG}!#L},!ub'!#L}$F!|[&~O2SH0!#L}J{!sb&EkO2SH1!#IUhGL!#Lu3H2O<f7O4QH0!#Lu/?MO2SH3!wB&?M!#Lh$H4!wE%H5O2Q1rQ!sG/2!#Lh,H6QEzQH3QH5!sJ0E{O2SH7!#Lh'H3QH3!#Lh%H3O!#Lh&!s=$!#LhEH4QH7!v9c?MQ?M!#IR%!ul%8!#Lh;;O4QH6!#Lh+F:!#L[%GUO2SH9!#L8'F;!#GH/GVO!#L$$H:!$$`C:!sc$!$#i$;O2QH9!#L$&V!#L$VUQGV!#L$&V!#L$+iO4QH:Q4fQF<!#K/'F=!#KU620O2SH;!#KU-H;O1SH<!#KX'G^!#J}2!'zv&7QG_QG^!#Jr-^!#Jr/_!#JrSB!#Jr%H=O1SH>O2SH?O2SH@Q!#Jr%V!#Jr/V!$#H-B!+y43!#JzW!5<a%1!#Jz&g!#Jz4i!#EO/!t<'!#}d'!sR&Cu!$#@$Gb!sN056!#}/+!#Jo&FEQ!#Jo'FFO2QGa!#C|1E!#Jg4FHO2SHAQ1uQFH!#J\4G!#J\41l!#Ie&SH!+r?%H!+r?4!#J035:!#I_'HC!#Cu2d!#J]=!}$$!%6~$SHEQH!+r82!sB+FeQHF!#J]%!#Iu&!#J]+30Q!#J]'FMO2QGg!#JS2!#Im'!#JS,!#Im$uQFN!#JF61!#JF4!#IB$!#IX$SHG!v?&G!#JS6!#I}2!#JS$!#I]%HH!#JV43!sW2!t:%4!sW&I!s3$!#JV4!sF'JeQHJQ56!#It+!#JV'!&f|,FWO2QGj!yP2!&fl5!#Il$uQF!7%a4F!7%a8!#IL%SHK!v4&K!yM5k!#JN4!#IS&HL!yM2!s?&!#}@8XO2SHM!s`&NQHM!yM3!sB'OeQHO!sd$!#JQ~!#JQ&!$[Q$HP!#JQ$HQ!#JQSHP!#JQ\vO2SH!,$7%!#J?&GrQHR!#J42<!#J4:;!sk&S!#J41;!#J4,HT!#4l%aQHT!sN%HS!#J4~!#J4~!#J4^!$Dl$Q!#mh0!s9%u!#J4:uQ4WQECQG!$c+$HU!sg-G|!s_'!#JA15Q@aQG>!#JA'uQGy!#JA-6QG{!#JA%V!#JA+V!$h<$HVQDsf2fw!#I4>W!sR&W!#I4'?M!#I4,HX!xa,X!#I4+HW!#I47{!#I4$HY!#I4/~!#I4,HZ!#C^AY!t9$1!#I4h{QH1QH2!#I496O4QHZ!#I4+!ub+n!u}&!#4r$SH[!#I1IHX!s_&!$Lbf!#Es$H8Q!$LZ48O4QH[!#I'/AJO2SH\!w9&AJ!#I'%]!w<&^O!#I'$!sG-!#I'/_QEzQH\QH^!sJ0!#I'$`!#I'+\QH\!#I'&\O!#I''\QH\!#I'F]QH`!v6cAJQA!$S$&!ul%a!#I';<O4QH_!#nm5nO2SHb!#I8%F<O2SHc!#nJ-HbO1SHdQF?O3SHe!#I0BHbQH!/_K$7QHdO2QHc!$Jj&=!#I0UF<QF!#tp&F=!#I0+jO4QHeQ4fQF@!#I0+A!#I07!}s$f!#I0/fO1SHg!#I0'H?!#I01!s7$!uy%H@QH?!#I0,H?!#I0-H@!#I0SC!%UZ5!&~^&!tp%BWO!$IF1\!#?e/!#=z%!#I+Xh!#I+1h!#I+4j!#I+9!#H\&!sR%D!x>$tQHA!sN056!#kV+!#I+'GQ!#lu-!#H@%O2QFH!#Bb1G!#I44!#HO$uQHB!#I13!#HO'!#I1,G!$ZM%Ge!#BW4d!#H~4!#H$'h!#BW1!s?&!#H~8NO2SH!%WX$SHjQHi!#BW2!sB'keQHk!#H~$!#HH'!#H~,!6?;&!#l]&!#H;%O2QFN!#I03!#HW&!#I0,!#HJ$uQHG!wy0!#I0%!#HJ&!#I0,G!1Mu%Gh!#H{63!#H{7!#H&&l!#H{44!#H{7!0a=$SHm!s3$!#H{4!sF'neQHn!yG$V!#H{2!'4p&!#lS%!'/x&QFY!yG2X!#I'4HKO2SHo!v6$K!#I-3!#HL'!#I-,G!%u>%G!%u>3!#HN45:!#G}+p!yJ3M!#H{=YO2SH!%s7$SHrQHq!yJ3!sB'seQHs!sd$!#H{~!#H{&!%3X$Ht!#H{%u!#H{Tt!#H{\sO2SHv!#H{4vO!#H{1=!#H{:<!sk&w!#H{1<!#H{-xO!#C@'x!#H{%wO!#H{~!#H{~!#H{\HV!#Hh%!#hV/!s9$HVO!#H{8HV!#H{%Ds!#H{$y!sg-HY!s_'!#H{16Q@aQG{!#H{&HVQDsO4g07e^SHz!#I$%7QHX!#I$%WQF{QE^!+eE,!8A%6GN!/0,$l!#<}$!#k_'H{f3p+01gQ6i!tW27Q@aQHX!$yb'^QH{!#JT-8!#Ce%!#I],|!tb&X!#Jd$!#mc%!$te%H}!}[&~!#n22!8k]$GTO2O!6>]0I0f4p+021!#KB8H~!#Ew$I1!z{+2!46/$SI2!tf-I3!w{+I3!#KE,~O!#KE5H|!#KE$I4!$<b1AJ!#@L$!#KM+I5!#F$@I4!sa,EkO2SI6!#KXgH|QI6!#G$hHaQ!$<bH8O4QI5!#LU+!vr+n!vu$!#35%I7O2SI8!#LXII3!sb&!v;%9!uIcI2QI!&op&I2O!$<b4I:O<f:O4QI8!$<b5Z!yQ&;O2SI<!yG'!#wb$SI=!xb&>O2Q1rQ!sG/!#Ls-I?QEzQI<QI>!sJ0E{O2SI@!#Ls'I<QI<!#Ls%I<O!#Ls&!s=$!#LsEI=QI@!vNd;QI!#mA&!ul%A!#Ls;>O4QI?!#Ls+H;!#nx&XO2SIB!#Lf'H<QG[O3SIC!#L^C;QH<!#L^&<O2QIB!#nh&Y!#nhVXQG!&BR&GY!#L^+lO4QICQ4fQG!&A;+G]!#L^73O2SID!#L^-ID!$;?ND!%{o,IE!#M01!s7$!#P'%Y!s7'SIFQIE!#M;,IE!#M;-IF!#M;SE!tR/GO2SIHQ!#MA%\!#MA/\!#MA1CE!#MAl!1a?%C{!#M72l!#M79!#L,&!sR%FGO!$oW,G!&A$5!#L-'!#M?&GdQ!#M?'HCO2!s\$!#Fn-!#L1&!#M7/!wH$IQ1uQHE!#M:3!#L6'!#M:,H!8Ei%Hj!#Fn3!#L$%!$:{8OO2SIJ!uZ&!#Fx/!s<'!#MD-FP!s:%FP!#Fh1!s?&SIKeQIK!#M4%2!#M44!6dz+QHHO2QGh!#M&33!#M&5IO!#M&$I!#M&64!#M&4H!ye&Hm!#M&65!#M&76!#EE%!#M#26!#M#7!$~Z$!s0$!#L|4!7`;%ILeQIL!y+$k!#L|2n!y+'mQHLO2QGl!#Lt1n!#Lt5!#r3%HN!#Lq3!#Km'!#Lq,Hr!u{&r!y%5q!#Lq4!y%+ZO2SI!sv&!y%2!#L{>[O2SI!th%QIN!y62!s?&SIOeQIO!$m7g!$j$n9Q17QH}O2SIPQ6:O3SIQ!#MT$IR!#MTSIQ!$i\Q!s+$s!s+$!-_x$u!s+$v!vE6!$hF-H!70=%ISQF!~\&Fk!#Dl'1!$h4I!$h15?!ss$p!+<a$!$h1/?!$h1$IT!sC$!s@&!xo']O2SIU!sg,QIT!$h12?p+02M!$h11ISQ!#OJ'>!#@z%!%N\$SI!/BW%1aQI!&4d%!uV%!#OM~!#OM~!#OMVI1QH|!u~+H|!#OE%~!#OE:~!#OE%I0O1!#Jo$!sd&I4!s\'!#Mi18Q@aQH|!#OB'~QI0!#Mi-9QI3!#MY%Y!#MY%H}!0B<$IX!6j;+!$<X%s!%0J3!9P45AI!#Mj0O3SIYf5p!-r&$!#Ml6IX!#Fp%Z!#F9%!#M_,[!y=,[!#M_+IX!#M_6I3!#M_%\!#M_-I7!#MW-]!#FdA\!sY$9!#MLgI3QI9QI:!#LO99O4QI]!#LO,!ub'!#LO$!,}Y&SI^!#LLJ[!s_&!#q~f!#Hy$IAQ!#q~4;O4QI^!#L>/B5O2SI_!w9&B5!x?&!#q9$SIaO!#L1$!sG-!#L1/bQEzQI_QIa!sJ0!#L1$c!#L1+_QI_!#L1&_O!#L1'_QI_!#L1F`QIc!v6cB5QB!%;7&B5O2!#L-;?O4QIb!#L-,f!#L-&\O2SId!#L-+gQG_O3SI!#qfDfQHg!#L-&gO2QId!#L-&]!#L-V\QG]!#L-&]!#L-+mO4QIeQ4fQH=!#K`'H>!#L-74O2SI!#qf/If!#L-,IG!#KY2!$fl$Q17QIHQIG!#KN-G!#KN/H!#KNSF!#qc6]!#KH/]!#KH2n!#KHl!1][%!t&$!s6$O!#qc,FJ!#KH4!$\i'!#K:$c!#KH$II!sN056!#oq+!#K@&HDQ!#K@+hO2QHE!#E:0!#Jf&!#K@/!$XR%Hj!#K=4i!#K=41l!#JF&SI!8le%Ig!#EE3!#Ji35:!#Ji'!$521P!#K;5!/\a%FQ!#K;2!s?%SIheQIh!#K;%3!#K;4!&hB&26QHlO2QHI!#K;34!#K;5m!v$&m!#K;65!#K;4!#J7$!#JM$SI!#An%Ii!#KH66!#KH77!#KH97!#KH78!#KH'8!#KH4!sC%SIjeQIjQ56!#Jn+!#KH&HMQ!#KH+pO2QH!#tM0!#Jq+!#KH-r!v2&r!#KH4q!#KH41l!#JQ&SIk!v-&k!y45M!#KS4!#Jg&!#KF1N!#KF=\O2SI!20f%Il!#KF2!s?%SImeQIm!#KF~!#KFVIP!#KI%!#B1$nO3SIo!#KF%p!#KFTo!#KF~!#KF+I!+,J%Iq!#KF-!#BS&1!#KF\!#Jw$p+03A!#KF1@!#KF%r!sC$!s@&!xo'^O2SIs!sg,QIr!#KF2@p+02N!#KF2qQ!#KF'?!#sj,I!$`u+I!$`u%!uS%!#KC~!#KC~!#KCWZQ!#ne0ER!u~,!#KC4IX!#KC&!&/y$2!sd+I\!s\'!#KC19Q@aQI3!#KC&IXQIYO4Q!#sZ':QI[!#KC%ZQF{QH}Q2Af6p+02;!#r|4:!st$[!#L9'}!:43$EP!#EE$!#E~+Tf?!%l{1B!%x{,O2QEUQAz!sY2@!%lv1Az!sY,!#J^+Q!%lq-]Q!%la0!4hH$SI!%1_-Iv!%3;%]!%l\1Q!%lW'IvQIuO!vD$cQ!%j6=Bk!s~/w!%j67IwO2SIxO!%j66!ts%_!ts&y!ss/z!#MN%{!#t/1IyQ!#t/2|!#H1A{!sa,!#pr$}!#MahzQI}!skdyQIy!#n<&y!#qd4!#Nf92O4QI|!#Nf,w!vB&!yr%!#;=&SI~!#NfJw!s_&!#NffBk!y0$!#KV$kO!%gJ:I~!#t-5!4W/$SJ0O2SJ!#I9$aQJ0!#N{$J!xa&J!#Hp%!sG/!#N{-J4QEzQJ1QJ3!sJ0E{O2SJ5!#N{'J1QJ1!#N{%J1O!#N{&!s=$!#N{EJ2QJ5!vKcJ0QJ!,\G$7Q!ul%6!#N~;EO4QJ4!$A{427O2SJ7!%1jAG!$`A%J8O2SJ9!$BC-J7O1SJ:!#LD2J8O1SJ;O!$de$J<!#OsBJ7QJ:!uB':O2QJ!$de&J;!#OsUJ8QJ!#wA&!tT$!#Os$23O4QJ<!%1g>H!ua'=!#Om-J!9+x$!#P@4:O2SJ>!sQ0>O!#uHMK!#st,J!$CR2J!$CR+!v}%J?O2SJ@QJ!$C]-J!$C]/J!$C]TL!#Px5!&g~&G`!#Pp+D>!#Phf!$>K&1!#Ph%31!#Ph-Gh!#Ph4F!0'R/FQO!%ec0FT!#Mu$JA!sa2!%&b%!#P{/!%&b+d!%&b&!$CV$JAO!%&b3!#Q'2!%&b%!t;$!$Ca%J!$Ca4!sI&!#Q62F!0%T%JC!uA%JC!#K$3!sI&!$el0k!#Q66!s<'!#Q6/!8xl$!%&]8!tH$DeQJD!#Q6%9!#Q64:Q!$CY1!-_\&!#O0%!s5'!#QJ1:!#QJ4!sV%!$'`$SJE!vI&!0+9$!#QW1!$+,%!#QW4<!sd&F!vM&F!#QW6<!#Q%1!u-%!02c&!#QW2=!sT2!t7%>!s<$!s0$!#QW4!sC%SJGeQJGQ56QI!+N#2IsQ!$Cw-I!&r<&Q1l!s3,!yp/!s;&!%dx;_O2SJH!#On$JIO2SJJ!v]$I!#R&3!sL&!%d{;`O2SJ!$Dv$SJ!%i$%J!%i$3Q!sI&!#vd8aO2SJ!#vd7J!#vd>bO2SJ!#Re%J!#vd2!s?&SJOeQJOQFfQ!%[I7!xh%p!'Xq$!#Mv/F!#Mv$JP!sC$O!#Mv0!{Q$Q!sg,QJP!#Mv2Fp+02T!%[I=E!#Mv,J!$ei%!#Ep,JRO!$Bb~!$Bb~!$Bb\I!%+J%!#Hp-zO2SJS!#My4I{!sM%JSO2SJTeQE[QJTO1SJUeQJUQFwQIw!%U|%`Q!%Yn2IwQBk!%Yn1!sU$O2SJV!#Cu%`!%Yn&JWQ!%Yn4JV!tO%IxO2SJXO2SJYO2SJZ!%Yn&JWQJZ!%Yn+I!$HT+B!#d%$SJ[!t8+G3O2SJ\Q!%Y^'G6!ts%!%YK,J\QJ[!#M6%`!%YK5JYQ!%YK'JX!%YK/Q!%YF$`QIwQJV!%YF&QG8!vC1O4!vA$!ub-!s+%4uO2SJ]O2SJ^O2SJ_!vW$!vZ'J0QJ0O3SJ`!vn/!#GW$7rO2SJaQJaO3SJbQ!sk%cO2SJd!s}$!t~'^!u2-]!s2,4u!~0$FO4SJeO4O4SJf!v{$dQ4u!s/$`QJcQJ!uz$!t-$!#Br&aO2Q!sY%!se$O4g07fmSJg!tg%!2+X14ZQB!2+w%B!2+w5J0QJaO4Q!2+e$Q1Wg07h0SJhg07i4SJi!%`}3!s-2O4SJjQ1WQJhQJiQFyQ!%aY4!,'z$Jh!#xT%JkO3SJleQJlg07j8SJm!u+7]!u+&]O!2-}82!7a{$SJ!#L4&b!{=%!uC'SJop!+G|&BQ1aQJn!#RJ,Jp!#Vp%bQF{QJkf1f0fkQ6iO<Q:WQ!sb&!#Vq%BQ@aQJp!#Vq%O3g07kCSJq!#Wf%!&rp$!&F+%CP!t4,O1SJrQELfkO6Q!20+&3C!s|&CQ!sC$!sw&lMSJs!sH&Dp+02fQCn!sw$!%8\-Jt!u,&dQF{!+}B&:!&o$$!s}&D!t{$t!t{&!sp'O4!sE&E!&Jh/!4gW%!u$-!#YL$1!%Wx$Ff0O2SJu!{c$Ff0!sj&F!sj0f!sj9!,{S~!,{S<k!&~GkM!&~G4!1m>43M!,4?a3!1m;$3L!&~W~!&~W~!&~W~!s8'!+ZZ,PO2SJv!&nT$Jw!&|M-`O2SJx!sq1!s_-TO2SJ!&~4%JzQ!,zz63LO2SJ!+Zl%J!/Pm0!#Bu$}!tr1!,5[,ZO2SJ~!sz6NO2SK!,z+%K!,OP@3RO2SK!+%$%K3!'$$G!sb+[O2SK4!s{6OO2SK!+\;%K!/tj-3_O2SK7!t\<SO2SK!+8W%K9!'$`6aO2SK:!tg6!sm/UO2SK;!sm&<Q!,yI63MO2SK!+90%K>!'%3-!sR5QO2SK?!sR&@!'%Q9!25Wh3!25W:3!25WH3hO4SK!1o52K!7DhJ3!25Wa3!25W-3!25WA3!25WA3EQJM!'%Q:3!25J43f!tC&QJM!'%Q$3!25J$3c!'%Qfi!'%Q2!25G&3e!t^$!'%QV3!25GE3!25G~!25G~!25G~!25G7!+]bKAl!&u&'C;!'7r$!'7e'D!10Z22!->/$!'7f%!'7Y1!#33'A!02`%KB!'7j'!+G{'DGQDbQB!+]QHB!+_%%KC!'7j&SKDQ!'7`'DIQARQBg!t[%!'7B0D!+9$3!8Ik$BiO4SKE!+0v+CBQ;wQAv!#4s&SKFp!&gh$3p+02jQ31f1!+],YGQ82!%WY:O1O1SKG!&r%%KGO2O3SKH!,qp/!'$L'>!1qc$KI!&qz3n!s?%J!+\H+6IO1SKK!+\9%KK!sG%LO4SKM!&r&%!uY'!,q]1DaQ7gO3O1SKN!%Z56!uf18=O1SKOO1SKPO1SKQ!uH%R!uS,SO2SKT!sp9D!+]#,SKUO2SKV!+\T1KW!wG5!+\Q1KHO2SK!,z=&!&r^&E3O2QKX!&r^2KH!&r^@!v=$O4O2SKY!sx&8Q<:!s^%KY!+\QSAv!|h,AQCB!zc%K!0>$-3GO2SKZ!sW&!{B2Db!{B&!|6E!+eh%K[!}z8AR!}h:KB!|33h!|3$!}i4;w!}i+!&so$l!'Jp$kQ31f2!+\t;!yp/<=O3O1!&tN%E3!+\y+KL!+\y,E3!+\y6KWQ<mQKNQE2QKSQKU!+\y%KL!#TE%KSO!$l/&KU!+\y%KNQ!+\y-KNf0O3SK\!s3$\!+C'~!+C':o!#M4kQ!#M44!1:X43!1:Xb3!/cv%P!#M4~!#M4~!#M4~QJz!~#/dO2SK]!}O3!sE+XO2SK!0Ih%K_Q@vQJwO!#ID/fO2SK`!t61!#LP,^O2SKaQK3!#L2@VO2SK!~l'c!#L2GK7QK9!tX/cO2SKd!t1<WO2SK!0Lz%Kf!#K_6eO2SKg!v]7!sm-YO2SKh!sm&iQA@QK@!#KA-K<!#J{9!1=jh3!1=j:3lO4SKj!#J~F!sP$k!#J~2k!#J~J!1=ma3!1=m-3!1=mA3!1=mA3!1=m+!x,%l!#K3;!1=m43j!tP&QKl!#K3%!1=m$3g!#K3fm!#K32!1=}&3i!t^$!#K3W!1=}E3!1=}$SKm!+Et~!+Et~!+Et~!+Et]B!+vz+DDQD!#AG/HO2SKn!~b'[!#@-2!1>5$C<O4SKo!s^/JO2SKp!#3z8Bd!#3m%qQC=QDGO4SKr!#AB+KBQDbQC>!#BIGC!#XJ&sQDHQDIO4Q!#CF+CQARQC@!#5d0IO2SK!-'B9B!#5W&u!u_3!1W[$!#Dc&!sW%DKQ;wQB!0/@/oQ!+]s&KTQ!#Gi2p+02nQ31f5!+]p0|2B4pB113|!+]p'K!+]U%!#A{$D!+Ai+D`!~x%QDaO2SKvO3SKwdSKxQKw!'h|%K!+3C$!+%V$2Q=4O1SKy!/rR-Kzf1QD`!,_}3D`Q<NO2O1SK{!+&%%!+Iz:!sV&!/sY%K|!+Ij>!t&'1nO2SK}O1SK~!,F9$L0Q>sQL0!ul'!'i{$SL!,J@%QL1QL!$0U&>uQK}!,FP%L1!,a%'!s~$f1O3SL!9pc,!t<%3SL3!'ja~!'ja;35!#E2kW!#E24W!#E24WO4SL!#E5a!-W+%V!#kC~!#kC~!#kC~!#kC+J~!#3&$L5!#3\-jO2SL6!#3V2K!0\u%L7Q@vQK!'k,1lO2SL!-c80@zQK]QK_!#E+@\O2SL!-cR%L:!#E+HgQKi!tK/iO2SL;!t1<]O2SL<!t1&=!#E+6kO2SL!']99K!+ns%L?QA@QKf!#i:7K!/Aj%L!#i,:l!#E0g42!#E0942!#i,G42O4SL!#i,2L!#i,J44O4SLB!#E0^40!#E0-o!#E0@41!#E0AO!#E0+!x1$C!#E0;N!#E034!tP'QLC!#E0%!#wX%m!#E0e43!#E0140!#E0&o!t^$!#E0WM!#E0EN!#i=~!#i=~!#i=~!#i=_DG!#E&'KpQKqO4QK!'_u1ZQC!#u;%LD!#BM130O2O2QKBO4O4QJ!0y37ZQD!-og%LEQKnQK[O4QJ{!t24!#vk%LFQDbQD!0MF%SLG!#E/ADJ!s^&HQKtQKuO4SLIQK=!t-4!-qr%LJQARQD!-a?$LKQK5!s~:!0oj$SLL!uj3!$Le$KCO4SLM!#6f+KO2SL!w5'KsQ;wQDI!t4%O!#EL%35QKTp+034Q31f;!#j<A!']l@!s>A;Q!:n0$!#gO%LP!s3/Q!s3,!s9'R!s95S!#k%%LSO2O3SLT!0wX0d!'^#+!sd$!'^#,!sA/Q!sA,!2]0$LPO1SLU!'^1%LU!t'%VO4SLW!'lT/!xh/L!#nT/Q1aQIJQ5j!>yy$LXO2O2SLYO2Q!w1/!#j^2GQ!#k'+O2SLZ!wP5!#jE1LTO2SL[!#jE1KTO2QL[!#jE2LT!#jE@!uU$O4O2SL\!#jE-!s^$L\!-fV%!#AC$!#jHIDI!}s+LNQKsO4QK5QLMO4QK!+{l&!{s/LJ!|j$KO!#NpFD!-EO%L]!~x'SL^!~{,LDQAR!~X'<!++C0L!#uV232!|B%[O4SL_!~\,LF!|5$!~K&!x#%6Q!w`%5Q31f<!#jB23_!/4&$p+03O!'a,+LVO3O3QLYQ<R!sA%;U!s;%5g07mUQ1Rf!%Gl%IJQ2_f<!$]q5FO2SL`!$]qA!1bg&LaO2SLbO!$]q,L`O1SLc!$Y=2LaO1SLdO2!{Q%!%-fCL`QLc!#P_%LcO2QLb!$]q%Ld!$]qULaQL!%zE&!tT$!$]q%BO4SLfQLe!$]t/L!uT&gO1SLhQ1!$]<&L!&|g$Li!$]d/HO2SLjO1SLk!sQ-j!sQ%l!$]jJYO4SLmO!$]m&LnO2SLo!$]p/L!$]G+!v|%!sK%pQLn!$]p,Ln!$]p-Lp!$]p'SLq!$]sJZ!$]s-SLr!tA$!&^J+L!:Rw&F!&DV%Ho!#DS'000SLt!+Q#L!$V^%SL!/Pf%!s9$O!%zB23!1b^6SLvQ4lQI!+OG%Lw!sX&IUO2SLx!$^-/J!&CO$SLy!sj3zQ56QIs!sE&{!$^4+JHQ!$^4-!sh&O2QLy!$WB+SL|Q5;!t,,}!$^:2J!--c%L~O2Q1uQL~!$^:/SM!$W;$!sL&M1!$^@2J!-,~$SM2!#IH$M2!$W1/SM3Q5B!sL,4!$^F/JN!$^F2SM5Q5D!s?'SM6!%{78cO2SM!0Aa$QM!%Q{'SM8!$W3%!sB&SM9eSM:QM!+R<%3!$]D$SM;!$^b/!1bZ23!1bZ03!1bZ2SM<!$^e%!s@%SM=!$^h5!1b`%M>!vw%M>!y90SM?!$^k%!sN'@!$^n5!1bf%M!%#U%M!:Qz0SMB!$^q%!sN'C!$^t2!1bl3SMD!$^w%!sA%SME!$^z2!1br'3!1br'SMF!$^}+!1bu%MGeSMHQMG!'E</iO2SM!$]l$SMJ!'E?5jO2SM!-5C'mQ5:QMK!$_E,!s3+!tJ,LQ5;!s>'SMM!$_K2L!9Ux%M!%Va%M!%Va0SMOQ5>!sL,P!$_A;lO2SM!'FQ$SMR!w9&R!w92SQ5BQ!sL+T!$_G8!sB$U!$_G2SMVQ5DQ!s?&SMW!$_M8nO2SM!&#/%M!'ED'SMY!{C'!'EG%MZeSM[QMZ!#9Y&!+T%7Cw!+SS-SM\!+nf`!%}E'!9Iq&!9Fc'M]!%3Z+!+loBOg03PoSM^!s7$R!/_9&vO2SM_O3SM`!s|+a!+m2W6]O!1|J$MbQ1_f1Q4Zf!3jE$SMc!#6a,!+lb,!wG+40O2SMdp+03T!}W$O!9xc$b!$c?%SQ4!7/}+3oO2SMe!'~o$2!+TL~!+TL~!+TL'O!#=f$]!#Bj,4ZQI!%z0$_O1SMfO2!#UX$!;d-%UQ1Rf<Q4ZQFPQMfO2SMg!%|#,_f0O!%{c-MhO4i3}4junkpB013}!~W%!tC'<p+034QMg!t35=!t3$Q!t3$QMh!+4/%}O2!$-n~!$-n937!#hbkY!#hb4YO4QLm!#hO`Y!#\:$X!#hO~!#hO~!#hO~QL:O4QL!/Kg3Jx!#Me$MiQ@vQK_O!#e{/nO2SMj!st1zQK`QL5!#h1-L7!$R}PgO2SMkQL@O4Q!#g&'L?!#gM6mO2SMl!uR7ZQK:!u2&mQA@!#hn$!#gM'L=!#g<9n!#g<h4!#g<:4!#g<9L!8S-2L!8S-J46!$,0`!#i8$!#f~%41!#f~A3!#f~AQQMU!#fq;P!#fq42!tC&QMU!#fq%O!}]%o!#fqf5!#fq22!#fq%4!$:I%!#fqVO!#fqEP!#fq~!#fq~!#fq~!#fqA!#\#DE!#\#'J{QLF!#f;$L_O4QK!-x_&!#[31Db!#[3%!#\#CKZ!#34%n!#]+-!so&LQARQKC!#4&+!#`a+FQQ!#`Y$O!/uJ0L!16f23!%3t$KuO4!#]r/;w!#]r'!#\9$7!#\9%6Q31f!59N-3f0!|y&>!sF%4ZQFRQ!#?g8@!sD$V!#>Z5!sO2A!sO$X!sO3!#?%~!#?%:;!#?%k]!#?%4]!$$e4]!$Fqb]!#4Z$\!#?9~!#?9~!#?9~QM!#~P-!#Ja$o!}+4]!}+&pQ@vQL:!#=t/42O2SM!/:h0@zQL6QL7!$$Q7J}!st&r!#?WGL>QL?!#?4-oO2SM!/j[3K!$8_%Mt!#?h541O2SMu!v%7ZQK!#4\$SMvQA@QL=!#?h-Mm!#?h842!#?hh8!#?h:8!$#~H8O4SMw!#?{1Mw!#?{J:!#?{a6!#?{-5!#?{A7!#?{AU!#R$+!wu$x!#@0;T!#@046!tP&QMx!#@0%S!~T$43!#@0f9!#@026!#@0&5!t^$!#@0WS!#@0ET!#@0~!#@0~!#@0~!#@0bK[!#@0+vQLEO4QJy!~t4!-1}%My!#>`2!#e9$LFO4O4QK!1N89Kp!se&zQK0QLD!#A4/]QDbQKq!#A$GLN!so&{QK5QLLO4QK!#Og&MnQARQKs!#A$7X!#A$8!tp,!+{#%M!2sz237!uW%J!#x9/HQ;wQKu!#A9-;!#A9%:Q31fA!#A91!#@H'CQ4ZQFn!#@H+!#ut5OO2SM}!#utA!16O&M~O2SN0!#ut-M}O1SN1!#q>2M~O1SN!{b%3SN3!#utBM}QN1!#t}%N1O2QN0!#ut%N2!#utUM~QN!$cI&!tT$!#ut%KO4QN3!%Tg>`!ua&N4O!%T<,N!s;$!#u{/QO2SN!,Gt/N!,GtO!16L-N6!%Ta1!s7$!#uo-N6O2SN7QN!,Gt-N!,Gt/N!,GtT!16L6!%K`&LxQ4nQJJ!#:6'0!,G\N3!16<13!16</M!%Sj2!2Y-,3fO2SN!:I`%!sU%N8O!-{{9hO2SN9!#qp$N:!s{2!#m{-gO2SN!:I]%!#uf'N9!#uf/!so&O2QN:!%N&0!s@&!#u`2MI!tH&<O2Q1uQN<!#u`/Q5>!sI'!#uZ2M!#ut%N=!u[%N=!%Me3!sI&!#uT/L!;DG3Q5D!s<+!#uN-M!%X;%M!&#+2!s?&SN>eQN>!#u;%!16I43!16I23!16I03!16I83!16I:3!16I%N?!vI&!#{E0!#u/%!16I:3!16I%N!%uA%N@Q!%Tt5!16I73!16I93!16I73!16I'3!16I4!sC&SNAeQNA!yu/42O2SN!:K4$!#to443O2SNC!#to/NC!#to,!s3&SN!'fR1!s>&!%U9:44O2SN!:JD%NFO2SNG!vz$F!#t|/Q5>Q!sL&!#tv:45O2SN!%V'%N!@'j%NI!zR4!sI&!#tp74!v9$J!#tp2Q5DQ!s<'!#tj647O2SN!#wP%NLQNK!zo2!sB+MeQNM!sd$!&$K=!#t8H9Q17QLXO2SNNO3SNOQ6;Q!#sa%GQM_O3SN!:zn+!#sQ>SNQ!ta$!uM%af0!s}$Q4Zf!4y;$!uC$!sN$R!#s6-9O2SNS!&r1'!se'!sG,8O2SNT!tr&UQ4ZQNT!sw&!#s8~!#s8~!#s8'!ue,HM!vM'QHM!uU&!$]D%4ZQHq!%Ld$17!#@^%Ff0!#s-/!&ok/!#Z6%Of1!t$$q!vZ&V!$]`$!sf$EQNV!sg02!sg1!tI,IM!tI,]Q1Rf!~^$?f0!t4+!%UE$!u6%SNWf1O6!sQ&Fp+03>QNW!sw0N!sw+:W!%O%1f0QIlO!%O?3I!%WI%3>!%O20p+03^fHO!$`=&J!tX$N!tX&Xf2O6!t25QNXQINO!%PL83!5cH%!s3'!t=4]fG!%L0~!%L0;3!/YIk3!/YI43!/YI43!/YIb3!/YI$3c!$_k~!$_k~!$_k~!$_k+M!,KF%NY!#[p-7O2SNZ!#ND3!0B'%N[Q@vQMt!#\L09O2SN\!t:1zQMuQMv!#^@7L!$P^%N]!#^@G!#_C+ZQK!/dU%N^!tO/6O2SN_!t54!0Ez%N`!#^Q68O2SN!4#S9L!%K'%NbQA@QMp!%Iv@h!/'D&N!-DL94!/[Ah4!/[A:4!/[AH4?O4SN!4XL2N!4XLJ4!/[Aa4!/[A-4!/[AA4!/[AA3\QNT!#^_;!/[444=!tC&QNT!#^_%!/[4$4:!#^_f@!#^_2!/[D&4<!t^$!#^_W!/[DE3[!$_\~!$_\~!$_\~!$_\_LL!$_\+eQM{O4Q!%Wl'K6!#[r2!,4$$MnO4O4QL<!sp0K@QK;QM|O4QK!/50&K>QDbQLH!#5I>K3QKbQMzO4SNeQ!%Zb'K1QARQL]!#^+6Il!#?`%fO2SNg!#^21Jw!u,3!/uE$MyO4SNhQK!3=\&J|Q;wQL!$UJ'SNip+03B!#^#%AQ31f!3s+H!$^G1!s%'!:/X$!s$=SNj!$]q%Nj!#]K$kQ!,<r-!$]V-8!2VC1!0vL$!sF,!@Q1%!,KD'm!,KD&m!t$%lO4SNm!$]n%!u_'!$]/2!$]5'QO1SNnO1SN!<ON+2SNp!v6'QE4fH!%hT%NfQ4WQ2^O1SNqO2SNrO1QFqp!#w2$O3SNs!#8V+SNt!$]o/NkO2SNuO!$]o0LZO2QNu!$]o2Nk!$]o@!uV$O4O2SN!+zA$!$]o%!s^$NvO3dQ!,<i/fH!%EK%Ng!$Z_+NlO3O3SNw!,<f+IUO2QNs!,<^D!|n6!$%V+K^QJ|O4QL9QNhO4QK!#<}&!{]2Db!{]&!|@<9!}b8AR!}P'!|=3U!|=&!;4`$!sq0@!|:3!/|1$!}}4;w!}}+!#g5$C!vY&LZ!,>g&3B!,>g:NtO2SNyg07n]SNzQ1RfHQNf!#M-,^g02n?SN{Q1EQ2^f5!#bQ$!sF+VQ!sA&Vg030<SN|!sO-3O2SN}!&nh/N~Q2^QN}QNw!zF$g07ooSO0!tI6_!:fH$!$CB'O1Q!sd%2Vf2Q6iQ4`Q15!,<L$N~O2SO2O!&=F$!,@d/N!$Ci$!,@S$Nw!#4U%5j!:tT$!tr$O4QNr!,@f%Nw!wf,N!5{0$SO5O2SO!2`;&O4O2!sS61^!zo%O!55F$O2QO6Q@dQNgQ;U!z{$Q<O!sy'O6!%~7&!xP&O1SO7QO5!tm&1aQLX!sn&SO8!%~N%O8QO5QEZ!#6f$Q7m!%~L$O6QDwQIlQO3QLXQ2^!#ic%O3!,B+%<QDxQNyO1O;Q!w1-!vo4!~-$g081>SO9QO1!sB%!111%eQ!}p%!w9,g082HSO:!sP-O3eO:!#>Z%!t2$N~O4QEBQ1RfIQNx!yp/!yP'^f6!yk<Q!yf+6!yf%!yc0O;f0!,D5-N!'Ka+NxQ!&ST$O!#89$!&Gt&QEEQ1RfJ!%wO'QIs!};%O<QNqO2O1SO=Q2Ep+03_O1fcQ5FQEH!s[%O<!u797!u7F7!{w&O>!u:1?Q2^QO>Q@`!tD,O1f1!{05O>O2SO@!wM&!,E-+!si$O2QO@!0}0+@`QO!<H8$!,E,-fJQO=Q@X!t8/!u1$EMQ1RfKQ1aQJH!v-&A!ub98!ubF8!ub'B!ub1C!ub$B!tM&`O1f2!u]6BO2SOD!u]5C!u]&D!u]1!<HS$!,Fd/fK!xN&OA!xC&!uk,!,A7$3QOAQEO!s{%!s@-3!&X@$1aQJK!u~&EQMfQN!,Ws$KQ1E!sq,a!yq%!u=$!&X_0OE!tF%2QEU!ss$!#[c%OF!ss<b!ss'SOG!,Ft3OF!sv$QOG!&Xw2QJN!#34%NqO2SOHO!&Y$%QJ!#[M$!s>&IQEZ!s9%QNq!&Xo0OI!sU&O3O2!&XwE1aQK!#Co%OJ!t,&K!&X}7OKO2SOL!#9l%!&X}2QJ!$=e$SOM!sl&N!v66e!v6,OO2SOP!&Y:1OM!5?e$OO!&Y:&OQ!&RH@OP!sa,!sC-7mO1SORO2SOS!s>/OOO1SOTO!&VHcONQOS!skdMQO!+8j&OM!xM$QOR!,;oR^Q7!,B~&7mO2O<SOUOBQOOQOT!t''T!}8&7!s=%O3e!&ZU4OQ!&ZU+O!+''%!{h&J!#:]'V!&ZUIOK!s_&OR!w3fJQO!'r,&OJ!vF+OU!&ZP'OV!&ZP1QN8!zN&WO2SOX!yz&OW!$\G$O!'yt$SOZO2Q1rQ!sG/1v!&ZN+O[QEzQOXQOZ!sJ1!tq-vO1SO\O2SO]!&Z^'OXQOX!&Z^%O!%jW$!s1%QOX!&Z^EOYQO]!vTdWQOW!vT'!u|$^QMfQO\!ywS_Q1v!sn&1v!yw%_!,Bh6O[!$,^5^O2SO!$|TB!-i>&OaO2SO!$|T/O`O1SO!$|T3OaO1SO!$|T&O!$|TCO`QO!$|T&OcO2QO!$|T&O!$|TVOaQO!$|T&O!$|T,ZO4QOe!$,^>o!ua'!'+6/O!'+6%f!#602jO1O1SOgO2SO!<R>/OhO1SOi!$-;1!v^$j!sN0jO1SOk!$->K42O4O1SOlO2SOmO1SOnO2SOo!$-G1!s7$!wk&Y!s7'SOpQOo!$-G,Oo!$-G-Op!$-GR4!-Pi%SOqO1SOr!}J%s!tD$l!$od&!ub&M!+f\%1!$'L'e!#{u/!#n^%!&\CXX!$-t1XO!$}N3!3Zu0!t<'lQNT!$-q/T!$-q94:O2SO!,C?%OuO!$-q3NS!$-d1O!,C?0O!,C?'Ou!$#U0O!,C?8!tH+;O2SOv!tH&wO2Q1uQOw!$-q3!sI&!-l}:4<O2SOx!sm&y!uh%Oy!$#R3!sI&!'SN74=O2SOz!sj&{!$#U1!s?&!$}^74>O2SO|!s`&}QO|!$#U1!sB+~eQO~!$/F%`!$/F4aQ!$/F1a!$/F0!-l/%P0!$/I3a!$/I:!-PM%P1O2SP!v|$P1!$/L6b!$/L:!-ku%P!&y:%P3!$/L6c!$/L7!-PC%P4!$/O4d!$/O7!,+O$SP5!s3$!$/R4!sF'6eQP6!$/R/DO2SP7!$/R:EO2SP8Q!$/R-P8!$/R,!s3+!zx/!s;&!$/O;FO2SP9!$+v$P!2Bk%P:!$/L3!sI&!$/L;GO2SP;!sm&!-R'%P!-R'4!sI&!$/L8HO2SP!-Q=%P>!zx2!s?&!$/O8IO2SP!2A2%P@QP?!zx2!sB+AeQPAQ!#>K/!;U71m!-mf+!s/&GQ5eO!;SV+!$02&O3SPBQ!-Rx>!;SP&7Mf4!-Rn2{Q17f3O2SPCO4SPD!$~FC!;LcC!-RI,!%#2W_!-lh0PE!suDa!'3}kN!,Bs&7!wl$FO3SPG!'3}$PHQ6OQ!,C-I!,B{$PG!'3},!;HbXSPI!y<1_Q3pf1O2SPJ!#=U$f4O2SPK!|`$af4!%$r$2O2SPLQ7a!#P/1f4!#Gp$P!#N[$SP!$>T%!#P&,PN!#;@2!s+2!;F47SP!-RP$3mp+03!5{A,!|&,KO2SPPp!0Qi%!%%{$bp+03cO8!u{$!&e42!sa,JO2SP!#QK%PR!u1&S!u15!+J{~!+J{<!$6:Y!t@$!-os5!&eBQON!&eB3ONO2SPT!,A:'!#ms%eO1O2QFs!s2'!&eX&OP!sc%PTO2SPUeQE[QPUO1SPVeQPVQFwQOK!#UX5f!#UX'PWQKlQ!,A>'O3O2SP!12S$!4-i%PY!,A>8PZ!&fN0!#Pz$Kl!sj&!#}@%!#6g%aQOKQPWO2SP\!sM&!&<|%P]Q!&fW4P\!uN%OLO2SP^O2SP_O2SP`!&fW&P]QP`!&fW+O!,Z>$Q1aQP!<`f%P!#YL&1aQO!+Z-%PbO2SPc!&f`/OKQP[!&f`,PcQPaQEZ!u@%Q!&f^1P_!&dF+P^!&f^2!sZ$KQP\QPZ!&f\'!uo$QKl!s:$!'\u$fR!td$W!#ZB$Pd!w_,gO1O1SPeQN8QPZQKm!,@h$j!+O>=3!4SI$SPf!+O>'1aQN;!}&&g!t3&!+;_%1aQPh!#\H+PfO2!#\:4Pd!yJ,Pe!y>%iO2SPj!#[p2W!#[p$Pi!#[p&Pk!#SZ@Pj!sa,ORO2SP!,xo/PiO1SPm!#WSdPdQPl!#TjhO^!#X8,QPiQP!#[/&!tw$!{H%!s=$!#Zo34O4QPk!#Zo+!wL+n!w,$!:|l$SP!|u$o!#ZrIPh!sb&!v]%p!vHdgQP!'YX&Pg!#Zu/SPq!+SC%Po!#Zx39!yw&rO2SPs!yP'r!#Zx$Pt!x}&uO2Q1rQ!sG/!#Zx-PvQEzQPsQPu!sJ0O\O2SPw!#Zh'PsQPs!#Zh%PsO!#Zh&!s=$!#ZhEPtQPw!vGdrQPr!vG'!ul$x!#Zh%!#Z#4:O4QPv!#Z#5`O2SP!<-cA4!/C-&PzO2SP!<-c/PyO1SP!<-c3PzO1SP!<-c&P!<-cCPyQP!/z9&P|O2QP!<-c&P}!#Z#UPzQP!<-c&P}!#Z#+\O4QP!<-f>41O4O1SQ0O2SQ!2oc/Q1O1SQ2!#Z,7lO!sC$3O2SQ!$a?/Q!ss$5!#Z,1cO2SQ6!sN06O1SQ7!#Z,L4!wX&Q8O1SQ9O2SQ:!#Z&1Q:O!#Z&0Q:O2SQ;QQ:!#Z&,Q:!#Z&-Q;!#Z&S5!tX'<O1SQ=O2SQ>O2SQ?Q!#Z,%e!#Z,/e!#Z,2x!#Z,l!<w3&!#Z,&Z!#Z,4\!#Sh/!t<'l!#X['!sR%Ot!#Z,-Oy!#Ym4!#XD'!#Ym'xQ!#Ym/x!#Ym'y!#Ym1x!#Ym7!#X,&Q@O2SQAQ1uQQ@!#Yc4z!#Yc4O}!u-%O}!#YK4|!#YK=?O2SQ!'8W$SQ!+v<2!s?&!#YK8!tq$!+Tv%QEQQ!+v<2!sB+FeQQ!+v<%!#Wm'!#YK,cQ!#YK1!#WS$O2QP3!#Y>3!#Wo&!#Y>3!#Wr%Q!+TI%Q!+TI7!#W|&!#Y;,P!$E3%P5!#Y-6!,]h%!#Y-1!,Hm$SQ!+vF5f!sW2!tk%!+}J$SQI!#B'$!#Y-3!sF'JeQQJQ56!#W;+!#Xy&P;Q!#Xl/;!#Xl&P<!#Xd1;!#Xd7!#V|&Q!,y1%Q!+TQ4!#W-'!#XW,P!$dj%P!$dj3!#Vx&!#X?/P!%Vn%Q!+vN2!s?&!#X2/P!,x3$SQMQP!+4Z2!sB+NeQQN!'ay,!s%8!<,]:xO3SQO!<,C3m!sO4bQ17Q2RO2SQPO3SQQQ5uO3SQR!#Xl&!<-B4!sY%ZO2!s7&!t6,v!s/'w!t?3QPQ7KO3SQSO3SQT!t'%!#Yu'O!#Yw-QU!#Yw7!<-D4~!<-8-SQV!<,d-!<t8>!su%N!<uF-SQW!<uU0O4SQX!#Z^C!s=:!<-CJR!<-C;E!545$QYQ6DO3SQ!/I>&O8SQ!;~cD!s=:F!%[DL!<-637Q!<,~2SQ\Q!/1LbO!+5>0RQNNO3SQ]QPFO3SQ^!#]N&Q_!t9D!,|~O!tgA!<e6$!/Ng'!,{B9:O6SQ`!,}k<!xiD!<&s-!t2:;O6SQaO7O7SQb!w4aU!uK0SQc!suD!/Q7D!</i~!y,-@Q6^O3SQd!%cT0Qe!t'a\Q!<5A-SQf!#d$eFa!#cg$QgQ6OQ!{#+!saGQ^!sa&hQ6OQFa!#cu3!<,ez!'qX'!#9a@!<,n'2!#<}'f8!<+y$SQ!+nM'SQjQ!<i:68!<i:0SQ!%{0&!#dy$3!#Qq$Ql!$/w&Qm!#IA&_!sF%3!<-5%!B+Z$r!<-<$3!B+9$O2SQnQ6o!#fC%!t`$o!tR&!#IF$SQpQQ!6sr$af;!#fV$9O2SQqQ7d!#Z]-f!,SP$SQr!#?~%s!s>&!#Z\%Qt!#Ux$Qu!#GR%aQQ!-K5$SQvQQrO!#fn@!s+G!<-HS!'uT&f0!vO+p+03!=iL%Qw!#Qw$!vT&!s3$!6uY33oO2SQ!<Zx0!s=&!s$%!vB&Q!<%V%QxO2!#Gr/MO2SQ!-Cj$SQz!#D[%!-;|%Q{!#D:%!s6'|Q1lQ!sT+}p+041!#i\,Qy!sS$f6f<fUp!1=U&>p+03Vp+03Wp+03!uY$dp+03e!</}'!#_m1!:}0$SQ!<NT%!#i~1LO2SR!$yu$SR1!xD%R2!xD+R!+P,%Q!+CW~!+CW<!#i~~!#i~DKm!#c@$P!#Ox&aQPd!s9%K!}V$!#j'0g!#j',g!#j',!sp&D!sp-Pj!sh'!$Ea-RQ@aQPdO1QPeO3!#e;$!#eq'SQPh!#Vh+hO1O1SR3QN;QPZ!#eG'7yO2SR4Q7if1fd!#es>J!sR&5!#es'Pr!#eh$R6!xl,6!#eh+R5O!#eh6h!#eh+R3O2O1SR7O2SR8!#eh-PnQR7!#e`&R9!#^R@R8!sY$p!s@/R7O1SR:!#eUehQPpQPqQR7QR!'ky&R!#Xp+!s=$!#d]35O4QR9!#d]+!vA+!#d]$!:m0$SR;O2SR<!#d]IR6!sb&ORO2SR=!#a<hPx!#dU-R>!,Xn%R<!#dU2MI!~R&?O2SR@!x_'?!#dU$RA!wr&B!#5w$!sG/!#dU-RCQEzQR@QRB!sJ0O\O2SRD!#dU'R@QR@!#dU%R!$QM$!s1%QR@!#dUERAQR!-&3cR?QR?!x`'!ul$E!#dU;;O4QRC!#dU+Oj!#dH%Q1O2SRF!#d$'Ok!#^^/Q!#8v$3SRG!$>qCj!sc$!$=z$kO2QRF!#cp%!#b;$!#cpQQ1QQ!%EQ&!tT$!#cp%]O4QRGQ4fQOm!#bH'On!#cE7m!#3[$HO2SRI!#bu-RIO1SRJ!#cE1dO2SRK!sN0KO!%Ea+Q!-Yt2Q!-Yt+Q?QQ!-Yi-Q!-Yi/Q!-YiS46!#b\%RLO1SRMO2SRNO2SROQ!#b\%!/f'/Md!#b\1NB!#b\l!1;<&!#b\&[O!#b\3]!#]1/!t<'l!#b+'!wl&vO2SRPQ4tQQ!,7R3!$;-'!#bW'zQ!#bW'O{O2QQ@!#bO1z!#bO4O}O2SRQQ1uQO}!#bD4|!#bD41l!#aJ&SR!&3@%RR!#[a3!#am35:!#aD&!#b?2!,7U=4AO2SR!4z;%RTQR!%AS1Q!sB+UeQRU!#b?%!#aW&!#b?,!+lL&26QP4O2QQG!#b53!#aO&!#b5,!#aO$uQP5!wu0!#b$%!#aO&!$<=3!#aR%RV!v<&V!#b56!#a\2!#DX$!,`$&!#b22g!sT2!t7%!,>P$SRW!#>O$!#b23!sF'XeQRXQ56!#aP+!#b2'!-'m'mQP>O2QQK!#b&1=!#b&4!#aH$uQP!3SG4P!3SG8!#aK&RY!v1&Y!#b&4Q!#b&5!5&K&!#b#0P!#b#4R!7</$SRZQR0!y:3!sB'[eQR[!#ODA!#_[,!#^6D!#\qD!#[bD!#ZqD!#X@D!#Wk~!#WkN!#W0D!#V[a!-$S$!#VMI!#V?$!-$S,!#V?~!#V?MQjQQkQQmQ!#TZ$QoQ!#TC$!#T26!#Hq$!1Lj%R]Q!#Su&QvQR\O!#Sj~!#SjO4!0,y%R^!#|$$!#Sj,1!#Sj340O2SR!+aP$!#Sj,40O!#Sj0R^!#Sj$R_!#Sj1NO2SR!5&n$!#65$4!+:c%1l!s3,SRa!~w$!sN%SRbp!&/x$!#Sd'R`!sS$!#Sd+>p!+oa%!#S_$Xp!$>J&ep+03f!#Sd:!;K]$SR!/w0&aQ1aQQy!#H'%!7zL$SR!/#q&aQR!#9-%RcO!#SW~!#SW~!#SW\R4!#SW%!$7[/!s9$R4O!#SW3h!#SW,h!#SW0R4!#SW%!sp&R8!sh'!#SW-SQ@aQPhO1QR3O3QR4!#SW-TQR6!#Fz+!/=T$RfQN9!#SW+J!,gx$RgQGyf2!#SW@!9Sq$SRh!#SW'R?!#SW%!+++'QRi!#SW,hO!#SW5R6!#SW,f!#SW$jO2SRk!#SW-R;QRj!#SW'l!#MTAk!sY$=!#SW/jO1SR!$:-eR6QR=QR>QRjQR!$96&R!$96+!s=$!#SW36O4QRl!#SW,!vA'n!vW&!|E%nO2SR!$96JRi!sb&!#SW$p!#P>hRE!#SW/q!,?t%R!$9-3M!$xS%RrO2SR!$8A&R!$9-%R!$9-%R!$9-%!sG/!#SW/vQEzQRsQRu!sJ0!#SW$!$9-+RsQR!$9-&R!$9-+!s=$!#SWFtQR!$9-cRrQR!$9-&!ul%!$9-<<O4QR!$9-6bO2SR!$9-&O!xd$!4%p/RyO1SR{QOpO3SR|!#S\BRyQR!4%X&R{O2QR!4%X&!#RR$!$kORmQO!2L,&On!#S\+^O4QR|Q4fQOq!#S\+r!#S\7!>d[$R}O2SR~!#S4/~O!%r<2eO2SS!4&//S0O1SS!#S\+R!5LI2R!5LI+ROQR!5L>-R!5L>/R!5L>S47!#S\%S2O1SS3O2SS4O2SS5Q!#S\%x!#S\/x!#S\-ND!#STg!#A3$!sz%!s6$O!#ST3^!#N]/!t<'l!#S%'!wd&!tl$tQRQ!sN056!$5c+!#SQ'!=;e&!$7&%!#Re$O2QO}!#SY1|!#SY4RRO2SS6Q1uQRR!#SY3!#Rw'!#SY,QE!ts%QE!#SN4D!#SN4!#RS&S7!#M01!s?&!#SQ8BO2SS!=@:%S9QS!+nM1Q!sB+:eQS:!#SQ%!#Rs&!#SQ,eQ!$6j1!#@^$O2QP5!#S[3!#S&&!#S[,!#Ru$uQRV!w|0!#S[%!#Ru&!#S[,Q!%m-%QI!#SN6!#Rx2!tb%!#RX%S;!#SQ4h!sW2!yY%!-4^$SS<!#>I$!#SQ3!sF'=eQS=Q56!#Rw+!#SQ'?Q!$6]/!#Rh$O2QP!#Y}1!#S&'!#SY,!#Rw$uQR!--,4!#Rw'!#SY,QM!v1&M!#SN4P!#SN4!#R`&S!$g^2!s?&!sS,Q}QQy!y/2!#tO&S?eQS?!#SF~!#SF~!#SF~!#SF~!#SFo!-1H$!#SFO!-1H,!#SF~!#SFzvO2SS!=J?$SSA!#SF-S@O!#SF~!#SFP1!#SF$SBp!%}k$!#SF+2!#SF41O2SS!>l=0!s=&O!#SF-S!>mK%SCO!#SF0OO2SS!42P%SE!#SI%!+],&l!s3,SSFQ1lQ!sQ+Gp+043!#SI,SD!sS$!#SI+?p!+wd%!#SD$Yp+03cp!+,^&g!#SI94!-7c%S!5[m%!#SI$R`!#Gu$SI!#J&$S!C+C'QS!-+$%SHO!#SI~!#SI~!#SI]!/,6%!#}<0!s9%gO!#SI3i!#SI,i!#SI1gQHU!sp-Rk!sh'!#SI-TQ@aQR6O1QRfO3QRg!-6},fUQRiQOgQMI!#S:+!/x6%SKQDsf3!#S:@!9}l$SSL!#S:+!$#k%SM!x],M!#S:+SLO!#S:6iQOiO2SSN!#S&/n!s<$!#N6$SO!#M#@SN!sY$!$#[/OiO1SSP!#S&eiQRpQRqQOiQSP!#Jm%!t#$!#EF%iQSP!#S&37O4QSO!#S&+!v1+!#S&$r!$82&SQ!#S#ISM!s_&!%A'f!#Oc$Rx!%@{09O4QSQ!#Ry2LC!~&&RO2SS!w|'S!&]y$SST!wi&U!#5?$!sG/!#Ry-SVQEzQSSQSU!sJ0O\O2SSW!#Ry'SSQSS!#Ry%SSO!#Ry&!s=$!#RyESTQSW!v<cSRQS!-{y&!ul%X!#Ry;=O4QSV!#Ry+Q6!#Rl&!{o$Y!#Rl'Q7QOsO3SSZ!#RdBQ6QQ!/g/%QQ7O2QSY!#Rd&r!#RdVqQO!#U?&Or!#Rd+_O4QSZQ4fQQ8!#Qj'Q9!#Rd7!%gj$2SS[!#R</[O1SS\!#Rd1!y+$!1+=/S]O1SS^!#Rd'S4!#Rd1!s7$!vE%S5QS4!#Rd,S4!#Rd-S5!#RdS8!&EE5!&;|&!tp%NB!#RX$NG!#>_-!#RPY!#~[$!t$%!s6$!#RP4_!#MR/!t<'!$a3'!sR&Oz!#RP$S6!sN056!#}o+!#RP&QBQ!#RP'QCO2QRR!#K|0!#Qn&!#RH-!#Qn$uQQ!,i34Q!,i35R!-MQ%RT!#K|3!#Qp35:!#QG+_!#K|1S8!#RE=CO2SS`!s`&aQS`!#RE2!sB'beQSb!#RE%!#Q]&!#RE,fQ!#RE'QHO2QRV!#R;3f!#R;4!#Qb$uQQ!,i97g!#R;4R!,^9%RW!#R;6h!#R;7!#QB&c!#R;4i!#R;7!/K-%Sd!s3$!#R;4!sF'eeQSeQ56!#QY+!#R;'Q!y5'mQQLO2QR!-751P!/X-5!#Q\$uQQM!#R34P!#R34RZ!v%&Z!y55!#Q^3z!y&2!#Q[%!sH,RbQR!xj3!#rk&SfeQSf!#R$~!#R$~!#R$~!#R$~!#R$pu!#R$Tt!#R$~!#R$~af:!#GN%!$lT%Sh!#R$/gO!#R$~!#R$P2!#R$%ip!&PO$!#R$+3!#R$42O2SSj!sc$!#R$-!&0j'!#R$&i!#R$%j!#R$1PO2SS!-eN%Sl!#R$%!-hl%Sm!#R'%!/3n&lQ!sQ+np!'1A$!#R$+k!sP$!#R$+@p!25k%!#Q{$Zp!$S+&gp+03h!#R$:1!wn&o!#R$-SD!%j;$!#Q}$pO!#LF'!/-^%S!/X`~!/X`<!#Q}~!#Q}DSK!#Qj%!#{b/!s9$SKO!#Q}3j!#Q},j!#Q}0SKQHy!sp-SN!sh'!#Q}-UQ@aQRiO1QOgO3QSKQDs!,KF&fVQSM!#F$+kO1O1SSqQMKQPZ!-@+DQ0!+0S$aO!%y'/SSrf4fd!,L'0fVQ@aQSMO1QSq!-?~$Sr!#SU'W!#L@%!#R`$sQQ3QLCQPZQ!-?\:O!8Sf$!-?\-Stf5!#S{7!-?N&QM!%EL%Su!t7&v!zQ,v!-?GBSsQQ5O2SSw!#Sq-!u,%7mO2!sD$!#O6%x!#N#Aw!sa,ORO2SSy!sK/Q5O1SSz!#Q`dSsQSy!#O7hSX!%;8-Q5QSz!#OK&zO!$KD'5QSz!#T|39O4QSx!#T|,!w<'n!uy$!<%<$SS{O2SS|!#U#Jv!sb&!v]%!,M'cSuQS!0/C&Su!%;80S~!,rL%S|!$%03!&2z%T0O2ST!#Nt$aQT0!#U5$T!x}&T!#8\%!sG/!#U5-T4QEzQT1QT3!sJ0O\O2ST!,JZ+T1QT!,JZ&T1O!#U5&!s=$!#U5ET2QT!,JZcT0QT!,JZ&!ul%6!#U5;?O4QT!&tq,S0!$Ua&<O2ST7!#U5'S1QQ?O3ST8!#U5BS0QS!&s|&S1O2QT7!$UQ&!-eBVQ<QQ!-eB&Q!-eB+2aO4QT8Q4fQR!6N;+RM!#U56!3TJ%2ST9!#Te-T9!$$p3hO2ST!00w/T:!$UK,!#T;C9!&t-,T;!#U\1T;O!%9a0T;O2ST<QT;!#Ug,T;!#Ug-T<!#UgS:!tR/=O2ST>Q!#Um%E!#Um/EO!$U}1J!#Ly/!#Kd%!#U}X_!#U}1_!#U}-P0!#Us4!#Tq&!sH%QBO!%9Q,R!6N85Q!1Z52R!6N-,S7O2!s\$!#Ol-R!6M~5S9O2ST?Q1uQS9!#U~3!#Tz'!#U~,Sa!#=_%a!#Oo3!#Tl%!#U~/P!'iT%!$OL17!#U{4P!t;&P!$%22!s?&ST@eQT@!#Uk%g!#Uk4hQ!#Uk'S;O2QRW!#Uk3h!#Uk4S!&ve%S<!#Uk6i!#Uk4S!wl&Sd!#Uk6j!#Uk7!,yg&!#Uh2k!#Uh7!-FF$!s0$!#Ue4!sC%STAeQTAQ56!#T\+!#Ue&R!/35&1mQS>O2QRZ!xw20!#Ue5}O2STBQ1uQQ}!#Uh3!#To'!#Uh-!6K|%R!6K|4!$I6'!#UF&SE!#[l2D!sH3nQSk!#[T2!#J0%TCeQTCQ!#8a5!%8#:dO3STDQQR!%7B/o!s+$p!s`$!tK$eO3STE!sE'!>>b'dQQTO3STF!%6y'STGO!%6|-TH!%iuG!%ib$5O2STI!>>?97M!%6q15}!sP/!%7c/TJO4O4STK!%6q~!%521QYQ7\O3STL!%5&+TM!#W&C!%kz~Q!1ZX%!>vG-TN!suC!%lD~!ta$!-E<$!%kH'!sSA!%lJ$!-E</!#X;hQ!|45!>5B66O2STOf4O2ST!%B:'STQQ!%l]$2O2STRQ!>4U'!?HE%T!#K-%f6!>o2$TT!sh%UQ1_f6f7O2STV!#L?&!-D@%f6!#EU%!%_Z$ST!/0~+T!,z[%TY!-Fp2!#X\a!>3z04RO2ST!2|R$!#VY%lQ!s6&ST[p!'F6$!#Vl'TZf6p!,Db&[p!$%V&ip+03jO<!wQ$!-Fu2!t:,QO2ST\!ui&]!ui&^!ui,!1m:%H!%&O~!%&O~!%&O[I1QSs!u~+Ss!#VL$!-G$&!#VL-l!#VL,l!#VL0!-G>'St!#FP$!sz+Sw!-G>5fWQ@aQSsO1QQ3!-G;$St!#T~'XQSvQRHQMQQPZQ!-G'B43!-G'8!&mj1!sL+!&Kt,T_f6!#UK8Z!#M\%NqO2ST`!y=,`!-G$BSvQRJO2STa!#U@-S{!s<$!#O9%b!#N&A!#U5$}!s@/RJO1STc!#U,evQS}QS~QRJQT!&;B&!t#$!#@3%JQTc!#T53:O4QTb!#T5+!v1+n!vG&!$&3%Td!#T2IT`!s_&!$&3f!#Pf$T6!$&30<O4QTd!#S|3!'H=$STeO2STf!xF'e!#S|%g!wi&!0?O$Q!sG/!#S|/iQEzQTfQTh!sJ0!#S|$j!#S|+fQTf!#S|&!3G6$!s1%QTf!#S|FgQTj!v<deQTe!xW'eO2!#Sy;@O4QTi!#Sy,]!#Sy%RLO2STk!#Sy+^QROO3STl!#SyC]QS!&]C&S^O2QTk!#Sy%!#Ro$!#SyQRLQR!&M1&RM!#Sy+bO4QTlQ4fQS2!#S&'S3!#Sy72!#Sy&m!#ST/m!#Sy3iO2STn!sK0n!#Sy,T=!#SL2=!|S+T>QT=!#SA-=!#SA/>!#SAS;!$&&6H!#S;/H!#S;-NL!#S3g`!#S31`!#S3$P!#S'4!1iC/Q!1iC%T?!sN056!$$@+!#R{&S!&8K'dQS_O2QS9!#M&0!#RI&!#R{/aO!#P%$!0$&4!#RI'!%%r0!#R6%ST!99e%To!#M23!#RY3!&:&%!#S'5!$&$5P!'Ij%P9!#S'2!'K6%TpeQTp!#S'%h!#S'4iQ!#S'+cO2QS<!#S'3i!#S'5d!v$&d!#S'6j!#S'4!#R#$!,h;%T!/2a%Tq!#S86k!#S87l!#S89l!#S87m!#S8'm!#S84!0^F%TreQTr!y4$0!#S81Q!1oQ'mQQzO2QQ!$[P1!#R^'!$U+-b!v2%Rb!#S53!#R^'!#S5,S!,r%%S!/_63!#Rk5!/=&1!#Rh&!%%L/T!-vp$STsQT!3G91!sB,teQTtQ!#7}4!#Qw,!#P]D!#OV~!#OV+!#O%~!#O%Jp!#O%To!#O%~!#O%&TQQ!#NM$TSQTUQ!#M{+qQ!#Mf&TY!-I,2!#M[pSO2STu!ym&vp+045!zD$!s9'wp+047!#M^-u!#M^$!}m$\p!#}4&j!~R$!#M^2!-I5%QTZ!#Am%x!#MQ%!&O1%1aQTy!~Y%!-I6~!-I6=!#MQ~!#MQBZQ!#xT0ER!-I6,!#MQ-m!#MQ,m!#MQ0!-IL'T_!#MQ&!sz&Ta!-IL5fXQ@aQSvO1QRH!-II$T_!#}%'YQT`QR}QMUQPZ!-ID%7!#|<3YQ@aQT`O1QR}!-I>0Te!&n|%S\!-H^-!#I\$e!&oX0Me!y%&z!&oX:40!&=n'T{fA!&oX1Tz!&oX$T{!&oX3MdQ!&oM,Md!$+8$!#NK$|QEZ!s9%!&oM3T|!sc'!&oMKN!$M:%T}!t,&~!&oM7T~O2SU0O!&oM9NB!sl%U1!sl%U2!v'63!v'+U3O2SU!/>j2U!%Ze$QU3!#P7&U!/>jAU4!sa,ORO2SU6!sK/U3O1SU7!#MvdU2QU!/>zcU1QU!#v|&U1!#{l/QU3QU!$MO&U!7N#+!s=$!&nT7U!/?<,T!0gO%!zd&}!#QB&U!/?9JT~!s_&!#QBg}QT!&4%&T}!&nT6U!/?-2QNE!yU&9O2SU!98:$aQU9!#QJ$U;!x|&<O2Q1rQ!sG/!#QJ-U=QEzQU:QU<!sJ0O\O2SU>!#QJ'U:QU:!#QJ%U!%Y9$!s1%QU:!#QJEU;QU>!x{d9QU9!x_'!ul$?!#QM;FO4QU=!%$R5lO2SU@!&:ZA<!$|:%UAO2SUB!%$r-U@O1SUC!#NB2UAO1SUDO!%Uh$UE!#RBBU@QU!3pJ&UCO2QU!/?y&UD!#RBUUAQUD!su'D!#RB+hO4QUEQ!&:Z==!ua'!3q>/U!3q>0!#4>+8O1O1SUGO2SUH!sX0HO1SUI!#Rm1oO2SUJ!sN0JO!$#hM@!#~<,UK!#SB1!s7$!w_&Y!s7'SULQUK!#SM,UK!#SM-UL!#SMSA!#SM5Ov!#I9$RP!$#Z/Oz!#J\/!#I<%!#SMX!0U+13!0U+/RW!t23!#P\+!sH%P9O!&m40P!1/I%UM!sa2!%P;%!#Sh/P!0U&0P!0U&'UM!%PC4!#Sp21lQP!3p@$SU!+cD%UN!#S{3!sI&!#S{3!'sC%U!#;,%UO!#S{4Q!#S{5!-tk7P!-tk5R0!s:%!%PK7!tH$PeQUP!#S{%!0Tm43!0Tm,Q{O2QQ|!#S{3!0Tc5R!#V}%Ra!#S{54!0TV5S!-CZ%S!-J,64!0TV2Sm!#Sd34!0TL743!#Sd&4!0TI4!sC&SUQeQUQQ56!#ph&!#Sd+Tu!y0'mQTvO2QTw!y$1!#Jb%!&k/;TO2SU!1/e%USO2SUT!y8$!1/h4U!1/h@4UO2SU!+hE%U!%Yx%U!%Yx3Q!sI&!&k28VO2SU!/r7&!yR0!s<'!&k/7WO2SU!+iD%U!1/b2!s?&SUYeQUYQPIQ!&b|%4;p!'[o$!&b|4YO2SUZp!2$1&bp!,;Q%41!&b|CXO2SU[!#>K%\!#N$$U!$bw%!#Ed,U]O!$L%~!$L%~!$L%\U2!&b|3U2O2SU^!#N'143!#N'+!s2$!#N'&U4!sc%U^O2SU_eQE[QU_O1SU`eQU`QFwQT~!#I/54!#I/+aQNCQ!&bH2!#Dn$NC!&bH$Ub!&bH1T~QUaO2SUc!sM&!{<$3SUdQ!&bH4Uc!tr&0O2SUeO2SUfO2SUg!&bH&UdQUg!&bH+T!%~]+U!&yH%Uh!t6&PbO2SUi!&b=/T~QUb!&b=,UiQUhQEZ!u5%Q!&b=1UfQ!&b='Ue!&b=3NC!sv$c!&b=-!ud$!vD%!-Iq'!#=F%9QU9O3SUj!s:,NE!tz$!%<0$SUkO3SUl!-IH$U!}~$rQJ_!-JJ$Un!uu$jQUmQU?!s2$lQJ]!u>'kQNEg03eQSUoQNEO1O4!-Hz&8v!sk%QJf!-Im$UpO4QJg!tF$!'u70U9QNE!'uN:V!'uN-V!'uN0Q!-HV'!&hy$!}y%qQ!&h|4!t+%JhQJjQ!-Hj-UrO3SUseQUsQ!-He41aQN!'HE%UtQNH!tr;W!tr/W!-He1Uup+047f!#PB$t!#Qb%v!{P,6!#DA$wQNHQPZQUrf1f0fI!-Hj'!sg&QE4faQ@aQUvO1QUw!uw$!-Hb&48fb!'MR+NJ!#Tj+O1SUx!t;,7!t;%yfd!-Hq,48QE4fbQUxQUy!s~%sQ1Rfcp+03[!sx$!%No%Uz!u<$!#VC$SU{QUGQNKQPZf3fL!-Hg,fc!tx${O1QUG!'X<$[QUzO4QE4fd!'^G&U!tp&!tm,9!tm%|O3Q1FQ!-HW/fe!uW-S!uW/!se,!795$!-HY~!-HY<3`!'{Oj4B!'{O3!s9$!#G~1B!'{Oa4B!$ba$A!-HY~!-HY~!-HY~!-HY44E!'wo&U}!'xx-UO2SU!,[P;4I!s\'V0!-HS74A!sG+!2rO$!s?+WO2SV!5[K1!,z~+4OO2SV3!sw6C!sw+4!,];?4G!sO+5!+tKO4PO!8vv54D!su+!-HD-4TO2SV!-HD;4H!s\+8!'|v6VO2SV9!t^6!sj/J!sj+:!-H>74B!sG+;!'}C?4F!sO+!,|;94!;/^h4!;/^:4!;/^H4]O4SV=!'}C1V=!'}CJ!;/^a4!;/^-4!;/^A4!;/^A4:QU!3~w;4!;/Q44[!tC&QU!3~w%4!;/Q$4X!'}Cf!;/Q24!;/Q&4Z!t^$!'}CV4!;/QE49!'}C~!'}C~!'}C~!'}C_Mm!'sS'!~@+5O2SV>QN]O4Q!+3\1;ZQMl!~]&!5O=&!'rF'[O2O2QMv!#4M0;!+[F:M!3il%V@!sS,3O2QNYO4Q!+5X'N[QDb!+5G%O!+]BBMo!uA24O2QNcO4SVAQ!+3r'NbQARQM!900,!'or+Ot!#CL$VBO2SVC!u2<j!t7-!ux,\!ux$N^O4SVDQ!+5g'N`Q;wQMr!#6$&SVEp+03`Q!'{D$_!-IEL;!'~W9;Q!2<Y$!s$?SVF!'~Y%VFO2O3SVG!'~Y;!st$!'~Y+26!sA&26O!,]G,!'~O&1m!sv%HO4SVI!'~O%!uZ'!'~O2GQ!'~?/VJ!uy'QE4f1!#F?%VBQ4WQ2]O1SVKO2SVL!'~?&44O1O3SV!>P{,SVNQ!'~?-VGO2SVOO2Q!'~?-NpO2QVO!'~?2VG!'~?@!uF$O4O2SV!%H0%!'~?$!s^$VP!'~?4!-D}&VC!'~?+VHO3O3SVQQ!'~?'NEO2QVM!'~?VM!6x3+N_QN`!{W/:O2QVD!s8/<!{&+!{j2Db!{j&!|eE!517$Q!~s4V?!|X$v!|X8v!|X&R!{{$!sy/V!'~a3]!|G%!~X3;w!~X+!'~a$a!+&<&p!'~a'`!'~a:VNO2SVSQ!'~\$1QVB!$}P,]!'rZ&!s/+^fSO3SVTO!'s'B]Q!sK$3O2SVU!$|w'!#5A$!$|i-VV!xc%W!sY$UQVQ!z}$!'zf%!t^2^QVTO2QVVO3SVXQ!s[%2VfJ!'~m1VWO2SVY!'~m6VU!vc$!'~m$VQ!#4|%5j!Ecj$VZO2SV[QVL!'~@%VQ!wr,V!%EU$SV\O2SV]!s?&V[!'~m'!sS/1^!{E%O!@22&QV]Q@dQVCQ;U!{Q$Q<O!sy'!'~m-O7QV\!te&!'rW$!sf%SV^!#X|%V^QV\QEZ!#7,$Q1!'~e/OtQVZQLXQ2!-{?&VZ!'~e-VS!'~e,!v}$!vg4!~T%O9QV!sl$!'~`,VYQ1!'~`+VWQO:!sK-O!'~[,!t$%W!'~['2QVR!yoBTO3SV_!yoG_!yo%!yl0<!$U40O3SV`!'~|0V!&Fx%1aQVR!$1+%V!'x|$!#|t&!'~|%3!#Uw+Ox!}V&aQVKO2O1SVb!#Ye+fMQ!'~|'3QVa!uXBUO3SVc!uXGc!|I'd!u[0=!u[5e!sV$d!+#E'!#[L$!+#E6VdO2SV!4qM&!'|f+!si$O2QVf!'|f/VdO1!+#E23QVb!#[x$!+#9&4!vC$z!vC&g!uwB!}n$h!uwGh!uw'i!uw0>!uw5j!sV$i!#],+!+#Z6ViO2SVk!ur5j!ur&k!ur1!%`P$!+#Z04!#<d&g!xy&QUyO3QVgQEO!so%!#^Y,!+#N+O|!v;&lQMfQVKQUI!+#53Vl!sy%!$6[&Q!$3X%Vm!sZ&!#iM'U|!zC%n!+#%3Vm!sj$QVn!$6O3QD!#3P%!#>d$oO!&;9'!%;l%!s>%pQEZ!s9%QVK!$6Z0Vp!sU&VZ!$6ZJS!%gr%Vq!t,&r!$6Z7VrO2SVs!#:4%!$6Z3S!'wY%Vt!sl&u!#lQ5<!}{%O1SVvO2SV!%5}2V!/J8%V!$0>&SV!%5}AVw!sa-!sC-mO1SVyO2SVz!s>/VvO1SV{!$3FdVuQVz!skdtQVt!#8K&t!xM$QVy!'x0R]Q1!&8h&1mO2O<SV|OBQVvQV!&1b&!uh$!y7&vQV{!$7S7V!%6~,V!0;>%!{\&!3T?&SV}!$7SIVr!s_&Vy!w3fqQVq!uA'q!vF+V|!$7S'V}!$7S2P!#m3%V~O2SW!AQ0&V~!$7S$W1!yu%W!#Ty%!sG/!$7S-W3QEzQW0QW2!sJ0O\O2SW4!$7S'W0QW0!$7S%W0O!$7S&!s=$!$7SEW1QW4!vDd~QV~!vD'!ul$5!$7S;8O4QW3!$7S43<O2SW6!$7SA!/U'%SW7O2SW8!$7S-W6O1SW9!$2H2W7O1SW:O2O2O3SW;!$7SBW6QW!$9o&W9O2QW8!$7S%W:!$7SUW7QW!&nM&!tT$!$7S$3!u}$;!$7S>!@UO&W<!$6Q-W!6GM$!$7S4!2gN$W=O2SW!/ZX/W>O1SW?!$7S03?O2SW@!sN0@O1SWA!$7VLPO4O1SWBO2SWCO1SWDO2SW!0QV2W!0QV2WEO2SWFQW!0QV-W!0QV/W!0QVS4!@S[%SWGO1SW!3sH$WI!tD$!'?6'!ub&P!8`+%TB!#bg'0!$7`Z46!$7`046O!%g;248!$2c/!t<'lQUW!$7j-UW!$7j1U[!$4Q$W!0,l256QUX!$7j1U[Q!$7j-!sb&O2QW!2>B0!s@'!$7j2UZ!t;&!'D3%WK!$7j3!sI&!'}^;ZO2SWL!sm&!%ui%W!&4w4!sI&!'K98[O2SW!,|$%WO!$1[1!s?&!%h-8\O2SW!0Q}%WQQW!'De2!sB+ReQWR!$8?$4>!$8?34!&8<&!&;M&4!,,/&!x;&!s5%SWS!$8V2!s@&!'KF44!&-e%WTO2SWU!v|$T!y%0!$8f%!@RN&!$ec24!@R4%W!$5M%W!&hG6!sK&!$ec14B!sa&W!$9$4B!sW2!t:%C!sW&X!s3$!$9'4!sF'YeQWY!'}^/bO2SW!$982!sD+cO2SW!zc+mQ5:QW[!#RU&1l!s3,!zk/!s;&!$9U;!x?$!$d_%W]!zx&!08[$!zx/!sI&!$9R;eO2SW!3Z4$SW_!w'&_!zx5!8aV&!$9R6fO2SW!%i>%Wa!zx3!%;\2!tL/gO2SW!$hX$SWcQWb!zx3!sB'deQWdQ!#=>5!%;R0TD!'Jr&Q!'}[%Q!%:b1We!$gi~!$gi~!$gi~!'}22:O3SWf!'?[$WgQ!'}#RWf!$h,sSWh!xm6!$h0:!#Kc$T!54=%W!%tL%Wj!#Mp-WiO!$hFmSWk!$hI1iO2SW!07c%Wmp+04K!~K$!s9'np+0!Av=-QWl!$hI$Zp+!,n&%=p+04@p+04A!$hI1!#Og'!t=+hO2SWo!#HL$W!3x%%W!1m_$!ul0qO!$AT~!$AT~!$AT\Vu!$AT3VuO2SWr!$AT2<!$AT,<!$AT,Vw!sc%WrO2SWseQE[QWsO1SWteQWtQFwQVr!#T%5=!#T%'WuQS`!'}R+VZO2SWvQPXQ!'}G7Ww!$A}0!#O@$S`!s_&x!$A}1VrQW!uH$y!sM&!$fc$SWzQ!$A}4Wy!uC%VsO2SW{O2SW|O2SW}!$A}&WzQW}!$A}+V!'Fo$Q1aQW!1-1$SW~!t6&1aQV!5AD%X0O2SX1!$B0/VrQWx!$B0,X1QW~QEZ!u@%Q!$B01W|!$B0+W{!$B03S`!sv$yQWw!$B0'!uo$QS`!s:$!%;%%;!td$~!#X`$X2!wT,>O1O1SX3QP7QWw!$>F%!/[m$SX4!'}T$M!&=r>!?t|$SX5!'}T-P!#Yz%X6!t@&7!#FW%aQX!2rL+QX!'>j7X!$j',X!'>j$X8O2SX9!#ZC2~!#<6$X8!#ZC&X:!#R=@X9!sa,VyO2SX;!sK/X8O1SX<!#U~dX2QX;!#SMhW5!#Vc,QX8QX!0zm&!tw$!{U%!s=$O!'}T6X:!#YB+!wL+n!w,$6!#5h$X=O2SX>!#YEIX7!sb&!v]%?!vHd6QX!2po&X6!#YH/SX@!&mY%X>!#YK3!'}T%XAO2SXB!yP'A!#YK$XC!x}&DO2Q1rQ!sG/!#YK-XEQEzQXBQXD!sJ0O\O2SXF!#YK'XBQXB!#YK%XBO!#YK&!s=$!#YKEXCQXF!vGdAQXA!vG'!ul$G!'}T?X!99l53>O2SXH!#YKA!A&Y&XIO2SXJ!#YK-XHO1SXK!#T42XIO1SXL!#H~$SXM!#YKBXHQXK!uB'KO2QXJ!#YK%XL!#YKUXIQX!/Cc&!tT$!#YK%!u}$M!#YK>OO4O1SXNO2SXO!#XL-XOO1SXP!#YQ7C!#61$QO2SXR!s[0RO1SXS!#YQ1!wr$T!sN0TO1SXU!#YQLR!wX'VO1SXWO2SXX!#YN1XXO!#YN0X!|,$YQXX!#YN,XX!#YN-XY!#YNSS!tX'ZO1SX[O2SX!|:$]!tG$!'WM'!ub&Q!2tg/SG!#XC2!#YYW!#Y6$!sz%!s6$!#YY4!7j#0!t<'!#Y:'!sR&U[!#YY-W!$j:5!#X2'!#YN&WLQ!#YN-!#Wc%O2!sd$!#Qa/L!#YN7!#Ws&X^O2SX_Q1uQX^!#YQ3!#X$'!#YQ,WQ!u-%WQ!#Q?4P!#Y9=]O2SX!&AC%X!#Q?2X`!#Y9=!tq$b!s`&cQX!#Q?2!sB+deQXd!#Y9%!#W[&!#Y9,AQ!#Y91!#WA$O2QW!&BK3!#W]'!#Y+3!#W`%XeO2!vT$e!xQ0!#Y%%!#Wj&!#Y%,W!%5l%WX!#Xt6!#We$!#Xt2D!t:&f!#Xt4D!sW2!tk%!-Y<%Xg!s3$!#Xt4!sF'heQXhQ56!#W%+!#Xg&W!99T0W!99T'W_!yo2!99L8!#Vj&Xi!v>&!;tK$!yl0!%?r5W!AA6%Wc!yl5b!#WK15:QW!4'q$SXj!#Wx2o!sS2WnQW!0`E2!#OM&XkeQXk!&Bv~!&BvV!#Uc@!'v|,Q]!#Uc$Xl!%hB&Xm!tMD!&CY~!&CY~!&CYt!'rJ$!v[+!#Y{FXl!#Ym$Xn!'rJ~!'rJ\!&Cg$!}B&aQQ!{N%O2SXo!&Cz>!'p;$Q!44,%X!&>p+X!&>p$SXq!'p1~!'p1S4M!&C{$Xrp!'B=$!sC%!s3$!&C{4MO2SX!'4H$!&C{-MO!$OJ%!u{&X!;wi$QXsO!&C{0kO2SX!v:'u!#7@%!2</$SXv!#6w%!s6'wQ1lQ!sT+xp+0!BQ_-QXt!sS$!&C~+[p!%Ea%44p!-0z%4?p+04!#8d$!&C~:!3T;%X!%EW%!#\]1jO2SX!$4F%X{!tZ&!11b+X!AAU%XyO!#\]~!#\]~!#\]\X!'CX%X2!v-,!$wF%X!'CX44>!#\b,>!%F=0X!'CX%!sp'X9!sh'!$68-;Q@aQX2O1QX3O3QX!'CX/<QX7!#IE+?!#IE$}QP8!#XP+!@L^$SX~!'p1$!#XP?h!sR%Y0!#XP'XA!#XE$Y1!ud+Y1!#XE+Y!6o}+!#XE-7!#XE,}O2O1SY2O2SY3!#XE-X=QY2!#X=&Y4!#Q/@Y3!sY$?!s@/Y!t#$5!#X2e7QX?QX@QY2QY!1/E&!t#$!#>A$!s=$O!'p16Y4!#W:+!vA+!#W:$!8/\%Y6O2SY7!#W:IY1!w;'!wN$8!#SqhXG!#W2-Y9!&qa%Y7!#W23!+${%Y:O2SY;!x_':!#W2$Y<!wr&!A0m%!sG/!#W2-Y>QEzQY;QY=!sJ0O\O2SY?!#W2'Y;QY;!#W2%Y!&;N$!s1%QY;!#W2EY<QY!#ZScY:QY!$-D&!ul%@!'p1?Y>!#W2+W!%Aw&X!v4$!63r+WA!#Q;/XPO!#VM$YB!$0rC@!sc$!$/{$AO2QY!63b&!#Tp$!#VMROQX!&wd&!tT$!#VM%!u@$BQ4fQWC!#T}'WD!#Uz7DO1O1SYCO2SY!1ZI/YDO1SYE!#Uz1BO2SY!%A|/Y!%A|%iQ1nQX\!#UD2\!|u+X]QX\!#U9-\!#U9/]!#U9ST!#U9%YGO1SYHO2SYIO2SY!v[$4!'Xz'!ty&R`!#U9/n!#U9g!0_]%1!#U9&9!#U94;!#Of/!t<'!$-8'!sR&UZO2SYKQ4tQX_!sQ056!$,Q+!#U4'NQ!#U4'WOO2QX^!#N;1N!#U+4WQO2SYLQ1uQWQ!#Ty4P!#Ty41l!#T#&SY!$/?%Y!$/?4X!&A:5!#Sy%!#Tt2b!#Tt=_O2SY!#Vt%YOQY!0\T2!sB+PeQY!%@H%!#T4'!#Tt,!&s?&26QWWO2QXe!#Tj3!#T+&!#Tj,!#T+$uQWX!#T]6C!#T]4!xK%!#T/%Y!#XB%YQ!#Tj6!#T92!#DP$!9j$%!#Tg3E!sT2!t7%!/-,%YR!s3$!#Tg4!sF'SeQYS!yJ$!#T,&!#Tg'!4Zk&1mQWaO2QXi!yJ2`!#T_4!#S}$uQWc!#TT4b!#TT41l!#T$'Y!&v[%Y!&v[4!#T24!%C^1!#T/&!$,N/X!%K=$SYUQXz!#[$2!sB'VeQYV!#T_~!#T_V!#S|~!#S|~!#S|~!#S|;!'oy$!#S|I!#Sn$!'oy~!'oy^!#S[@R]Q!#SP&Xq!'od~!'odTN!#SE$YWp!%/%$!#SE+O!#SE4NO2SY!,Ni$!#SE-!$}K%!#SE'YW!#SE$YX!#SE1lO2SY!'P5$!#5p%!Bjb&l!s3,SYZQ1lQ!sN&SY[p+0!B|{-QYY!sS$!#S?+\p+03]p!#S:&!#fr$p+04!%/m%!#S?9M!#M9%\!#S?-X!$wy%Y!6>C%Y!&@l+Y!&@l%Y!x-$!#S2~!#S2~!#S2Z!2+`$Q!$%k0!s9%!&@t44?!#S2,?!#S21~!#S2%!sp&Y3!sh'!#S2-<Q@aQX7O1QX}O3QX~!#S2-=QY!%?K,@!#FU$_QP9!#S2+h!'Hf$Y`!'od$!#S2?i!sR&a!#S2'Y:!#S2%!CGu'QYb!#S2,aO!#S25Y1!#S2+Y_!#S2$cO2SYd!#S2-Y6QYc!#S2'e!#M/Ad!sY$8!#S2/cO1SYf!#S2dY1QY8QY9QYcQYf!#MP&!6\^+!s=$O!'od6Ye!#S2,!vA'n!vW&!|E%gO2SYh!#S2Jb!w;'!}G$i!#OqhY@!#S2/j!'od%Yh!#S23=!~R&kO2SY!7vq&Yk!#S2%m!wr&n!#5d$!sG/!#S2/oQEzQYlQYn!sJ0!#S2$p!#S2+lQYl!#S2&lO!#S2'lQYl!#S2FmQY!'r}cYkQY!+B^&!ul%q!'od?Yo!$'>5@O2SYr!#S?%WCO2SYs!$&v-YrO1SYtQWFO3SYu!#S7BYrQY!$f,&YtO2QYs!$]'&!%mXVWCQW!%mX&W!%mX+3!uE$uQ4fQW!6_'+WH!#S77E!#3`$!~{$w!#Rg/w!$]8/p!4e$%Yx!sK0xO1SYy!#S7'YI!#S71!s7$!|z&JQYI!#S7,YI!#S7-YJ!#S7SU!#S7&zO1SY{O2SY|O2SY}!vU$!'Xh'!t|&SD!#S7-Ts!#S7g:!#S71:O!#S73<!#S79!#Rd&!wd&LO2Q4tQYL!sN056!$#{+!#S4'PQ!$%B/!#RH$O2QWQ!#Lp1P!#S<4YMO2SY~Q1uQY!6_?4X!&AK5X!#zI%X!#zI4!#R_35:!#R6'Z0!#Ls1Y!$[=>`O2SZ1!s`&2QZ!Bvt2!sB+3eQZ3!#S4%B!#S44!-^L&!$%&'!#RI$O2QWX!#S>3!#Re&!#S>,!#RX$uQY!6_&6!#RX'!#S>,X!1eF%Xg!#S16E!#S17!#R;%Z!,YK4!sA&!#S42!/YO%Z5!s3$!#S44!sF'6eQZ6!yJ$`!#S42bQ!$$u/!&A$&QWc!yJ2b!#S<4!#RZ$uQYT!#S<4o!#S<4W!~3$_QWn!#S14!#Rg25:!#RK'Z!'v,2!s?&!sS,XxQXt!#S12!#t&%Z8eQZ8!#S1~!#S1~!#S1~!#S1~!#S1o!'od$!#S1O!'od~!'od^!#S1@SA!#S1-!'oO~!'oOSO!#S1$Z9p!%Yi%!#S1'P!#S14OO2SZ!<EG34OO!#S10Z9!#S1$Z:O!#S10!}n$!,df%Z<!#5s%O!#S4-!s3%SZ=Q1lQ!sQ+>p+0!CP@-QZ;!sS$!#S4+]p+03^p!#S/&!$:m$p+04!#bq$!#S4:N!#M;$Z?!#S4-YY!#G`$Z!+Rm$SZ!1ih&aQZ!#f-%Z?O!#S4~!#S4~!#S4\Y`!#PY$!#|Z0!s9%`O!#S43@!#S4,@!#S40Y`!'oO$!sp'Yd!sh'!#S4-=Q@aQY1O1QY_O3QY`!'oO->QYbQW=QP;!#R}+i!'Ic$ZB!'oO$!#R}?!A7E$SZC!#R}+k!#R}$ZD!x],D!#R}+ZCO!#R}6bQW?O2SZE!#Rm/g!s<$!#My$ZF!#Lj@ZE!sY$i!s@/W?O1SZG!#RmebQYiQYjQW?QZG!#JX%Z!2'm+!s=$O!'oO6ZF!#Rm+!v1+!#Rm$!&X$$O2SZH!#RjIZD!w$'!%1Qe!#ON$Yq!%1I09O4QZH!#Rd3?!~&&IO2SZJ!xF'I!#Rd$Z!3ns$SZL!#5?$!sG/!#Rd-ZMQEzQZJQZL!sJ0O\O2SZN!#Rd'ZJQZJ!#Rd%ZJO!#Rd&!s=$!#RdEZKQZN!v<cZIQZ!:gN&!ul%O!'oO?ZM!#Rd+X!C]X&WGO2SZ!3o0+XUQWIO3SZQ!$V/CTQXU!#}i&UO2QZ!3nh&!#QE$!#RORGQWH!#RO&H!#RO+!u0$QQ4fQXV!#QU'XW!#RO7F!%Xv%Z!$UY/ZRO1SZ!$UY2DO2SZ!$UY/ZTO1SZ!$UY+Y|!#RO2|!|\+Y}QY|!#RO-|!#RO/}!#ROSV!&?|5!&b7&!tp%Sk!#RC/!3J-g!#~1%!sz%p!%b_%!#RC1=!#RC:N!#RC/N!#RC%~!sN056!#}E+!#RC&X!#x,'dQXaO2QY!$TW1!#Qa&!#R;-!#Qa$uQXc!#R84b!#R84Y!#7I%Y!&?U4!#Qc35:!#Q:+V!#Ko1!s?&!#R88aO2SZ!5V^%ZXQZ!5Vz2!sB+YeQZ!:g=%!#QP'!#R8,!28U&26QXfO2QYQ!#R-3D!#R-4!#QU$uQX!3m@6!#QU'!#R-,Y!%RX%YR!#R-6F!#R-7!#Q5&Z!#R-4G!#R-7!0'k%Z[!s3$!#R-4!sF'\eQZ\!y5$b!#R-2!5rd,XjO2QY!'Fi1W!5rT5!#QO$uQWn!#Q~4l!#Q~4Y!4H/%Y!4H/4!#QQ4u!#Qs2!5Vx2Y[QYY!xj2!#r^&Z]eQZ]!#Qs~!#Qs~!#Qs~!#Qs~!#Qspu!#QsTt!#Qs~!#Qs{h!#Qs/!'oB~!'oBRP!#Qs%^p!'<u$!#Qs+Q!#Qs4PO2SZ!+nd4!$@K$!#Qs,!+nd%Z!+nd2nO2SZ!$`K%Za!#5`%!/D|%Zb!#5?%!/Dg%1lQ!sQ+cp+0!CzO-QZ`!sP$!#Qs+^p+03!u,$7p+048p!$R=&!#@M%!#Qs9O!#L1%d!#Qs-Z!$Fa$!tJ&!+nd+Z!+&1%ZdO!#Qp~!#Qp~!#Qp\ZB!#Q]%!#{@/!s9$ZBO!#Qp3A!#Qp,A!#Qp0ZB!'oB$!sp'ZE!sh'!#Qp->Q@aQYbO1QW=O3QZB!'oB-?QZD!#Es+BO1O1SZfQP=QWw!'oBDX!30H$3!2%h%!%p9'Zgf4fM!&r+1?Q@aQZDO1QZf!'oB$Zg!#SH'@!#L3%!#RS$hQXQQP?QWw!'oB;W!u_$!%e;-SZif5!#Sn7!'oB$PR!t+&!D<#'QZj!'o7BZhQXSO2SZ!+p-/!#NS%mO2!sD$!#Nv%!+p6AZk!sa,VyO2SZm!sK/XSO1SZn!#QHdZhQZm!#NwhZO!%+s/SQZ!+h|&Z!$JJ,SQZnO!'o76Z!+q9,!w<+!#Rh$!&Z+%ZoO2SZp!#TgJj!x6'!v]$q!u[cPRQP!+A}&PR!%+s0Zr!'o7%Zp!#Tu3P!#Tu%sO2SZt!y@'s!#Tu%u!x}&v!#8A$!sG/!#Tu/wQEzQZtQZv!sJ0!#Tu$x!#Tu+tQZt!#Tu&!9uC$!s1%QZt!#TuFuQZx!x|dsQZs!xh'!ul$y!'o7?Zw!#Tu+Y!9tF&XZO2SZ!+q4+YyQX]O3SZ{!$$FCxQY!2B+&YyO2QZ!+q+&X[!#TuUXZQX!D0s&X[!#Tu+!u0${Q4fQY!$$F+Y!$$F8H!#Tu&|!#TM/|!$$C3FO2SZ}!sK0}!$TQ,!#S{CW!&nM,Z~!#UD1!s7$!vl%!#Tr$Z~O2S[0QZ~!#UO,Z~!#UO-[0!#UOSX!tR-[!s'$!#UU&!&f&&!uS%TZ!#UU$UT!#BA-!#UMY!;>k14!0[3/WS!#UC4!#TA&!sH%X`O!%'+,Y!9-E1Q56!#TB+!#UK&Y!$Tv,Z0O2!s\$!#O<-Y!$Tv5Z2O2S[3Q1uQZ2!#UN3!#TJ'!#UN,Z!%#A%Z!%#A3!#T<&!#UN/W!$W@&!$NR0Z!#UK4W!%,}%W!C|d1!s?'S[4eQ[4!#U;%!;=R44!0Yv,Z4O2QYR!#U;3!;=>5Z!,E^%Z!,E^64!;=15Z!2t+%Z!;<|64!;<|74!;<|94!;<|74!0Y0'4!;<|4!sC&S[5eQ[5Q56!#T++!#U5&X!,Kr'mQZ7O2QY!4CJ1!#T/'!#U5,XxO2S[6Q1uQXx!#U83!#T?'!#U8-!u~&Y!7_84!$HQ'!#Tn&Z<!#[<2!-Z,2ZcQZ!+Ei2!#Im&[7eQ[!#8N4!'Be~!'Be~!'Be~Q!'jh'!%Y1'!sSA!%Z3$!'jh~!'jh+!'Be;SQW!+:>%Wj!'iB~050O2S[!-bw$p!#PY$lQ!s6&S[9p+04!31#,Q[8!%Y?$ap+04!sD$!#_~$!~G$!'iBCoO2S[:!#BK$[!#|m%[!-c$%1aQ[!2E7%!'iB~!'iB~!'iB_Z!,@2+Zh!'iB;4C!#PL,C!'iB9Zi!&8i%!sz'Zk!'iB6@Q@aQZhO1QXQ!'iB$Z!$OV+AQZjQYCQPQQWw!'iBDQ!'iBGQ!'iB5[=f6!#OK8Z!#Gg%VKO2S[!3~w+[>!'iBBZjQYEO2S[!4ma/Zo!s<$!#ID$[!4mYA[?!sY$q!s@/YEO1S[A!#O8ejQZqQZrQYEQ[!$t`&!t#$!#@G%EQ[AO!'iB6[!4lx,[!4lx/Z!2Ll&S[B!#N=I[>!w$'!#{~e!#Jq$Zy!#{~0<O4Q[B!#N//R1O2S[!+z/$aQR1!#M|$[!,l'$S[EO2Q1rQ!sG/!#M|-[FQEzQ[CQ[E!sJ0O\O2S[G!#M|'[CQ[C!#M|%[!:~s$!s1%Q[C!#M|E[DQ[G!v1cR1QR!'Dh&R1!'i7A[F!#My+Z!#{p&YGO2S[!;f/+ZUQYJO3S[I!#MyBZTQZ!#{p&ZUO2Q[!;eg&Y!#{pVYGQY!#{p&Y!#{p,!u0$IQ4fQYz!#My+{!#My7I!#My%[!'<{/[J!#My3!uk$!,lW/[!,lW-[1!#ML1!s7$!#L{%2Q[1!#MA,[1!#MA/2!#MASY!#{j5!'3e&!tm%TuO!#{j,UV!#L72!#MCW>!#MC1>!#MC$WU!t&1l!$xY+!#F2$b!#M;$[3!sN056!#yx+!#M3&Z!+'C'dQZVO2QZ!%{l1!#LY&!#M3/!$wn%ZX!#M04W!#M041l!#LF&S[!2X`%[!2X`4!#Li3!%}[%!#M;5[!#M;5\!#M;%!'c92!s?&S[MeQ[M!#M;%F!#M;4!4#Z&26QZZO2QZ!,?>3!#Lb'!#M;-[!v$&[!#M;6H!#M;4!#L7$!0~Z%[!4iw%[!4iw6!#Lr3!#MH$J!#MH9J!#MH7K!#MH'K!#MH4!sC%S[OeQ[OQ56!#Ln+!#MH'!/0\'mQXuO2QXx!#MH1t!#MH4!#Ln$uQY[!#ME3!#Ln'!#ME,Z!#:^%Z!CZ03!#L{5!%Vq2Z!&%25[!$d8%[PQ[:!x|2!sB+QeQ[QQ!#7}4!'i7~!'i7~!'i7~!'i7&!#MPP!'i7~!'i7F!#MP,!'i7~51O2S[!#in%[Sp+04S!zD$!s9'Tp+04U!#MS-R!#MS$bp+04!%,|$p+04H!~R$!'i7:[!%uY%[!'E<%[!&6m%1aQ[!7&T%!'i7~!'i7~!'i7_!#rT0!'i7:4D!#MF,D!'i79[!&#1%!sz+[?!'i76AQ@aQZjO1QYC!'i7$[=!#vv'BQ[>QYvQPPQWw!'i7'!#v12BQ@aQ[>O1QYv!'i70R1!&X~%ZS!'i73R1!&YZ,Rd!&YO2!#B?'G!&%H'[W!'i+3Rd!&Y[$[W!&Y[3R`Q!&YP&S!#wX%[XQEZ!,AK$!&YH3[X!s['!&YHHT]!sz&Y!&Y=7[YO2S[ZO!&Y=:k!{f&[!sl&\!up6J!up,]O2S[^!#x'1[!&=H%[]!#Of'_!#IwA^!sa,VyO2S[`!sK/[]O1S[a!#MMd[\Q[!4Hoc[[Q[!#og&[[!#uN/Q[]Q[a!sB'aO!#G1']Q[a!&XD7[_!#Pq,!-%x%!zF%T!&@R&S[b!#PqJY!xp'!#PqeT]QT!&m1&T]!&XD6[b!#Py/TxO2S[c!xv&Tx!#Py%!$~[$S[!E@P%!sG/!#Py/fQEzQ[cQ[e!sJ0!#Py$g!#Py+cQ[c!#Py&!+?7$!s1%Q[c!#PyFdQ[g!v9dxQTx!v9'!ul$h!'hf?[f!$yT5JO2S[i!%}lA!1OI%S[jO2S[k!$yt-[iO1S[l!#Mq2[jO1S[!&Gl%S[n!#QqB[iQ[l!zp'lO2Q[!+<&&[m!#QqU[jQ[!&aE&!tT$!#Qq%!u}$nQ!%}l=[!ua'o!#QB/o!#Qg/!#43+OO1O1S[pO2S[q!sX0q!#RA3MO2S[r!sK0rO!#y<M^!#wh-s!#Rn2sO!#y<0[sO2S[tQ[s!#Ry-s!#Ry/t!#RyS_!#Ry5U!#y6%YK!'hc/W!1Ip0!#Hh%!#RyXD!#Ry1DO!#y>,YR!t23!#P0+!sH%W\O!&Ww0W!%MZ%[!/Vd5W!8[T2!%Hu+!${3$!sb%O2Q[u!%H}4!#SD21lQW!%{3%[vO2Q1uQ[v!#SO3Wb!#SO8o!s`&!3D1%[w!#SO4o!#SO5l!#SO7l!#SO4X!,CS%!%I57!tH$xeQ[x!#SO%L!#SO4!3[B&26QXvO2QXw!#SO3M!#SO4Y!<7o%Y!<7o6!%?S&!#yd/!0aC%Z=!#SB6O!#Rl1Zb!#S84P!#S87Q!#S8'Q!#S84!0_@%[yeQ[yQ56!#p1&!#S8+[R!y0'mQ[SO2Q[!$Oi1!#J6%!&V4:52O2S[!$ys%[{O2S[|!y8${!#SS3!sL&!&V7:53O2S[!4Do%[!+#K%[~!yE4!sI&!&V7754O2S\!+?}%!yR1\!,AT2!tI/5O2S\!Dyf%\!%%l2!s?&S\2eQ\2QWhQ!&NX257O2S\!>PJ$p+04YQ1lQ!s6-[!#Md,\3!#Md$hp!%Dj&K!yH$!xt$!&NRB56O2S\!/O1%\!8h{$S\!&dd%!#Es,\!zQ$!$Eg~!$Eg~!$EgY[\!&NR3[\O2S\7!#Mt2J!#Mt,J!#Mt,[^!sc%\!x>$8eQE[Q\8O1S\9eQ\9QFwQ[Y!#I>5K!#I>'\:QT\Q!&N%2!#D}%\!&N%$\;!&N%1[YQ\:O2S\<!sM&!&N%%\=Q!&N%4\<!tr%[!sq$>O2S\?O2S\@!&N%&\=Q\@!&N%+[!8hA%1aQ\!3Ac%\A!t6&X0O2S\B!&Mv/[YQ\;!&Mv,\BQ\AQEZ!u5%Q!&Mv1\?Q!&Mv'\>!&Mv3T\!sv$<!&Mv-!ud$!vD%!'i$1TxQTxO3S\C!s:-!+`i$!,L\$S\DO3S\E!'i$$\FO2Q!'hu$\CQ\FQ[h!s2$E!'hu+\DQTZQUoQTZ!'hp-!'h_&TZQ!'fT1TxQTZ!'fk944!'fk,44!'h_1UrO3S\GeQ\G!'gv8Tu!}m&HQTu!t1;5!t1/5!'gv1\Ip+04U!0aJ$\H!#Pg$\J!zF,MO1O1S\KQTuQWw!'gv&M!'gv'!sg&QE4!06-$\JO1Q\!?3f$!'gv'V!00z'1aQUR!$RX$V!'6I$\L!t;,N!t;%MfM!'gv-VQE4fKQ\LQ\MO!'gv+Lp+049!sx$!,5]%\N!u<$N!u<&OQ[pQUUQWwf3fM!'gv-L!tx$OO1Q[pO!'Uo$Q\N!'gv$M!tx-W!tx/!tu,!2%<$!'g{5N!sb-X!sb9!2%k$!'g{~!'g{<4!:w>k4!:w>4!s9$!#G>1`!'g{b!A8x$4_!'g{~!'g{~!'g{~!'g{5c!'bO&\P!'LF,53O2S\!:jw1!s\-g!s\+R!'g{8_!sG+SO!'WW-!#@r$T!ti1!'g{,mO2S\U!sw6a!sw+V!'g{@e!sO+W!'g{Pn!'g{7b!su+X!u=/2O2S\Y!tS<f!s\+Z!'g{5!#DN$[!t^6!sj/!0eN'\\!'g{8`!sG+]!'g{@d!sO+^!'g{85!:|Mh5!:|M:5!:|MH5;O4S\_!'g{1\_!'g{I5!:|Ma5!:|M-5!:|MA5!:|MA4XQ\!<{o;4!:|M459!tC&Q\!<{o%4!:|M$5!:|Mf5<!'g{15!:|J&58!t^$!'g{W!:|JE4W!'g{~!'g{~!'g{~!'g{_!~>5?!~>&!'h;4SO2S\`QV5O4Q!'wq1!sg/K!#3#'a!s;%!'\&'!F$]%V4!#4o/4Y!'f9:!sH+M!sy+!=t6+4QO2QU}O4Q!'zN'V0QDbQ!'yp$!'^hC!sn+N!ug'!s8+RO2QV<O4S\cQ!'wU'V:QARQV;O!'_#2U\O2S\d!u;DL!t60!v3,!:},$V6O4S\eQ!'yS'V8Q!=pm64@!v&+f!#6x&S\gp+04>QVJp+04=!'hsX!33=,!s8+7u!#G8$hO1!s$AS\i!'i$%\i!#OO$j!'i$;!st$!0h[/7OO1S\!9~f&\!:}D-!'iF$!s/$!s~%lO4S\!0hY&!uo'!'i02!'i3$nO1S\!2Iv+2S\o!v>'!'i8-U!#Sk$S\p!'i0'QO1O3S\!F{?,S\rQ!'i0-\jO2S\!#f]%!'i0'VJO2Q\s!'i02\j!'i0@\!0hI'\!;^2%!'i0$!s^$\t!'i0<\d!'i0+\!0hI$\uQ!'i0'T\O2Q\q!'i0V\!<Cm+V7QV!:a5-4XO2Q\e!s8/Z!{d+!|A2Db!|A&!}FDV3!t<%!#3h3\a!}/$4O!'i05U!+m&%\v!|S$!u70!=sC24!:|g$!#393;w!#39'O4p+04?!'m,&J!'i0&4>!'i0:\rO2S\w!'i0'U\!'\C9!'\u3q!wt%xO!'\wBVQ!sK$3O2S\y!'\w/R!$Ne'!s6%Y!$NO1\z!s,%{!sk$yQ\u!{B$!'eN'!t{0]Q\xO2Q\zO3S\|Q!s[%!'iM5\{O2S\}!'iM6\y!w$$!'iM$\u!wg$[Q5j!;/Y$\~O2S]0Q\p!'hx%\u!x7-!-tY%]1O2S]!7'&&]0!'iM'!sS/1^!{b%O!+QJ$O2Q]2Q@dQ\dQ;U!{n$Q<O!sy'!'iM1]1!te&!'\{$!tC%3O2S]4!#YW%]4Q]1QEZQU[!sH&!'iP,U[Q\~!s=$!5gD&\~!'iP-\w!'iP/U\Q!vj4!'iP'\|!s=%!'iP'\}Q1!'iP+\{QO:!sK-O!'iP/U\Q\{!'iP,\v!z7Kr!y'$]5!z7F]!0p/%!y|0S!z42Z!z41!t+%6!'im0\!+tR+\v!$1b%]6!#7<$!#}{%!'im4WL!~;%]!&%a$O1S]8!tR,!'im0]7!uuKs!to%9!uuG9!}-&]:!uh0T!ux2[!ux7;!sh$:!'j2+SO!'j29]:O2S]!''A&!'g>+!si$O2Q]<!'g>/]!0}b$!'j21]8!#[&+!t8$O!'j>1W!1Ag%]=!vHKt!u?%>!vHG>!vH'?!v80U!vH2\!vH7@!sh$?!v{,!'j[6]?O2S]A!vC5@!vC&A!vC1!&/j$!'j[8]=!yg&!vQ,T!vQ%!sA$O!s{%!s@-!'jg+W!%#G%]BQMf!4D+&!#jX0U!{=%!0k75]!%2}$O!'k$&X!'hl%]C!ss<V!ss'S]D!'k43]!%\C%]D!$8W3Xb!#57%ERO2S]EO!&6a'b!#aN$!s>%FQEZ!s9%QER!$8j0]F!sU&\~O!'k4IZ!#c6$S]G!t,&H!$8u7]HO2S]I!#<8%!$8u3Z1!sl&!5Y~%]!$;g6Y!v6,LO2S]M!$8u1]!$Mb%]L!$8u&]N!$1s@]M!sa,E{O2S]O!sK/]LO1S]!-O9e]KQ]O!skdJQ]!0g_&]JO!4gf/]LQ]!&WS&]!-P9+!s=$!$8u7]N!$8u+]!Dbr&!zo%!/zh&S]!-P9J]H!s_&E!'nHe]GQ]!%b'&]G!u]0!$8u%]!-PA3W!#DA%]!yR$!yq']!-PA%]!-PA%]!-PA%!sG/!$9$-]VQEzQ]SQ]U!sJ0O\O2S]!-PA+]SQ]!-PA&]!-PA+!s=$!$9$E]TQ]!-PAc]RQ]!%5B&!ul%X!'j;?]V!$9$5ZO2S]Y!$9$A!F7'%S]!sT$[!$9$-]YO1S]\!$3x2]ZO1S]]O2O2O3S]^!$9$B]YQ]!F;X&]\O2Q][!$9$%]!4n[V]ZQ]!$?N&]!4n[+3VO4Q]^!$9$>!9ko%S]_!$8%-]_O!$9$8^O1O1S]`O2S]a!sX0aO1S]b!$9'1]O2S]c!sN0cO1S]d!$9-LnO4O1S]eO2S]fO1S]gO2S]h!$971]hO!$970]hO2S]iQ]h!$97,]h!$97-]i!$97S!0lk&]jO1S]k!|Q%l!tD$!'T;'!ub&WlO2Q4nQ[!-Pj0!$98X!5vG%1!$98&TO!%aw3!-x|0!t<'lQ\0!$9B-\0!$9B1\!8Vu%]mO!$9B3\1!$9B1\!8Vu0\!8Vu']m!$3@0\!8Vu8\!F90$S]!%\6%]n!$9B3!sI&!'j;:58O2S]!$9O%]!%SM%]p!$303]!$9O5!sj+9O2S]q!sj&r!$331!s?&!%bj75:O2S]!2j_%]tQ]s!$361!sB+ueQ]u!$9o%!&Oa%!$9o-]Q!&5|1!/WV&!x;&!s5%S]v!$:-3!+tQ%!'854!&PF$S]wO2S]x!v|$w!y%0!$:>%!8Xp&!$fg3!6l}%]!,D]%]y!$:K6!8=&&!$fg0!8Xa%]z!$:X4`!sW2!t:%!0kK%]{!s3$!$:[4!sF'|eQ]|!'j;-5@O2S]}!$:h1!sD+AO2S]~Q!&6h-]!'RI$!vy$!s3,!zk/!s;&!$;,;BO2S^!-~`%^1!zx%^!FCq0Q5>Q!sI&!$;&;CO2S^!%VG%^3!w'%^!0lx3Q!sI&!$;&8DO2S^4!sj&5!zx2!s?&!$;,8EO2S^!'Qn%^7Q^6!zx2!sB+8eQ^!#nZ'!s%$!0h7,!0gQ~!0gQ+!'hp~!'hp7EO3S^9!s-&:!'hpS^9!$gf3!0fqS^;!w:1JQPKQ!0fL4P!'1n%^!%3?%!#K5,^<O!$g`@!$gT7S^=!+`^$ip+04k!,&D55GO2S^>p!%_0&Pp+04^!~k$!,&DB5FO2S^!%~q%^!'we%^A!u15AO!$@B~!$@B~!$@B\]K!$@B3]KO2S^B!$@B2Y!$@B,Y!$@B,]M!sc%^BO2S^CeQE[Q^CO1S^DeQ^DQFwQ]H!#Pc5Z!#Pc'^EQZW!'gn+\~O2S^FQWvQ!'gn7^G!$@k0!#Ls$ZW!s_&H!$@k1]HQ^EO2S^I!sM&!$eU$S^JQ!$@k4^I!uC%]IO2S^!v#$LO2S^M!$@k&^JQ^M!$@k+]!/%C+^!%uE%^N!t6&1aQ\!5IL%^OO2S^P!$@v/]HQ^H!$@v,^PQ^NQEZ!u@%Q!$@v1^L!$@v+^K!$@v3ZW!sv$IQ^G!$@v'!uo$QZW!s:$!'gn-]R!#UB$^Q!wT,[O1O1S^RQWZQ^G!#~@%!40O$S^S!'gnD4!4VK$S^T!yf%!}9%W!,4J%^U!t@&!$q;+^V!#WU+^TO2!#WG4^Q!yL,^!#bq$^WO2S^X!#V}2!20;%^!$ki&S^Y!#Op@^X!sa,E{O2S^Z!sK/^WO1S^[!#SYd^QQ^Z!#Q$h]X!#Vu-^WQ^!$i0&^!3>&%17!s=%O!'gn6^Y!#Vu+!wL+n!w,$!#x<$S^\O2S^]!#VxI^V!sb&!v]%^!vHdUQ^!%66&^U!#V{/S^_!&ec%^]!#V~3!-0p%^`O2S^!?nD%Q^`!#V~$^b!x}&cO2Q1rQ!sG/!#V~-^dQEzQ^aQ^c!sJ0O!v1$e!#V~'^aQ^a!#V~%^!$m&$!s1%Q^a!#V~E^bQ^e!vGd`Q^!>T9&!ul%f!'gn?^d!#V~5!uN$g!#V~Al!#Pu%^hO2S^i!#V~-^gO1S^j!#Qg2^hO1S^!GM7%S^!,~+C^gQ^!7gr&^jO2Q^i!#V~%^k!#V~U^hQ^!&fi&!tT$!#V~%XO4Q^l!#V~>mO4O1S^mO2S^!,}X/^nO1S^o!#W+7`!#61$pO2S^!$i-/^qO1S^r!#W+1_O2S^s!sN0sO1S^t!#W+K5!0jv&^uO1S^vO2S^w!#W%1!s7$!#W%-^wO2S^xQ^w!#W%,^w!#W%-^x!#W%R51!tX'yO1S^zO2S^!~f$|!tG$!'O2'!ub&X!uZ$!$iN&Z!4v`g4!9-y14V!#W44!'4d0!t<'!#Vm'!sR&\4!#W4-]p!#W%53!#W%1]!&3~'dQ5:!#U>&O2!sd$!#O</o!#W%7!#UN&^}O2S^~Q1uQ^!0&v4!#U['!#W+,]!5:f%]t!#Vl4s!#Vl=;O2S_!,RD%_1!#Nr1!s?&!#Vl8<O2S_!%eh$S_3Q_2!#Nr1!sB+4eQ_!%dC&!9/$44_Q!#Vl1!9/$']y!#V_3!9-v:!#U;&_!%dZ%_!%dZ7!9-v5]!6/9%]{!#VO6!9-i74!,GF%_6!#VO4!9-l74!1AX%_!uf$!9-o4!sF+8eQ_8Q56!#T\+!#VB&^2Q!#V5-^!+ly'^3!yo1!#TO'!#V,0!#TE&_9!v>&9!#Ux44!#Ux4^!'$/%^7!#U`46!#U`4^!1>J%_:!#US2?!#US4^!<Yk$S_;Q^!4yr1!sB,<eQ_<!'gy~!'gy~QQ]!#Td$_=!'gy&_>!tMD!'gy~!'gy~!'gyz!v[+!#Y+F_=!w8&?!'gy~!'gyn!#4U$S_@!'gyG!#3-$!&bA+_!+O[%_B!'gy~!'gyT!@`G%_Cp!':R$!sC%!s3$!&<Z4kO2S_D!sc$!&<Z-!@Q9'!u{&_C!&<Z$_DO!&<Z/5IO2S_!2VO%_F!#7K%!-9Q%_G!#7&%!s6'HQ1lQ!sT+Ip+04!7]{,Q_E!sS$!&<]'!%js$!sx$Rp+04Sp+04]p+04`p+04a!&<]:!Dri$S_!%P4&!#\h0HO2S_!,Q6%_!$~9$S_!/RQ+_!$}n%_JO!#\h~!#\h~!#\h\^S!#V$$^Q!v-+^Q!s9&!1G4$!#\m/[!#\m,[!%E#0^S!';m$!sp'^X!sh'!'gy3^QO1Q^RO3Q^S!'gy0^V!#IP+!J$,$_NQW[!#X[+E!'A:$_O!'gyD4F!sR&P!#X['^!&jE$S_!ud,_Q!#XP+_PO!#XP6V!#XP+_!45Q$_!sk$S!#XP-^\Q_R!#XH&_T!#Q:@_S!sY$^!s@/_RO1S_U!#X=eVQ^^Q^_Q_RQ_!#T|&!t#$!#>L$!s=$O!'gy6_T!#WE+!vA+!#WE$!#Cx&VO2S_W!#WEI_Q!w;'{O2S_X!#S|h^f!#W=-_Y!&j3%_W!#W=3^!~R&ZO2S_!@u7%Q_Z!#W=$_!5zK$S_]!#5w$!sG/!#W=-_^QEzQ_[Q_]!sJ0O\O2S__!#W='_[Q_[!#W=%_!#[S$!s1%Q_[!#W=E_\Q__!v?c_ZQ_!9[D&!ul%`!'gy?_^!#W=+]c!#W0%^nO2S_a!#Vh']d!#QF/^!0j~$3S_b!$-XCc!sc$!$,a$dO2Q_a!#VX&o!#VXVnQ^o!#VX&o!#VX+YO4Q_bQ4fQ]!1pW+]g!#V,7!6Po$_cO2S_d!#U]-_dO1S_e!#V,1`O2S_!1qT/_!5vd-^{!#UO2!+|H+^|Q^{!#UD-{!#UD/|!#UDS2!#UD%_gO1S_hO2S_iO2S_j!vU$!'Q7'!ty&YY!#UD/c!#UDg!9@514W!#UD4!%,>$!#UD5!G>$/\3O2S_kQ4tQ^!&hN3!$'7'!#U?'qQ!#U?']rO2Q^!-Ow1!#TR&!#U7-]tO2S_lQ1uQ]t!#U+4s!#U+41l!#T2&S_!vg&_!6@<3!#TU45:!#T+&!#U#22!#U#==O2S_!5L\%_oQ_n!#U#2!sB'peQ_!-V@%4!9@U44!9@U,]zO2Q_!%l/4!9@K5!#T7$uQ]{!wu0!#Th%!9@K:!#T:'!-V@%_!-V@64!9@K74!9@K94!9@K74!1=u%_r!s3$!#Tr4!sF'seQ_sQ56!#T8+!#Tr'!$3f'mQ^5O2Q_!-\Q1!#T0'!#Tj,!#T0$uQ^7!#T_46!#T_41l!#T3+!#[X%_!#[X4^!1<$5!#Sy%!#Tg2>!#Tg4_!2u1%_uQ_!2uM2!sB+veQ_v!#Tg~!#TgV!#T+~!#T+~!#T+~!#T+;!'h%$!#T+I!#Sv$!'h%~!'h%^!#Sc@R]Q!#SX&_B!'h%~!'h%T!A4>%_wp!%//$!#SM+m!#SM4lO2S_!1,S34!Gqa'!#SM&!1,S%_!1,S15JO2S_!-cN&:!tM%!#5x$l!s3,S_z!~b$!07|%_{p+04n!#SG-y!sS$!#SG+!sp$;p!#SB&Tp!$0o&!uX$b!#SG:!E@Z$S_!+;d%!#SG$_!-Kg%_!FV;%_!-N1&aQ_!--?%_|O!#S:~!#S:~!#S:\_O!#S#%!$%~/!s9$_OO!#S:3\!#S:,\!#S:0_O!#S:%!sp&_S!sh'!'h%3^VO1Q_NO3Q_O!'h%0_!$+o,]O1O1S`0QW\!#S:+F!'A@$`1!'h%D4!CEL$S`2!#S:'_Z!#S:$`3!ud+`!6p%,`!%+E+!#S:,_!$+d,`!4a6$`4O2S`5!#S:-_VQ`4!#S:&`6!#M7@`5!sY$X!s@/`4O1S`!-X:e_QQ_XQ_YQ`4Q`!-W:&`!-W:+!s=$O!'h%6`6!#S:+!vA+n!vW&!|E$`8O2S`9!#S:I`3!w;'{O2S`:!#Oyh_`!#S:-`;!'h%%`9!#S:3!$e6%`<O2S`=!x_'<!#S:$`!-VN$S`?!#5d$!sG/!#S:-`@QEzQ`=Q`?!sJ0O\O2S`A!#S:'`=Q`=!#S:%`!-|7$!s1%Q`=!#S:E`>Q`!82pc`<Q`!+r'&!ul%B!'h%?`@!$'Q5^O2S`C!#SG%]!vI$D!$'1-`CO1S`EQ]iO3S`F!#S?B`CQ`E!tb'EO2Q`D!$Zq&g!#S?U]fQ]!1pk&]g!#S?+ZO4Q`FQ4fQ]!2Cn+]k!#S?7b!#3`$GO2S`!-V6/`HO!%lN2aO2S`!1,j/`IO1S`J!#S?'_i!#S?1!s7$!vM%_jQ_i!#S?,_i!#S?-_j!#S?S!2D#&`KO1S`LO2S`MO2S`N!vU$!'QB'!t|&Z;!#S?-[P!#S?g!2Cz14XO!#S?3!2Cz:!#Rl&!wd&oO2Q4tQ_l!sN056!$$6+!#S<'!5rL'!$%U$!#RP$O2Q]t!#SD1s!#SD4_mO2S`OQ1uQ_m!#SD3!#Rb'!#SD,_!#5S%_!$Q>4!#Rg35:!#R>'`P!#S<2n!#S<=>O2S`!-V_%`RQ`!3K@2!sB+SeQ`S!#S<%!2Bx44aQ!$%=1!2Bx']{!#SF3!2Bk5!#R`$uQ_q!w|0!#SF%!2B[5_!#}r%_7!#S96!2BN7!#RC&`T!#S<4!2BN74!2B-%`U!s3$!#S<4!sF'VeQ`VQ56!#Rb+!#S<'6Q!$%0/!#RS$O2Q^7!#SD16!#SD4!#Rb$uQ_t!#SD4!1,B5_!=]J%_!=]J3!#Rg45:!#RK'`!8]}2_!5xb2_IQ_!FoO2!#t2&`XeQ`X!#S1~!#S1~!#S1~!#S1~!#S1o!'h%$!#S1O!'h%~!'h%^!#S1@SA!#S1-!'h%~!'h%S!A8M%`Yp!%Yo%!#S1'!AP944!}-$Z!sc$!#S1-!$dk$!#S1+`Y!#S1$`ZO!#S10KO2S`!&9z$S`\!#5s%!8o[%!#5O$!/8b%`]Q1lQ!sQ+^p+04!2D9-`[!sS$!#S4+;p!3:a%!#S/$!s:$!u<$bp+04c!#S4:l!#M;%!/m+&!#S4$!1+u$!tX&!/Oc+`!#9u%`_O!#S1~!#S1~!#S1\`!'gk%!#|_0!s9$`1O!#S13]!#S1,]!#S10`1!'g~$!sp'`5!sh'!'g~3_QO1Q`0O3Q`1!'g~0`3Q]`QW^!#Rz+!Cq<$S`a!'g~D4!Cne$S`b!#Rz'`!8Y~$S`c!x],c!#Rz,bO!#Rz5`3Q]bO2S`!+;m/`8!s<$!#Mv%!+;mA`d!sY$:!s@/]bO1S`!+;me`3Q`:Q`;Q]bQ`!+;m&`!+;m+!s=$O!'g~6`!+;m,!v1+n!vG&!#A^$S`g!#RgJc!w$'!%/<e!#OK$`B!%/409O4Q`g!#Ra3!%7U$S`hO2S`i!wf'h!#Ra%!/TU$S`k!#5<$!sG/!#Ra/lQEzQ`iQ`k!sJ0!#Ra$m!#Ra+iQ`i!#Ra&!#Ls$!s1%Q`i!#RaFjQ`!'@,c`hQ`h!xW'!ul$n!'g~?`l!#Ra+^s!#RT&jO2S`o!#RT'^tQ]lO3S`p!$V?CsQ^!+;O&^tO2Q`o!#RL&!$V?V]jQ]!$V?&]!$V?,[O4Q`pQ4fQ^u!#QR'^v!#RL7c!%Wd%`!$Ui/`qO1S`!$Ui2!~&$!$Ui/`sO1S`!$Ui+`M!#RL1!s7$!vE%`NQ`M!#RL,`M!#RL-`N!#RLS4!&??5Z!+gT/Z!+gT/[9!#R@g!&+N&!#R@&Y!#R@4!&fk0!t<'!$SN'!sR&]q!#R@$`O!sN056!#}J+!#R@&_!/{a'dQ_1O2Q_!%+j1!#Q^&!#R8/!w2$uQ_3!#R542!#R55!/UR%_!/UR4!#Q`35:!#Q7+!'az2`Q!#R5=?O2S`!2pD%`wQ`v!#R52!sB'xeQ`!&?'&!#QM&!#R5,!+8#&26Q_6O2Q_q!#R'3!#QR&!#R'-!#{<%_7!wg0!#R'%!#QR&!#R'-!-'U%_r!#R'6!#QR2!#C6$!#Q2&y!#R'4!2;|2!yD%!1YP%`z!s3$!#R'4!sF'{eQ`{Q56!#QI+!#R''!1'l,_:O2Q_!#XG1^!1'd5!#QL$uQ_;!#Q{4>!#Q{5!0OA%_u!y55!#QN3!98f2!#QK%!sH-{Q_!1'Y2!#r[&`|eQ`|!#Qp~!#Qp~!#Qp~!#Qp~!#Qppu!#QpTt!#Qp~!#Qp{h!#Qp/!'g~~!'g~R!Abw%`}p!';Y$!#Qp+o!#Qp4nO2S`~!sc$!#Qp-!~G$O!#Qp,}!#Qp%~!#Qp1LO2Sa!%7U%a1!#5`%!9B4%a!#Qs&!/9X%1lQ!sQ+3p+050!#Qp,a0!sP$!#Qp+<p!,pU&!s5$Vp!$RB&cp+04d!#Qp:m!#L1$a!70'%!#Qp$`!$}v%a!7xA%a!#=_&aQa!&IK%a!,7C$!s{$!#Qs~!#Qs~!#QsT!+dN%!#{@0!s9%aO!#Qs3^!#Qs,^!#Qs1a!'h%$!sp'`d!sh'!'h%3`3O1Q]`O3Q`a!'h%0`c!#Ev+_O1O1Sa7QW`Q^G!'h%D^m!'h%$]!#E@$!'fc'a8!'h%:`!z5$7!'h%$a8!'h%0`!'AZ$Sa9Q^pQWbQ^G!'h%;]e!|:$!'h%-a:!'h%?Wp!t+&;!zF,;!'h%Ba9Q^rO2Sa<!#S\-!tz%!{%$^r!#Sd&a=!#Mj@a<!sa,E{O2Sa>!sK/^rO1Sa?!#QKda9Qa>!#Nzh`n!%,-/rQa!2%3&a!6pg+!s=$O!'h%6a=!#Tg+!w<+!#Rk$!,L4%a@O2SaA!#TjIa;!x6'!v]$B!u[cWpQW!?\_$7QWp!%,-0aC!'h%%aA!#Tx3!3P\%aDO2SaE!y@'D!#Tx$a!,m1$SaG!#8D$!sG/!#Tx-aHQEzQaEQaG!sJ0O\O2SaI!#Tx'aEQaE!#Tx%a!-@o$!s1%QaE!#TxEaFQaI!yidDQa!+g'&!ul%J!'h%?a!;48,`I!$To&yO2SaK!#Tx'`JQ^|O3SaL!$$FCIQ`!%dR&`JO2QaK!$T_&z!#TxU^yQ^!0`B&^z!#Tx+]O4QaLQ4fQ_g!#S~'_h!#Tx7!3U=%Sa!@#T/aM!$$C3dO2SaN!sK0N!$TY,!#S~C5!&mk,aO!#UG1!s7$!vl%!#Tu$a!z8$PQaO!#UR,aO!#UR-aP!#URS6!tR/QO2SaR!tA$!'VS'!uS&[8!#UX$[|!#BD-!#UPY!2/%14!2/%/]v!#UF4_!%[M/_!%[M/_o!sV256!#TE+!#UN'!~<$!#UN$`PO2!s\$!#UN/n!#UN4`RO2SaSQ1uQ`!1ZI4!#TM'!#UQ,`!&mC%`!&mC4!#T?%!#UQ/]!%+&$!#OJ1!s<'!#UN-]!5D|$Q]~!#OR1!s?&SaTeQaT!#U>%!2-a44!2-a,`TO2Q_r!#U>3!2-a5`UO2!uu$!&7@%!#U>0!2-a5`z!uw&z!#U>6!2-T74!2-T94!2-T74!#=2$!s0$!#U84!1Zw%aUeQaUQ56!#T/+!#U8&_!5Ah,`WO2Q_!&sO1!#T2'!#U8-!11n%_!6y\4_!4KI5_!%,J%_!%,J3!#TI&!#Tn+`\!#[<2[!sH2a3Qa!/\f2!#Im'VeQaVQ!#8N4!'g~~!'g~~!'g~~!'g~&!%X?'!sSA!%YA$!'g~~!'g~G!-B[$!{=%!7oo+a!s9'X!'h<~05NO2Sa!$fd$!#Po%lQ!s6-!2%h-aYf6p!,d~&Wp!#{Y&e!~W$!'h9B5MO2Sa!%xc%a!3:%%a\!uf,!%hU%!'h9~!'h9~!'h9_a9!u~,9!#P\$!'h96`!#P\,`!'h99a!/P=$2!sz+a<!'h9;a9O1Q^p!'h9$a:!'h9,a;Q_cQWoQ^G!'h9Do!'h9Go!'h95a]!'h9?aD!#O[%!,>~+a^!'h9Ba;Q_eO2Sa_!#O[-a@!s<$!#IT%`!#HEA!sY%B!s@/_eO1Sa!'?Fea;QaBQaCQ_eQa!'>F&a!'>F+!s=$O!'h96a`!#NP,!v1'n!vG&!#=T$Sa!'>FJa^!w$'!#|9e!#K%$aJ!#|90<O4Qa!'>>0X{O2Sa!'=Q&X{!#N4%!'>>%a!'>>%!sG/!#N4/fQEzQacQae!sJ0!#N4$!'>>+acQa!'>>&a!'>>+!s=$!#N4FdQa!'>>cX{QX!-u2&X{!'h9Aa!'>;,`!#|'&_gO2Sa!@RJ'Q`tQ_jO3Sai!#N1CsQ`!#|'&`tO2Qah!#N1%!#M#$!#N1Q_gQ_!#~I&_h!#N1+^O4QaiQ4fQ`!'gB+`L!#N17!3Mn%Sa!3lk/aj!#N13!}q$k!sK0k!#N1,aQ!#M\2!42I&7QaRQaQ!#MQ-Q!#MQ/R!#MQS7!#{}5!'3;&!tm%[RO!#{}-!I;/1!#MSY!2%$14!2%$%]x!t&1l!$xq+!#FB$!uP$tQaS!sN056!#z3+!#MC&`!zd$!#MC%uO2Q`!1UD1!#Li&!#MC/!3kA%`!3kA4`!3kA8!#LV%Sa!8_L%a!8_L4!#Ly3!%{Y%!#MK5~!#MK4^!#PD%^!#Ge2!s?&SameQam!#MK%!2$[44!2$[,`yO2Q`U!#MK3!2$Q5!#Lr$uQ`z!#MK6!2$Q5!#LG$!1I3%an!v+&n!#MX6!2$^7!#Le%!#MX4!2$[74i!#MX'!2$X4!sC&SaoeQao!y4$K!#MX2!96%'mQ_FO2Q_!7vH0!#M%+!#MX-{O2SapQ1uQ_!';g4_!0~\5`!#:a%`^!#SQ4!#M93!%W?2a!';:5a!0qg%aqQaZ!#Mf2!sB'reQarQ!#8$4!'h<~!'h<~!'h<~!'h<&!#MfP!'h<~!'h<F!#M[&aX!'h<~05OO2Sa!+'j$Satp+051!zD$!s9'up+05!1{u-as!#MV$@p+04Xp!#w?&f!~U$!'h<:a!,2|%a!8jK$Sa!7h?&aQa!7HC%!'h<~!'h<~!'h<_!#rg0ER!'h<9a!#MI,a!'h<9a]!#MI&!sz&a_!'h<;a;O1Q_c!'h<$a]!'h<,a^Q`GQWlQ^G!'h<@a^O1Q`G!'h<0X{!&V:%`r!'h<3X!8kq$O2QEUQY]!&Vc;d!&%n'ax!'h<3Y]!vC%ax!&Vc3YYQ!&VX&Z@!#N0%yQEZ!,:8$Q!&VP2ay!s[&!&VPI[!8bb%az!&VE7azO2Sa{O!&VE:!$sC%a!8FO$Sa}!up6g!up,~O2Sb0!#x>1a!%#j%a~!#Oi&b1!#Iz@b0!sa,E{O2Sb2!sK/a~O1Sb3!#MPe}Qb!ske|Qa!3]J&a|!#ua/Qa~Qb!6_v&!u#$!x3&~Qb3!&VE7b1!#Pt,zO!#Pt,[!-&y&Sb4!#PtJz!xp'!#Pte[;Q[!7nT&[;O!&VE5b4!#P|/[UO2Sb5!xv&[U!#P|$b6!xq&7O2Q1rQ!sG/!#P|-b8QEzQb5Qb7!sJ0O\O2Sb9!#P|'b5Qb5!#P|%b!-;+$!s1%Qb5!#P|Eb6Qb!8mRc[UQ[!%S]&!ul%:!'h<?b8!$yg5hO2Sb;!%~:@5!1{R%Sb<O2Sb=!$z/-b;O1Sb>!#Mt2b<O1Sb?O!%N`$b@!#QtBb;Qb>!zp'>O2Qb=!#Qt%b?!#QtUb<Qb!$%/&!tT$!#Qt%dO4Qb@!#Q2%!ua8!1Px%SbA!#QE-bA!#Qj/!#43+!3eR$bBO2SbC!sX0C!#RD3kO2Sb!-8M/b!8kpN5<!#w{,b!/A@2b!/A@2bEO2SbFQb!/A@-b!/A@/b!/A@S5=!#R|5!'[`%Q_k!'h</]!;{50!#Hh%!#R|Xb!#R|1bO!#yQ,_r!t23!#P3+!sH%^!&Ux2^!&Ux%b!-hS2!%I8%!#S?/^!&Ux0^!&Ux'bG!%I@4!#SG21lQ^6!t;&HO2Q1uQb!9\D4!sI&!#SR2^!0R[%b!2R+%b!5@44^?!#SR4^>!#SR6^>!#SR4_!5HF%!%IH7!tH$JeQbJ!#SR%j!#SR4kQ!$P7+GO2Q_H!#SR3k!#SR4_!#SR%_!#SR7l!#SR4`]!uw%`]!#SE6m!#Ro1a!#S;5n!#S;7o!#S;'o!#S;4!3GX%bKeQbKQ56!#p1&!#S;+a!7tv,atO2Qa!#ym1a!7tf@5PO2SbL!#JZ$bMO2SbN!y8$!2%s4!sL&!&T8;QO2SbO!sp&P!yE&P!yE4!sI&!&T88RO2Sb!2'Z%!yR1b!3dv5!s]+SO2Sb!#^`%bR!y_2!s?&SbSeQbSQ^;Q!&N[%57p!'GP$!&N[4UO2SbTp+04Fp!%De&!$qU$!&N[CTO2Sb!'Z1%b!&22$Sb!%[t%!#EV,bWO!$E]~!$E]~!$E]\a}!#J+$!#HV-}O2SbX!#MW2!3Jr,4!3Jr-b0!sc%b!v}$YeQE[QbYO1SbZeQbZQFwQaz!#Hy5h!#Hy'b[Q[:Q!&N22!#D`%:!&N2$b\!&N21azQb[O2Sb]!sM&!&N2%b^Q!&N24b]!tr%a{O2Sb_O2Sb`O2Sba!&N2&b^Qba!&N2+a!#42$Q1aQb!'47%bb!t6&^OO2Sb!4580azQb\!&N#,bcQbbQEZ!u5%Q!&N#1b`Q!&N#'b_!&N#3[:!sv$]!&N#-!ud$!vD%!'gw1[UQ[UO3Sbd!s:-8!tz$!;zt$SbeO3Sbf!'gw$bg!'gw'bdQbgQb:!s2$f!'gw+beQ[8QUoQ[8!'gw6[8Q!'fU1[UQ[8!'fl:R!'fl-R!'gw6bheQbh!'gw8[!'er$SbiQ[R!t1;S!t1/S!'gw1bjp+053!'gw$b!2#?$Sbk!zF,!4\g$blQ[RQ^G!'gw4!sg&!'gw'bkO1Qb!N[w$!'gw&54!'gw-[!-f`$!#TZ$1Sbm!t;,!2#8$bn!'gw/54!'gw$bmQbnO!'gw1W!sx$}!u}&o!u<$o!u<&pQbBQ[}Q^G!'gw7bpO1QbB!'@@$WQbo!'gw3\0!tx/!tu,!3HM$bq!'gzA\1!se9!2tV$brO!'g}~!'g}=\!'g}j5>!'g}3!s9$!#G#1>!'g}a5>!'Z'$=!'g}~!'g}~!'g}~!'g}45!0O{'b!=Li-!#@}$!;d23!sE+!0QX'bu!'g}75=!sG+!0@V0!#@[$!=AG0!'g},5KO2Sbx!sw6!'Y1&Sby!'g}?5!0QK'bz!'g}O5LO2Sb!>oS55!'Ul'b|!u@/PO2Sb}!tV<!0Q['b~!'h$6RO2Sc!<wN9!sK+!0P3'c1!'h$75>!sG+2!'h$?5!0QN'c3!'h$9!Dn3h5!Dn3:5!Dn3H5YO4Sc4!'h$1c4!'h$J[O4Sc5!'h'_!Dn3-5!Dn3A5X!'h'@56Qb!EAC;55!'h'4W!tC&Qb!EAC%5!Dm~$5T!'h'fZ!'h'2!Dm~&5V!t^$!'h'V5!Dm~E55!'h'~!'h'~!'h'~!'h'q]O!'h'951O2Sc6Q\WO4Q!'wy1!sg/i!#3&'!=,-&!'Z}'WO2O2Q\V!#4r07O!'enBk!sy+8!s;,oO2Q\PO4Q!'zV'\RQDbQ!'yx$!'h'L!>U:&!t_,0O2Q\^O4Sc9Q!'w]'\\QARQ\!5P~4\5O2Sc:!u;DjO!'h'8X!v3%XO4Sc;Q!'y['\Z!'h'8^!v&+<!#6{&Sc=p+04\Q!'dk$[!0Qx[!'h'31;!'h-%O1Sc>!s/%!s$=Sc?!'h0%c?O2O3Sc@!'h0;!st$!'h00PO1ScA!sI&cA!sD$?bO4ScB!'gr%!u^'!'gr2GQ!'gj/cC!u}'!'gj-\!;g0-cD!'go'jO1O3Sc!H\8,ScFQ!'go-c@O2Sc!-%`%!'go'\oO2QcG!'go2c@!'go@!uC$O4O2Sc!>+z%!'go$!s^$cH!'go<c:Q@cO3ScIQ!'gd'XzO2QcE!'gdVc<!~@+\YQ\!{g06O2Qc;!s8/8!{E+!{z2Db!{z&!}#D\U!t<%!#3I3c7!|h$VO!'gd5\!4-t%c!<%T$!u708!|X3!;fz$!~r4;w!~r+!'gd$]!'ka&o!'gd'\!'gd:cFO2ScK!'gd'\5!'Z:Ip+!KpO$!'Yk$cL!'Y[/oO!'Yk/50!s627O!'Y{4cMQ2OQcLQcI!zu$f!$k@$!'Yy/c!;wi$!'f]$cIQ\5QcD!'eu%cI!vu-!4KU$ScNO2ScOQc:!sK61^!z5%!#bE$2O2QcOQ@dQc:Q!?EQ%Q<O!sq'!'fB1c!+;n$4Q!0Pi%!sf$ScP!#Ww%cPQcNQEZQ\4!sE&!'f?,!s:%LX!;kV+LX!'f?-cKO1O;!'e,%!wX$cMfJ!'cR/!#C}%!~T+ECQc!>~6$!#y9&!'cR%2!~{&c!9mD,O1ScQ!#Ut+fLQ!'cL'2QcJ!xnNQ!xn,R!x^@1!s628!xn7S!xn$R!'c5+kO1O1fK!xu6RO2Sc!5Ao&!'_p+!si$O2QcT!'_p/c!7@d$!'c5/2QcQ!#XJ$!'c%&3Q1aQ]!/vX%cU!u}NR!u},V!um@2!s629!u}7W!u}$!'a2&l!wg$!ux5VO2ScX!ux5W!ux&X!ux1V!y1$!'bj0!'i^&cU!y2/QbBO3QcUQEO!st%!tW,!'bc,]!6'r%cYQMf!se'!#eI+bqO!'b\6c!;m>,O!'ba&]!5Uo%cZ!sq9r!zp%[!'bZ3cZ!st,Qc[!$2z3!%G5$L!;n8-c\O!%]6'!47^%c]!sF/^QEZ!sA%!s<+!$3G/c^Qc]!'biH`!2]A%c!;l6-c`!$3O7c`O2Sca!#7B%!$3O3_n!sq&b!sq/c!#iY45!#>a%O1ScdO2Sce!$3T1c!2Ee$Qcd!$3T&cf!$+R@ce!sa,EkO2Scg!sK/cdO1Sch!$00dccQc!$W`ccbQcb!#6S%cbO!9%P4cdQc!$Uf&c!'W?+!s=$!$3Y7cf!$3Y+c!20~/c_!#8E'i!$3YIc`!s_&!9%gfc_Qc!;j3&c!;j3<ci!%+u2`!0jJ%cjO2Sc!&l?$aQcj!$3i$cl!y-&m!#R3$!sG/!$3i-cnQEzQckQcm!sJ0O\O2Sco!$3i'ckQck!$3i%c!0\$$!s1%Qck!$3iEclQco!vIdjQc!'0a&!ul%p!'b}?cn!$3i447O2Scq!$3iA!9%e&crO2Sc!-ou/cqO1Sct!$-a2crO1Sc!K&M$3Scv!$3iBcqQc!$^_&ctO2Qc!-p5&cu!$3iUcrQc!2de&!tT$!$3i$43O4Qcv!$3i>!9%e&c!-p$/c!-p$0!#4H+!1AL$cxO2Scy!sX0yO1Scz!$3l04:O2Sc{!sN0{O1Sc|!$3oLKO4O1Sc}O2Sc~O1Sd0O2Sd1!$3x1!s7$!wk&Y!s7'Sd2Qd!,I1-d!,I1/d!,I1S5!0TC&d3O1Sd4!|Q$d!3b%&!%T#&!ub%^?O!$`#,_!+sP2!$4%W5!9&Y151O!%\~253!$/+/!t<'lQbO!$43-bO!$431b!%,T$Sd6O!$433bQ!$431b!+o?'dQ5:!sb'O2Qd6!$-10!s@&!$432b!7M=%d!%ZB%d!@d84b!B-h8b!9+Z%d!<v@%d!<v@4!sI&!'328VO2Sd9!sj&!'+Q2!s?&!%]d8WO2Sd!Iz4%d<Qd!IzP2!sB+=eQd=!$4S$59!$4S35!9''25!9''0!s5&Sd>!$4j25!9'-:5!+hI%d?O2Sd@!vo$!6U;65!9'1:5!9'1%d!%R<%dA!$5/55!9'175!7S9%dB!$5<35!9'475!9&o%d!#lA%!$5?2!sF+DeQdD!'bx/]O2SdE!$5L1!sD+^O2Sd!,tL&!&1_$d!6T=&Q1l!s3,!z^/!s;&!$5i;_O2SdG!$3;$d!$;x%dH!$5f3!sI&!$5f;`O2Sd!7M?%d!3U\%dJ!zx4!sI&!$5f8aO2Sd!&2L%d!4sa2dK!$5i=bO2Sd!9X,%dNQd!:k12!sB+OeQdOQ!#=94!0M\~!0M\~!0M\~!0M\4<O3Sd!:mO%dQ!'cjSdP!$c<sSdR!x<6!0M\DnO2Sd!6_Y%dT!#LP-dSO!$cUmSdU!$cX1dO2Sd!7`h%dWp+05F!}r$!s9'Xp+05!KJ[,QdV!$cX$Up+04mp!+[@%!#6-$<!+~0CcO2Sd!$ce$!ul&!5/^%!ui/ZO!$=4~!$=4~!$=4\cc!$=43c!vK$[!$=415!#]D$Fs!s2'!$=4&ce!sc%d[O2Sd\eQE[Qd\O1Sd]eQd]QFwQc`!#RY52!#RY'd^Q`QQFxQUqQ^FQ!'d^7d_!$=R0c`Qc!;f/2c`Qd^O2Sd`Q!#T~$!$al$SdaQ!$=G4d`!u,%caO2SdbO2Sd!un$d!$=G&daQdd!$=G+c!2O=&aQc!'x-%de!t6&]3O2Sdf!$=G/!to$!$=G,dfQdeQEZ!#Vf$Q!$=G1dc!$=G+db!$=G3`Q!uS$`Qd_!$=G'!ud$Q`Q!s:$!%5d%:!tm$!<D7-dg!w8,3O1O1SdhQ`vQd_!$:l%!9SR%di!'dM$L!&2`>!9/$%d!,S9%!|r%]!$90%d!9[--d!$|u%1aQdl!#Y9+d!;s7%!#Y'0dg!y5,dh!y%%!~c$n!#X\2j!#IL$dm!#X\&d!46/Adn!sa,EkO2Sd!3dd/dmO1Sdq!#U3ddgQdp!#RUhcp!#Up2QdmQd!0}H&!t|$!#LE%mQdq!'dW7do!#XT+!wQ+!v%$d!9[=$SdrO2Sds!#XWIdl!sb&!vb%t!vMdkQd!&-b&d!9[C5Sdu!&b>%ds!#X]2]~!z-&vO2Sdw!yZ'v!#X]$d!-Fj$SdyO2Q1rQ!sG/!#X]-dzQEzQdwQdy!sJ0O\O2Sd{!#X]'dwQdw!#X]%d!'],$!s1%Qdw!#X]EdxQd{!vLdvQd!5~t&!ul%|!'d\?dz!#X]59O2Sd!7,[A5I!#RT&~O2Se!7,[/d}O1Se!7,[3d~O1Se!$-?$3Se3!#X]Bd}Qe!,zu&e1O2Qe!7,[&e2!#X]Ud~Qe!4g0&!tT$!#X]%5O4Qe!7,[>5JO4O1Se4O2Se!7,9/e5O1Se6!#Xc7!28L$e7O2Se8!s[08O1Se9!#Xc1<O2Se!396/e:O1Se;!#XcL!1%h&e<O1Se=O2Se!4h92e!4h9+!wc%e>O2Se?Qe!4hD-e!4hD/e!4hDS5!0SX&e@O1SeAO2SeBO2SeC!tG$!''0'!ub&_K!#Xc$ap!#DZ-!#X[Y!:%x%1!#X[&3!#X[4!'_%0!t<'!#X<'!sR&bR!#X[-d8!#XP5U!#XP2!9\50b!9\5'd8!#XP1!9\58!#W&&eDO2SeEQ1uQeD!#XS3!#W7'!#XS,d!-:;%d!5v=4!#W%%!#XH8XO2Se!B`%$SeG!#PN1e!B`B=5YO2Se!8#;%eIQe!-t}1Q!sB+JeQe!$eu%!#Vj'!#XH,<Q!#XH1!&F}&QdA!#X;3!#Vl&!#X;3!#Vo%e!1'E%e!<B]6!#Vy'!#X8,d!9_]%dC!#X'6>!#WR1!to%!1%9%eL!#X'4?!sW2!tk%!+0P%eM!s3$!#X'4!sF'NeQeNQ56!#V8+!#Wv&dIQ!#Wi/!%`]&Qd!1-]1!#V''!#Wa0!#Uy&eO!v>&O!#WT4K!#WT4d!,~|%d!?2/4d!:-u5d!-w}%e!&hv2d!-Js2dXQd!=rw2!#O5&eQeQeQ!'dI~!'dI~QQ]!#UK$e!5?/'eS!tMD!'dI~!'dI~!'dIz!v[+!#YcFeR!#YU$eT!'dI~!'dIn!#yR%eU!0MDHnO2Se!'/g+e!$mK%eW!'dI~!'dIS5!JDH$SeXp!'cA$!sC%!s3$Q1iO2Se!E-K$!&9$%5HO2Se!&cr35!JDQ'!u~&eX!&9$$e!&cr2fO2Se!&cG%e!&cr%5!+9J%e]!#6z%!s6'^Q1lQ!sT+!td$!K}=,Qe[!sS$!&9'+Vp!%g3&op+050p+0!#iQ%p+05>!&9'95G!#RT$e!#UW+!#\H-eO2Sea!#KY$e!$'4$Se!&^N+e!%uU%e!/I;$!t0$!#\K~!#\K~!#\KSd!3jD%dg!v-+d!4=i%diO!%A725!2EY,53!%A70di!'88$!sp'dn!sh'!$58-:Q@aQdgO1QdhO3Qdi!'88-;Qdl!#I@+4!#I@$dQ]}!#XZ+b!'=]$ee!'dL$!#XZ?!J:,$Se!5}G+dv!#XO,e!ui,eg!#XO+e!5}A7dl!#XO+edO2O1SehO2Sei!#XO-drQeh!#XG&ej!#Q/@ei!sY$!1Y}/ehO1Se!$-IedlQdtQduQehQe!#Tv&e!1a]&7!s=%!'dQ7ej!#W?+!vA+!#W?$v!|J&lO2Sem!#W?Ieg!sb&EkO2Sen!#Sqhd|!#W73eo!&fc%em!#W72^!$9P%epO2Se!K:?%Qep!#W7$er!ww&s!#6<$!sG/!#W7-etQEzQeqQes!sJ0O\O2Seu!#W7'eqQeq!#W7%e!#[R$!s1%Qeq!#W7EerQeu!vDcepQe!&:-&!ul%v!'dV?et!#W7+c{!#W&%e5O2Sew!#Vb'c!5{V0e6O!#VR%x!$01C{!sc$!$/:$|O2Qew!#VR&6!#VRUe5Qe!1'T&!tT$!#VR%6O4QexQ4fQc!4iQ+d0!#V#7!2G-$eyO2Sez!#UW/zO1Se{!#V#1=O2Se!-xK/e!-xK%i!|8$B!#UI2B!|z,CQeB!#U>-B!#U>/C!#U>SO!#U>&}O1Se~O2Sf0O2Sf1Q!#U>%!3g]/_!3g]/`^!#T02!#UFW!&N]&!#UF&4!#UF46!#Os/!t<'!$,G'!sR&bUO2Sf2Q4tQeE!sQ056!$+m+!#UA&d!7\Z,d:O2Qe!7UC1!#TT&!#U9-d<O2Sf3Q1uQd!7\J4!#TW'!$-[0!#TM&!KGR$_Qf4!#NK3!#TW35:!#T-&!#U%2H!#U%=ZO2Sf!Ao+%f6Qf!;Kp1Q!sB+7eQf7!#U%%!#TA&!#U%,!2j-&26QdBO2QeK!#Tw3!#T9&!#Tw,!#T9$uQdC!#Tj6>!#Tj4!xK%!#T<%f!$1q%f8!#Tw6!#TF2!#CQ$!K%o95!K%o75!+,g%f9!s3$!#Tt4!sF':eQf:Q56!#T:+!#Tt'!&7%,dLO2QeO!yJ2!&7%5!#T2$uQd!;%,4d!;%,51l!#T5'!Pi,%Qf!'8C4!#T?4!'882d!<o75e!C64%f<Qe!Ar12!sB+=eQf=!#Tl~!#TlV!#T1~!#T1~!#T1~!#T1;!'dN$!#T1I!#S{$!'dN~!'dN^!#Sh@R]Q!#S]&eW!'dN~!'dNS5I!#SR$f>p!'cF$!#SR+J!#SR$f?!#SR/IO2Sf!5[n$!#SR-IO!#SR0f!L[L%f@!#SR1gO2Sf!Av]&:!tP%!#5s$l!s3,SfBQ1lQ!sN&SfCp+05!Jsi,QfA!sS$!#SL+Wp!%m%%!#SG$!tb$;p+0!#7z$?!#SL:!Gy[$SfD!#SL-e!&eQ%f!2iB%f!2xB%1aQf!-d\%fDO!#S?~!#S?~!#S?\ee!#S+%!$%}/!s9$eeO!#S?34!#S?,4!#S?0ee!#S?%!sp&ei!sh'!+8e3dlO1QedO3Qee!+8e0e!$+s,5O1O1SfGQ]~!#S?+!Jf7$SfH!'dQ$!#S??d!sR&I!#S?'ep!#S?,!Pu#+QfJ!#S?+f!{]$pB!#S?0e!$+h,fGO2O1SfKO2SfL!#S?-elQfK!#S?&fM!#M7@fL!sY$n!s@/fKO1SfN!#S?degQenQeoQfKQfN!#K&%f!54C+!s=$!'dV7fM!#S?+!vA+n!v\&!|J%!uT$P!#S?I!%ED$ep!#S?$fQ!#Oyhev!#S?3fR!'d[%fP!#S?32!~\&SO2SfT!xd'S!#S?$fU!ww&V!#6%$!sG/!#S?-fWQEzQfTQfV!sJ0O\O2SfX!#S?'fTQfT!#S?%f!$mb$!s1%QfT!#S?EfUQf!+<0cfSQfS!xe'!ul$Y!'d[?fW!$'P5;O2SfZ!#SL%c~O2Sf!,@f/fZO1Sf\Qd2O3Sf]!#SDBfZQf!,@N&f\O2Qf!,@N&!#R:$!$\OR~Qd!4>m&d0!#SD+7O4Qf]Q4fQd3!#SD+4!#SD7:!#3j$^O2Sf!,@[/f!,@[0p!6yc%f`!sK0`O1Sfa!#SD'f0!#SD1!8hK$!}#%1Q!M:v&!zW$f0!#SD-f1!#SDS!KX[%SfbO1SfcO2SfdO2SfeQ!#SD%!1P&/_!1P&/a3!#SDg5!#SD15O!#SD37!#SD:!7%W/b!7%W%!>E&0Q56!$$=+!#SA'!6GW'dQ5:!#RU&O2Qd!6GW1!#Ro&!#SI-f4O2SffQ1uQf4!#SI3!#Rg'!#SI,e!%h$%e!%h$4!#Rl35:!#RC+g!#M$1!s?&!#SA8[O2Sf!>oz%fiQf!&`11Q!sB+jeQf!>nt%!#Rc'!#SA,!B<O&!$%D'!8~2&QdC!#SK3!#Rr&!#SK,!#Re$uQf!2/[0!#SK%!#Re&!#SK,e!+Sc%eM!#S>6@!#S>7!#RH&k!#SA4A!#SA7!1QB%f!s3%!#SA4!sF'meQfm!yJ$!&<j2d!;0~,5:!#RX&O2Qd!;1-1d!;1-5!#Rg$uQf!'9^4d!-~,5d!/RE%d!/RE4!#Rt35:!#RX+n!#Yb2!Cax2e_Qe!/R@2!#tA&foeQfo!#S>~!#S>~!#S>~!#S>~!#S>o!'d[$!#S>O!'d[~!'d[^!#S>@SA!#S>-!'d[~!'d[R5J!#S>%pp!%Wp%fq!#SA+K!'9l35JO2Sf!sf%!#S>-!s=$sO!#SA/p!#SA%rO!#SA0hO2Sf!0X\%f!1N6%5J!#SD-!/ZV%fvQ1lQ!sQ+wp+05!L{s,Qft!sS$!#SD+Xp+04Yp!#S?&2p+05<p+05?p+05@!#SD:I!#MK%x!#SD-fA!#Gf%!,OF$Sf!&4q&aQf!%m5%fxO!#SD~!#SD~!#SD\fH!#S1%!#|r/!s9$f!5A=$!#SD/5!#SD,5!#SD0fH!'dd$!sp'fL!sh'!+8o3egO1QfGO3QfH!'dd-=QfJQcxQ^0!#S5+!AnM%f{!'dd$!#S5?e!sR&|!#S5'fS!#S5-}!xb,}!#S5,|O!#S55fJQczO2Sf~!#R}-fO!s<$!#N+$g!<n6Af~!sY$!#LJ/czO1Sg1!#R}dfJQfQQfRQczQg!$OL&g!$}G+!s=$!'di7g0!#R},!v1'n!vL&!$6Y%g2!#RzJ}!s_&!%1,f!#OY$fY!#Rw2!'91%g2!#Rt3!-g?%g3O2Sg!MCW$aQg3!#Rt$g!+=X$Sg!~e$rQ!sG/!#Rt-g7QEzQg4Qg6!sJ0O\O2Sg8!#Rt'g4Qg4!#Rt%g!58f$!s1%Qg4!#RtEg5Qg!1Pycg3Qg!&C>&!ul%9!'dn?g7!#Rt+e!<pf&d!s_$:!#Rg'e;Qd5O3Sg!2WDCe:Qe!&BJ&e;O2Qg:!#R_&4!#R_Ud3Qd!=s/&d4!#R_+8O4Qg;Q4fQe!2V|+e=!#R_7!7p'%Sg!2WN/g<O1Sg=!#R_1?O2Sg!2WD/g>O1Sg?!#R_+d!#R_2d!|a+feQfd!#R_-d!#R_/e!#R_S!L&h6!&]z&!tp%`[!#RS/q!#RSg!2V2156!#RS4!2V2:!#R'&!sR%d!3fv%ff!sN056!#}b+!#RS&e!%#''dQeGO2Qf4!#L#0!#Qq&!#RK-!#Qq$uQeI!#RH4H!#RH4f!uL&!4V3$!#L#/!#Qs35:!#QJ'g@!#RH2h!#RH=!~r$!@Y,%gBQg!@YI2!sB+CeQgC!#RH%!2U?45!2U?,eLO2Q!KfX/!#R>$!2U$5!#Qe$uQeM!#R>6!2Tp5f!&~,%f9!#R>6!2Tc7!#QE&gD!#R>4!2Tc75!2TC%g!}F$!2Tc4!sF+FeQgF!y5$M!#R>2Y!y5'mQePO2Qf;!#R61Y!#R64dXO2SgGQ1uQd!@X14d!=;{5!Khn%Qf!$[,4!#Qd4!'6_2e!&hL2fCQf!xm3!#r{&gHeQgH!#R-~!#R-~!#R-~!#R-~!#R-pu!#R-Tt!#R-~!#R-{h!#R-/!'dq~!'dqQ5K!#R-$gIp!&%U$!#R'+L!#R'4KO2Sg!0j6$!#R'-!s=$KO!#R'-g!MQH%gJ!#R'1iO2Sg!&H<%gM!#5f%!/_+%gN!#5E%!7Lj&lQ!sQ+Op+05!2VG-gL!sP$!#R'+Yp!3M+%!#Q~$!u#$=p+05@p+05A!#R':J!#LA$gP!#R'/t!%0+,g!+4^+g!8la%gPO!#R$~!#R$~!#R$]!<Vx%!#{[0!s9%{O!#R$36!#R$,6!#R$1{!'dq$!sp'f~!sh'!+7f3fJO1QcxO3Qf{!'dq->Qf}!#Ey+!3go$gRQ^2Qd_!'dqDe!%n'%!7@V%!'cS'gSf4fL!&mS1>!tV$}O1QgR!'dq$gS!#SX'?!#L9%!#Rc+gTQe7Q^4Qd_!'dv;c!7FV$!'dv-gUf5!#T'7!5>='^!4p}%gV!t</!'EP+gW!'e-BgTQe9O2Sg!,k62g!+TV$!sD$!#O9%!,k6AgX!sa,EkO2Sg!,k6/e9O1Sg!,k6egTQgZ!#O:hg9!#RU2Qe9Qg!,k;&g!,k;+!s=$!'e37g!,k;,!wA+n!u~$!<:r%g\O2Sg!,k;JgW!sb&!vb%!,k;cgVQg!-Xh&gVO!%,b4g_!'e8%g!,k@0^@O2Sg!L-d%Q^@!#U7%!4nA$Sgb!#8X$!sG/!#U7/cQEzQg`Qgb!sJ0!#U7$d!#U7+`Qg`!#U7&!:Ps$!s1%Qg`!#U7FaQgd!vAc^@Q^@!vA&!ul%e!'e,?gc!#U7+f!8,G&e!s_$f!#U7'faQeCO3Sgg!$$pC`Qf!'Dl&faO2Qgf!$U6&A!#U7Ue@Qe!0-v&eA!#U7+:O4QggQ4fQe!0M9+e~!#U77!/f3%Sg!8+7/gh!$$m3AO2Sgi!sK0!3@s$!%+-IR!&j\,gj!#U^1!s7$!vl%!#U4$gjO2SgkQg!MWo-gj!#Ui-g!MWoS5S!tR/lO2Sgm!tA$!'45'!uS&aZ!#Uo/!%]_h!2RH15!2RH/d!,jd3!$Sb'!x-'FO!%'x,f!%]J5!#Td'!#Um&f5Q!#Um'fgO2Qf!%]B1f!CBT5fiO2SgnQ1uQf!?TT4f!?TT5g!=GZ%g!=GZ4!#T^%!#Up/d!=#V%!$O91!>GA5d!uw&d!1xZ1!s?'SgoeQgo!#U]%!2Qc45!2Qc,fkO2Qf9!#U]3!2QY5!K1'$uQf!?T?65!2QL5gE!uw&E!#U]6!2QL75!$Dl&!#UZ2!2QI75!0Pd$!s0$!#UW4!2QF%gpeQgpQ56!#TK+!#UW&ea!xw'mQfnO2Qf!$/31!#TN'!#UW,e_!u}%e_!#UT3!#T['!#UT-!%-'%f!;fb4f!C@i2f!+AK2f!0|G2gOQgL!#[C2!#J-&qeQgqQ!#8V4!'e5~!'e5~!'e5~!'e5&d!M-qH!%Zd$!'e5~!'e5Gd!A9-%dT!'dw~05kO2Sg!<;7$p!#Pr$lQ!s6-!2K<-gr!%Ym$\p+054p!#{o&!~A%!'dwCjO2Sg!&+^%g!%%l%g!7A=+gu!~U%!'dw~!'dw~!'dw_gT!u~,!-8~%!'dw558!#Pb,8!'dw9g!-lo%!sz+gX!'dw6?Q@aQgTO1Qe7!'dw$gU!+5/,gWQeyQ^6Qd_!'dwC5L!'dwF!sL,!'dw,gvf6!#O\8Z!#Gi%!#OQ,!'Dp+gw!'d|BgWQe{O2Sgx!#OQ-g\!s<$!#IK%y!#H<Ax!sY$^!#O>/{O1Sg!5fZegWQg^Qg_Qe{Qg!++F&g!5eb+!s=$!'d|7gy!#NA,!<1</^!7bH&Sg{!#N>Jw!s_&!#|Lf!#Jx$geQ!#|L4<O4Qg{!#|L3>!~l&|O2Sg}!wk'|!#N;%!$%O$Sh!7KB%!sG/!#N;-h1QEzQg}Qh0!sJ0O\O2Sh2!#N;+!s%$!#N;%}O!#N;'}Qg}!#N;F~Qh!xee|Qg!$z|&g|!'e4Ah!AXL,g>!#N8&}O2Sh3!#N8'g?Qf1O3Sh!?zzCg>Qg!'9G&g?O2Qh!>o[&!#M-$!#N8R}Qe!3Wz&e~!#N8+;O4Qh4Q4fQfb!#MA'fc!#N87!&S|$2Sh!%S{/h5!#N83BO2Sh!7x?/h6!#N8,gl!#Mc2l!|X+gmQgl!#MX-l!#MX/m!#MXST!#|C5a!,af/a!,af%bN!#=2-!#MJY9!#MJ1!2JY%d@!t&1l!$yG+!#F9$H!#MB$gn!sN056!#zI+!#M:'!5aU&1dQg@O2Qf!2Cx1!#L`&!#M:-!#L`$uQg!</04!#L`'!${n0!#LM%Sh!,1u%h!-0i4!#Lp3!%}e%!#MB5!%Qq5d!=$[%d!>mM2!s?&Sh8eQh8!#MB%!2J145!2J1,gDO2Qfl!#MB3!2J15!#Li$uQg!<-g65!2J1:!#LT%Sh!#|-%h!#|-7!2J175!2J195!2J175F!#MO'!2J-4!sC&Sh:eQh:Q56!#Lu+!#MO'!3QK,e\O2Qe!2wg1e!3Q;5!#Lx$uQfC!#MO3f!L}h5f!#:f%f!+9T4!#M,4!>oo1!#M&&!${P/g!']c%h;Qg!-l{2!sB+<eQh<Q!#7u4!'e%~!'e%~!'e%~!'e%&!#MZP!'e%~!'e%F!#MZ,!'e%~5lO2Sh!7~e%h!~U$NQ1lQ!s9+?p+05!2E]-h=!#M`$]p+055p!#wL&C!~R$!'e%:gr!#Ae$h!#Cn$Sh!-5d+h!#4|%!'e%~!'e%~!'e%_!#rb0ER!'e%859!#MS,9!'e%9gv!#MS&!sz&gx!'e%6@Q@aQgWO1Qey!'e%$gv!#wA'AQgwQf^Q^?Qd_!'e%'!#vT2A!si$wO1Qf^!'e%0g|!&XZ-g=!'e-3g!%Eh'O2!&Y@$_L!&Y57!#BF'!3}s+hB!'e83_!>8,'O2QhB!&YA4EQ!&Y1&_}!#NN,hCQEZ!,c_$!s<+!&X~/hCQ_}!&X~Ha!%G]%hD!t//E!&X~7hEO2ShFO!&X~6a!&on-hG!v%6?!v%,HO2ShI!#xY1a!&fq$QhH!#P6&hJ!#J7@hI!sa,EkO2ShK!sK/hHO1ShL!#MudhGQh!>`?ca5!vB$`Q17Qa5O!&Xs4hHQh!3Di&!u+$!x:&HQhL!&Xs7hJ!#QF+h!#g+%!zf%h!?2V&ShM!#QFIhE!s_&!#QFfhDQh!+[G&hDO!&Xs:hM!#QN/a[O2ShN!y$&a[!#QC$hO!x{&!2+&%!sG/!#QC/QQEzQhNQhP!sJ0!#QC$R!#QC'hNQhN!#QC%h!$~r$!s1%QhN!#QCEhOQhR!xzd[Qa!#~<&!ul%S!'eS?hQ!$z_5!}C$!NT@A5!2E#&hUO2ShV!${#-hTO1ShW!#N;2hUO1ShXO!%O]$hY!#R;BhTQh!9&3&hWO2QhV!#R;%hX!#R;UhUQhX!su'X!#R;+AO4QhYQ!&#1=!;#?&hZ!#Qd/Z!#R1/!#4=+!2vU$h!wD$!@l[/h!@l[34HO2Sh!6gD/h!@l[N5!E`w-h^!#S81!s7$!w\&Y!s7'Sh_Qh!>Bd-h!>Bd/h_!#SCSZ!#SC5b!5,j%f2!'eS/d!-ZH0!#I:%!#SKX?!#SK1?O!#yo,f!,7\3!#PZ+!sH%dGO!&XF0d!'b:%h`!sa2!%J5%!#Sf/d!B'?0d!B'?'h`!%J=4!#Sn21lQd!:{a%h!55L%h!5eK4!sI&!#Sy3Y!s`&!1_m%h!63W4!sI&!#Sy0!@O`7d!@O`5e!D=X%!%JM7!tH$ceQhc!#Sy%G!#Sy4!;$0&26Qe]O2Qe^!#Sy3H!#Sy4f!#V{%fB!#Sy6I!#Sy4fv!uw%fv!#Sl6!0zW2gN!#Sb4K!#Sb7L!#Sb'L!#Sb4!-R=%hdeQhdQ56!#pe&!#Sb+h!7gm,h>O2Qh?!y$1h!7gm5!$UC-mO2Sh!8U6$ShfO2Shg!y8$f!#S}3!sL&!&Vk;nO2Sh!HI?$Sh!0tf%hi!yE4!sI&!&Vk8oO2Sh!H=c%!yR1!s<'!&Vh660O2Sh!6:/%hlQh!6:K2!sB+meQhmQdRQ!&Oh262O2Sh!1z\$p+05TQ1lQ!s6-V!#N9-n!#N9$cp!%F&&F!yK$!xw$!&ObB61O2Sho!$F\,h!6]c%!#Ew-pO!$F\~!$F\~!$F\\hG!&Ob3hGO2Shq!#NF2!2lM,5!2lM-h!/30%hqO2ShreQE[QhrO1ShseQhsQFwQhE!#IH5@!#IH+tQa0Q!&OD2hEQhD!&OD1hEQhtO2ShuQ!#KD$!&OD%h!<Xw0!tg&u!tg&FO2ShwO2ShxO2Shy!&OD&hvQhy!&OD+h!#`-&aQh!#`t&z!t6&]3O2Sh{!&OD/!to$!&OD,h{QhzQEZ!#M+$Q!&OD1hxQ!&OD'hw!&OD3a0!sv$u!&OD-!ud$!v9%!'ee1a[Qa[O3Sh|!s:-!+\r$!0N^%h}O3Sh~!'ee$i0!'ee'h|Qi0QhS!s2$~!'ee+h}QaZQUoQa!0N^7a!0N^3a[Qa!0N^;o!'dZ-o!'ee6i1eQi1!'ee5avQaY!s~:50!s~-50!'eZ1i2p+05PfI!u~$!%wo-i3!z5,!1t@$i4QaYQd_!'e_&L!'e_'!sl&QE4fIQ@aQi3O1Qi4O!'e_/Q!9]|-a!$%S$!t>,O1Si5!t@,!3k,$i6fL!'ed-QQE4fJQi5Qi6O!'ed+Kp+054Q1aQb!/t6%i!z[$i7!uF/8Qh[QbLQd_!57Z2K!u&$8O1Qh[O!'Q;%i7!'ei$L!u&,bO!u&4!u#,!PIW$!'ek5!'fR,bQ!sg>!2?9$!'em~!'em<5!Dx{]c5!$%Y2!Dx{45!Dx{b5!BtB$5Z!'e]~!'e]~!'e]~!'e]5^O2Si!;kM%i:!'I7-nO2Si!;j{;5bO2Si!;j{%i=!'ec8ZO2Si!:4h%i?O!'Tr-60O2Si@!tr1!'ef,hO2SiA!sz6\O2Si!FP}%iC!'ei@`O2Si!;_G%iE!'elPiO2SiF!s{6]O2SiG!s{&!D>p-5mO2SiI!t\<aO2Si!;_x%iK!'er6oO2SiL!tg6!sm/cO2SiM!sm&N!'eu8[O2Si!B&B%iP!'ex@_O2Si!A]j%iR!'e{86!D~Fh6!D~F:6!D~FH66O4SiS!'e{1iS!'e{I68O!0N}_6!D~F-63O!'ex?6!D~FA5SQhj!'ex;!D~9464!tC&Qhj!'ex%!<AA$61!'exe67!'ex164O!'ex$6!t^%!'exW!D~IE5R!'ex~!'ex~!'ex~!'ex@SiT!#3&6!#3<?:!'e{;NO2SiUQc3O4SiVQ!'rz'c!Cco%!'X|'54O2SiWO2SiXQc2!#4i0TO2SiY!tSB!5FH'iZQb{Qb|O4Q!'tx'b~QDb!s[6!Ci#'i[O4O4Si\O4Si]!'f'I5!5J|'i^!s;,MO2Si_QbsO4Si`Q!'yg'buQARQ!'y1$Si!0Qa/Q1aQb!+-H$O2O2Sib!tGB!5JZ'ic!vg35O2SidO2SieQbyO4Sif!s^,OO2Si!<F$&bz!'fR75;!t'+hO4Si!<6}%p+059Qc!sH$8!'fRF!'f[7GQ7!G&d-ij!s3,!s9'!0NT$KQikO2O3Sil!;of/!'ei'1cQ!sd$!:8s0eO1Sim!sI&im!sh%n!'f7$io!;oN/!xU/iaQ!w:;iX!{:%!vm&QigQ!v1%SipO4Si!#{0$!'g'3!uq-KPO1SirO1SisO1Sit!ud+2Siu!vn5!;os1ilO2SivO2Q!'fn-cCO2Qiv!'fn2il!'fn@!uz$O!|{$!/M|%!'fn$!s^$iw!;osVih!~V+igQbzO4SixQbwQif!}{/UO2Si!'g,&!{~2Db!{~+!se${!}7K!5Q1'i|Q!#3n%!#3k/AR!#3S%Si}!}#0bV!|w%~!t/9!Ejg&!|j26!s[$j0!#3d4;wQi[O4Sj1!|<,:Q!xL%9Q!<[{6!;p_&QiW!'jh$j2QiW!'d#%j!D#=+p!#Pd$nO2Sj3O2Sj4!sM8!#^o$QiWO!'dN'j4Q<RQiW!'dN,!ss,!'dP1j!#Q#%Uop!%zd&O6!CZy'iTQ!{N'!zo7!'r3<!'q|1!0[86!'r#$Sj5!~h4j6!s957!~{&j7!~9$j8Q?`Q!@i7-!~[+1cQ!sg$!sM$9!sD&!@[,-!t@$!:Dq,v!0[>%!>~Z%j:O5Sj;Q!EtQ:!#:m7GwO2Sj<!#:`&iYQi\!#J/$ipO4Sj=!#338GQ!~s,Sj>O2Sj?!~v7Sj@!~y0j8O2SjA!~y2iuO2QjA!~y3j8!~yA!ub$!~y$jB!~y/!s^$jBO3dQ!@h5/!'ri'i!0[Z,j:O3O3SjCQ2VQDlQGwQ!@gl@j9!@gl'!~U/i}Q!}R;i!<Z&$Q!}=-!}+%SjD!@fM%5:!ti'u!'pb&!}<$O5f2!'pb3j@O2SjEQDp!'l0$!}%%5!%[9$jFQGyQ2OQGwQjCf!$tg$!'fZ/G!:E=$DtQjCQjFQ1aQj!=5Z,!}`'C!}`4dO2!z&%!}{'jFO2Q@dQidQ;U!vh$!}h&!tZ%!@[#&!s5$Q7v!@em,v!@em&QDxQjE!@eh,iTQ!z3'!yi7!'|}?!0f,4GQ7!@eE?Sj!<r>&j!<r>$j!<r>&inQ!<qj+!}Y$<!4>^%3SjIO4SjJ!|x&!t}'!<jp1Gw!<qb&jK!|N6!|T&rO1Sj!Ev\,SjMO2Sj!<r<9i!@sH,SjOO2SjP!<qJ1jQp!#=6BjHO2SjR!};2j?O2QjR!};4!<qJA!u}$!};%S!};0HO1QjSO!<qJF!#<l$!s2&cQj<Qby!#4=$yQiz!#4=$jD!#:B%!+7x$!#:A8!<o>4Gw!<o>0j?!<o>+j!Oq9$!s?,!<o>4jQQ<mQjKQj>QjMQjO!<o>%j!2}n&jMO!'+>&jO!<o>%jKQ!<o>-jKf0O3SjT!s3$T!;OK~!;OK95=!+Iuk_!+Iu4_!#c>4_!#c>b!Bep$5^!#c>~!#c>~!#c>~Qi=!#aq-2O2SjU!#9j2!#EG'fO2Sj!BbH%jWQ@vQi!;OX06!}r$X!t61!#bZ,lO2SjYQiE!#b<@dO2Sj!;Zn%j[!#b<GiIQiK!tX/1O2Sj\!t1<eO2Sj!;Qs%j^!#ai563O2Sj_!v]7!sm-gO2Sj!:qo%jaQA@QiR!#aK-iN!#a,94!#a,h:!#a,::O4Sjb!#a0F!sP$c!#a01jc!#a0J<O4Sjd!#a3_8!#a3-7!#a3A9!#a3AW!$%s+!x0$!HIr;5V!#a@48!tP&Qj!HIr%5U!#a@$5!#a@f;!#a@28!#a@&7!t^$!#a@WU!#a@EV!+H:~!+H:~!+H:~!+H:A!#UPCc2!#UP'c0Qc1!#UE-VO2Sj!B~e&i|Qj<Qc3!#3e/5XO2Sj!<{}9b!=LF%jhQb}Qb~O4SjiQ!#a;'iZQDbQb|O!+=AFi_!sr&jQbtQbu!#A@$!so&^QARQb!;P47d;!#_x'!t#93!#Ut08O2O2Sjk!#V97!13P$bzO4!#B{/;w!#B{%O!#V3%=Q!<oF&jNQ!#Ee2p+05<Q!<oF4~2B5pB113~!<oF'jK!<oF-G!#\,%!s1$!#KG%!#Qb$lO3SjmdSjnQj!D_=$7QjlQKzf1QGv!<m{3Gv!<o#&jo!<o#F!si$!sU$p!<o#CG!&y:%jqO1Sjr!<o#$jsQ>sQjs!uM'!EH~%j!EcR&jtQjs!s2&>uQjq!<o#%j!EcM+!s~$f1O3Sju!<o#+!t<%3Sjv!<o#~!<o#;5!D&fk5!D&f45!D&f45eO4Sjw!#Dv`!D&i$5d!$%6~!$%6~!$%6~!$%6+i!<]H%j!F-A-68O2Sj!;_03j!ALo%jzQ@vQj[!#B_0:O2Sj!<_X0@zQjUQjW!#Dm@jO2Sj!AM0%j}!#DmGj_Qj!F/b-67O2Sj!t1=kO2Sk!=[p%k1!#Dm69O2Sk!#699iI!s`&3QA@Qj^!$#,7i!<Wp%k4!#Dq9!D&gh6!D&g:6@!#~xH@O4Sk5!#Dn1k!N=HJ6BO4Sk6!#Dn_!D&g-6!D&gA6!D&gA5!D&g+!x1%7!#Dn;!D&g46>!tP&Qk7!#Dn%!$5K$6!D&gf6AO4Sk8!#Dq0!D&j&6=!ta$!#DqW!D&jE5\!$#3~!$#3~!$#3~!$#3Ak!6D&7!s+-b~!#Dq'jgQjhO4QiB!~f3b!;{[%k:Qj<QiZO4O4Sk;Qi!6E09c!#4E&<QjfQi|O4Qi>!#3c3!+Z_$Sk=QDbQc1O4Sk>!#D|Eb!Dg4%k?!#5b+WO2Sk!$5B,b!<>r%kAO4Qi!ENf3i!;|C%kBQARQic!uF%C!#EV3E!#~P+k!Bl_9!#E<1!;7a$!t'%!<fJ25?O2SkFO2SkGQi!;GI-5YO2Sk!<g1&jjQ;wQbuO4Sk!<on$kJ!#Er$CQjNp+05BQ!<olN!+eW1x!#eF%kK!s,%!F]b3Sk!F]R&k!F]R$kN!#~@/\!DMu,k!F]E0!#r='BzO!+eF'kO!#qz5!yT5k<QkG!yC+!xy%SkPQ31QkJO4SkQ!uy%!#gp7jLO1SkR!u;+2SkS!vH5!#g_1kNO2SkT!#g_2NO2QkT!#g_2k!F\xA!u\$O4O2SkU!#g_-!s^$kU!#}oVbu!}R+kHQjjO4SkVQiG!zB3b!;v'%kW!}U$^!vX%XQi!1j`0k?Q<HQ!{y1kBQDb!{h$SkY!}3Fi!#Ae%kZ!#354k:!|\$!~|&[!|\4F!|\-\!t,9k!$Aq%k]!|J3@!s^%^!#3T1k=Q;w!#3C%!Fsf$k`!|:%DQ!xp%CQ!<ot>QkF!#~;$kaQkF!#s2%ka!#~;/!>I+$SkbO2Skc!sM8!#O8%!~;%!7w1&QkcQ<RQkF!#~>1?!#~>6kb!sA%!#~>$?!#~>1k9Q!{e'!{>7!#~>B!#~8-!#~>3!~f'e!~f5f!s95g!~y'g!~y%h!#~>2!#}x-!sg$!sM$i!sD7e!#~>0y!#~>&y!sZ%jO5Skk!#3B/!~m%!s2&CQ!#7;1!#6p'7gO2Skl!#6c$kHQ!#6E$!#6B&!#tk4!#3?0m!#3?6Skn!#3B0hO2Sko!#3B1kSO2Qko!#3B3h!#3BAk!#3B'p!#3B/hO1Qkp!#~84;!#rD%kF!#~8+kjO3O3Skq!#~8%!E/S$!#~8=ki!Af~1!#397k^!#39'kYO4SkrO4SksQ31Qk`!#~,&D!t^'S!#~,'C!#~,$<!#~,3k!|[$t!#~,%;!|s+7yO2Sku!ASg&gQkqfLQE@QDtQkqQkuQ1aQku!#}p3kq!}=,kd!yT%!#}h&ku!#}h$!}:%kj!}:-!sN$!#}h&?Q7yQ7y!#}h,y!#}h-kt!#}h$!HSC$83Og084VQ<>Q1:!=n}$kvQ;LQkvQ!+z3$k!2Ca%3SkwO!IP8$SkxO1SkyQ1!G@c+!zH+3{!z9%zO!E:_,1CQk!%WE&!zt'kxO2QkzO!G?j'ky!s5&<!}M$1Bg0856!}X$v!uj$wQ1oQ!EbZ&5O3Sk{g085^QkwO1O!G?a&k{Qkz!G?a~!G?a?5D!#Z&kf!#Z&4f!#Z&4f!#wwbf!#Z#$e!#Z#~!#Z#~!#Z#~Qk4O4Q!#Vw'k3Q@vQj^!#WB0;O2Sk!CP70@z!#XR'!#YP'k1!#Y2HXQjxO4Q!#Z~'jz!#X_,j!H,o9i!;i`%k}QA@!#Zq$!#XR'j}!#XA9!LaFh6!LaF+k8!#X1FAO4Sk!G}$2k!G}$J6CO4Sl0!#X1_!La9-6!La9A6!La9A5!La9+6:O2Sl1!#X1;!La946?!tP&Ql1!#X1%!Fw^$6<!#X1fBO4Sl2!#X10!La<&6>!ta$!#X1W!La<E5]!,?8~!,?8~!,?8~!,?8G!#?x$!s2&[Q!#K#1k]Qkl!#Pj+!#JH$l3!#JH'mp!#JH3!#Gz3!#Gb,!Aha2Sl4!#G=%l4O2O3Sl5g086e!$FQ5E!Dyk&kwO2Sl6!$Eu;!#OP-kW!#FW%kzO2Sl7!#OJ%QiQQkr!#5m$!uC,!#R~5!#I|,KO!u%'8O1Sl!G>B+2Sl:!u|5!#S81l5O2Sl;!#Ft2mO2Ql;!#Ft2l5!#Ft@!us$O4O2Sl<!#Ft-!s^$l<!#S8Vc1!$R%+>Qk=O4Sl=!#Vg+k<Q<H!xu$Sl>O4Qi!#J^1!#Zm3AO2O2Sl?!#RH4Db!#RH&l@!#S<D!>J#%lA!#Tw'lB!xM0AR!xB'!#S<2G!#S<+l!t,:k!=}>$Qkl!#U44;w!#]v&lDO4SlE!y=%EQ!x\%DQ!<f_1!}R$3_!#D?$!E+K$!#Ft%7QQkz!ET~/!#Yz1Bu!{v,FO1SlG!#O7%l!$Dz$lHO2SlIO2SlJ!uZ$!#G+2!ss+!Hb%&!zU%K!#G;1lK!#G;0g088Z!}b$!#T6'zO2Ql!'TX%QlK!#GU+lJ!s5&!#GU,9AQ;Tg089iQkzO1!#Mh&KQlH!,2C%lLg08:!uv$lH!GaF,lLQlK!#G\~!#G\@E!#G\kg!#G\4g!#G\4gO4SlM!#G_`!BK6$5f!#G_~!#G_~!#G_~Qj}!#F+-k}Q@vQjW!#G_0<O2Sl!,SN0@z!#G#'!#G_'j!,a^P65O2SlO!#I14!#Gl+k!C}N9iL!#53%PQA@!#I5$!#Gl'k1!#Gl9<!#GlhB!#Gl'l2!#Gl7k!R\62k6!#GYJDO4SlQ!#GY_@!#GY-?!#GYAA!#GYA!>v7+6;O2SlR!#GY;^!#GY4!#yn%3QlR!#GY%!<s>$6=!#GYfCO4SlS!#GY0@!#GY&?!ta$!#GYW]!#GYE^!,_k~!,_k~!,_k~!,_kS!#A\1l7Qi!>bo$iDQl@O4SlTQ31Q!#>}@!#hU6!$\u9!s89!s+$lF!#H#-U!s3,!s9'V!s95W!#HM&W!#?P$Xg08;Z!#HM%!ECU-l!Hxw-!#Hh0!t9$2O3QlHO3SlY!#Hh/!uu%!vP0B!#Hn5lKO2SlZ!#CR&lCQlDO!#hG%!A+#4GQ!#HN0[!#Bp6!#HN0XO2Sl\!#HN1l:O2Ql\!#HN3X!#HNAY!#HN']!#HN/XO1Ql]!#HNVi!>5?+iOQkBO4Sl^!#g{+k?Ql7QkA!yp%!>Wf0lA!#HK2BO2O2Sl_QjjO4!w30Db!#u<&l`O4Sla!#HNAj!>YM%lb!#J5+cQi9Ql>!#H@5I!#H@,d!sw9l?!#H@'!#J83;w!#J8'e!xj'FQ!xK%EQ31f>!#H=5lLQlK!#H=+!Ev;51!<5X+!s4,!{T%fO2SlgO!H%f/!z&,!F-N$l!$CB%20SliQ<!H%v8!sk$!sP,Q!EuW4l!:wa$li!#HZ&hO!EuW0!sG%Slj!EuW%!s6$!#GV'j!t+$!H%v0!tC+!Eu;>lf!#HW$k!Eu;+!s9$!t$+kQlh!#HX~!#HX@F!#HXkh!#HX4h!#HX4hO4Sll!#HX`!LP5$5g!#i9~!#i9~!#i9~Qk1!#Fp-lPQ@vQja!#HX0=O2Sl!EGU3!#Gk&!#i9+!>vXP66O2Sln!#J&4!#HX+l!,vE7ZQi@!#5=%oQA@!#J-$!#iF+z!#HX9=!#HXhC!#HX+S!#HX7l0!#HX1l0!#HXJEO4Slp!#HX_A!#HX-@!#HXAB!#HXA`!#HX+<O2Slq!#HX;_!#HX4A!tP&Qlq!#HX%^!#HX$>!#HXfDO4Sl!HgK06A!#HX&@!ta$!#HXW^!#HXE_!#HX~!#HX~!#HX~!#HXG!#@O4!#@,$!~Z&<QlZ!#H^&ldQleO4Sls!#?@>!$=iE!#H@&!Qq:&O1Slt!#H$4u!#H$&u!#?R$v!$=a/!#Gf/t!#Gf%D~QlfO4Slw!#iS;!#DC1!#Gc%hO2Slx!#DN,l`!#iS%!uc+!#iS5GQ!#iA$!u>-zO2Sl{!#BO6!#Gt0vO2Sl|!#Gt2[O2Ql|!#Gt3v!#GtAw!#Gt'}!#Gt/vO1Ql}!#GtW!BpL+iBQk:O4Sl~!#i'+kZQ<HQjh!vL%!<WD0l!2bj25CO2O2Sm0Qk=O4!ys0Db!ys&Sm1!#iACk!#9Z%m2!#IX&!#IU0Z!x,'!#G|2!1J`%m3O2Sm4!$eh:l_!#H#+!#Il2;w!#Il%O4Sm5!y$%GQ!xV%FQ31f?!#H#6kQlh!#H#0DaQ?oO2Sm6!tp$!F<+1JQ1BQl{Q<KO3Sm7g08<FSm8Q1Bf0g08<kSm9!#g^$=PSm:O2Sm;O3!F?34!#OM/!7Y6+2Sm<QDaO4Sm=!#H6:lzQ2!#Lk$m>!tq5f0Q!t]$Qm6Q!tI&!sq4lh!uQ6m>!s_-9Q!S0s%!sf8!tY+D`!FY20!sv7f0!su%!}w%m?!sy92~!BuZ$m@!sq7<f0!s[0SmAQEV!sA$@QDag08>5QD`!&,J/!D}=C!Cc?\9Q!>[Z%SmB!&MTGmB!CcG1!&MH:Q!#@p%n!>\a%u!uL$OO2!FU:+pB213k!s+$lQ=6!vm$!#LT$DaQm@!CF;%!s4%AQ!FDw$m=O2Qm@f0O!Po6$z!xY&DaQm?O3g08?@!wF$O!H53'aQKv!xK&SmCQ<O!x[+6!yP=CQ!xN-e!yx@!sN/m:g08@KO6Q!|`$AQ!{J+!FJ=&Da!$Gn$mDQ@dQDaQ!FJ,+!t337!t3'D!{f&SmEQm=!FEh~!FEh?5G!#Odki!#Od4i!#Od4iO4SmF!#Od`!D}5$5!D}5~!D}5~!D}5~pQjz!#M|-loQ@vQj!FD'06>O2Sm!$SQ0@zQ!#Nw&!#Od+!$l'I~!#Q%4!#OW,m!#;t8j!HF_%mHQA@!#Q,$!#q1+!-R196!D|%h6!D|%+l!IO'8lQ!#OW2Q!#OWJ!D{^a6!D{^-6!D{^A6!D{^A5!&3Q,=O2SmI!#OT;!D{k46B!tP&QmI!#OT%!%<y$6!D{kf6!D{k26!D{k&6A!t^$!#OQW!D{kE5`!#q'~!#q'~!#q'~!#q'T!#IC0lx!#IC%SmJQi<Q!#H\&!#Fj@!$9^9;!s54!s%$83!#OC,mKO!#OV2mL!#OV%mLO2O3SmMg08B!-L`'!<w+2m!HDA&KI!F`c$mN!#OZ5mJ!#J+%m<O2SmO!uP6Da!#I<6!#Nl/mMO2SmP!#Nl2{O2QmP!#Nl2mM!#Nl@!tv$O4O2SmQ!#Nl-!s^$mQO!F<ZC!s+5i^!#Nl+GQkW!#oI-lA!xL$jO4O4QA!%o00m2!#Ni2DO2O2!#Mr4Db!#Mr%!#NcCj!$n^%mR!#PG&!z#1Z!#PD&!#Nc2!<d~%mS!tP$!t&8m0!$8{+!#PX2;w!#PX%O!#o^%HQA[!xO%31f@!#N]5mEQm=!#N]'7Qm!Ht@$kQ17f0Q4ZQd!=EK&!sW$O!&Wu5!u#$!&Wu3ll!#N'$UO2Sm!&We/mTO1Sm!&We3mUO1SmXO2O2SmYO3Sm!:?aCmTQm!&Wh&mWO2Qm!&Wh&m!&WhVmUQm!&Wh&m!&Wh,TO4Sm[QmZ!&Wk/m!R2M$m\O1Sm]!#Jr%4WQ!s7%^O2Sm_!&W2/ZO2Sm`O1Sma!sT-!s7$bO2Smc!&W;J!2ng&mdO1SmeO2SmfO2Smg!&WD/m!0pA+!w0%!sK%hQmf!&WD,mfQ!&WD,m!AKg$!wJ%i!&WGJ!2C&&mjO1SmkO2SmlO2Sm!'RD&!+IF&m!&WP&e!+%8/f!R%y2mo!&WY;!&WM4!E[s15OO!+%/3!5v>0!#Jx%4lQhj!&WW-hj!&WW1h!2jz%m!2<{5hk!&WW1h!2<{0h!2<{'m!2<{1h!2<{8h!19F%mqO2Sm!x2$mq!&WZ3!sL&!&WZ2j!I8d%m!9Q5%m!D=B4j!I8d5!#B5'4O2Smt!&Wg6!s<'!+%m665O2Smu!tI&vQm!D=E2!sB+weQmw!&Ww%!E\845!E\825!E\80!s5&Sm!4Q<0!s@,!,Wb5!BYq%myO2Smz!vl$y!xt0!&XF%!E\8:5!1Lk%m!06|%m!2=H65!E\875!E\895!E\875!/3C%m|!s3$O!&X`3!sF'}eQm}Q56Ql!B?S2l!1mu'mQ5:!s5$!-0Z'!s3&Sm~!zD1!s>&!&Xs2m!-/a%n0O2Q1uQn!/jY$!zA/!sI&!&Xc:6>O2Sn!3~j%n!tT$_Qn2!zN4n!Q{$5!sj+?O2Sn!/J=%!zN1!s<'!&Xc7@O2Sn!2?b%n5Qn!Awi1Q!sB+6eQn6QNQQ!=\`/6BO2Sn7!=\`<6AO2Sn!4NQ$Q4ZQn8!#;a%!&W^~!&W^n!&WR-!&WL/!$N5%m4O2Sn9g03dEQm3Q!#;;$m]Qm_QmaQmcQmgQmiQ!#8$$mnQ!#7P=!&h'@!40a%n:!#7_+Q!#7_4S!#7_5Sn;Q4!#7C+n<!#7e&o!#7e-msO2Sn=!s_1>Q56!#6g'n?!#7c+je!#7c/!#6&%O2!sm$!y['Sn@Q5;!#6j'nA!#7i2!#6&%Sn!&e@%n!'==0SnC!|N$!sL'D!#7l/m!&eD%m!&eD0SnEQ5B!#6H'nF!#7g8!vj$!'<`%n!<1^-SnI!|E$!sB'J!#7p87O2Sn!&kf%nLQn!/O>'SnM!|K'!sE'NeSnOQnN!#7v%!#6h%nP!#7y/Z!#7y2!1P,&Qm!1Kg,SnQ!#7o%!#6m%nR!#7r5!0=W%n!C$9%n!y+1SnT!#7r%!sN'U!#7u/m!6|'%m|!vw2V!#7k%!#6_%nW!#7n2!3#`%nX!vn0Y!#7t%!sD'Z!#7w2!3#d%n[!s3$!s_,\!#7z+!sI']eSn^Qn]Q56!#6y+_!#8$+n!R4L0n!R4H'n2!vc/`Q5;!sC'Sna!#7{2!#62%Sn!9P1%n!9P10SncQ5>!sL,d!#8%/n!#\0%n!<9#0SneQ5B!#6P+f!#7o/n!5+q%n!+mF-Snh!zI$!sB'i!#7k/n!Q|^%njQn!>mQ+nk!z<'!sE'leSnmQn!I?V&!s%3!9|q:sO3SnnQ5nO3Sno!9|t+!9|^+vQ!Q;t$!R'$9QP!s/&7K!7i8&!R&u2!#on+!<4q8QV!Q<1-!9|d,TI!Q;O~!Q;O?7RQ7\O3!#pD&8!'B7~!'B7L!u5A!Q3W$Z!#ru&!sr`!Q9I$!Q;BJ!'CwP!#uT[NO!#uIGNO!DYj7O!+?AmQ!|t8!9}Y67O2Snp!QoJ-SnqQTR!#QC$!sE%!#iM$7f!Iha%nsQ1_f7!+=J%_f5!,K6&1af8!9}i$nt!+N~%!Qo^$Snu!#50,af!4j<%nv!#5/%v!#wo%!tO%!s+P!+@'I!&vB1DO2Snw!#4I%xp+05fQ1lQ!s9+yp+05gp+05h!&vM,nwf6p!'E[&Mp+05Xp+05Yp+05Zp+05[p+05\O?!wu$b!ui/!tI,CO2Sn!787%n!24}%n!-5N$!&vG~!&vG~!&vG+!#Es/!$KF'7Qn9Q4ZQdK!#HF%g08CHQ1R!&no2mSQdMO!&o-9!3#6%n|!s6+7rO2Sn}!&o4+n~p+05df@!KR{15BO!+;F-o0p+03OfCfB!#^U5YO2So!CS>&m\O2So2!#^E-o1O1So3!#Y[/m!T'~%So!'b9Co1Qo!%ms&o3O2Qo!D^5&m^!#^:V\Qm!9tb&!tT$!#^:%UO4Qo4!'6|>!3OH&o!'b//o5O1So6!'6M1[O2So7!sN07O!'6M+m!'b22m!'b2+mmQm!'b2-m!'b2/m!'b2TmO4So8O1So9O2So:O1So;O2So<O2So=!vN$!,Hg'!u#&fA!#]O-g!5VF2!#]LL!+I1&!#Lk&P!#Lk4R!#Lk5Q4l!#\i'!#Le%k!#Le$mr!sN056!#\W'!#]9+n!#]90!3JP&Qm!DWy1h!0n}/n=Q1uQms!#L;/Q5>!#\A+!#L5,!#Lj$_Qn!+0c4!#\935:!#LF'o!;Ct2!s?&!#Kt/!#L3&o?Qn!'bM2!sB+@eQo!:G|%!#[d'!#K^,Y!#K^2!2H~&Qm!2r^3!#[c'!#KX,!#[V$uQm!2Dg6!#[V'!#KE,!#K|$_Qn!F9A6!#[Y3!tb%!#KX%oA!#\24\!sW2!yA%!#KR%o!sz$!F551!sF/CeQoCQ56!#[E+!#K0&m!-4{0m!-4{'n!=7C0!#[E+!#K&,!#[,$uQn!Ql60Q5>!#[,+!#Jq-!';`%n!';`4!#Z}35:!#K&'o!+bY1!s?'!#Je0!#J|%oEQn!:N82!sB+FeQoF!+Xr$!s%+Q1!#JkBnn!:HP1!#JZ-!:H+,O2SoG!sc&!s/0!#JH+!#JJ>TI!<Wn7!:GT%oH!#J;~!#J;'!<V{,!#FpC!'c^9!CP[O8O6SoI!'dRW!Q\S%!'dR'7]!$=T$!tNP9O6SoJ!s[;Q`!s@<a!QW:;]!t:;<O6SoKO7!s$'!w#C!+e2D!Q]PE[!#M=_!<T5%!=8b'oL!u'Df!#LvC!-l7\!Gq`'!$&E4GQ!C}`0O1O1SoMO2SoNQInO3SoO!#MyM!#P-$oN!$DD,!uDm!tX%!uJ&RQF`O3So!'lZH!s[+!=;t%rO2SoQO3SoR!u#2g01E!u%8O5!#PA4!#P?b!+hN'B!AI/E1!#Pc>TOf5O2So!<5[+27Q1rf!B=3+f!:~<%oT!+f5$1_Q43f2O2So!8uA$1rf8Q1rf9Q1rf:Q1rQoUf!A4U$!s$$Q!:P'$4O2QPK!tJ&8!#QP$oVQ1_Qnt!tR%WQ!#Q,$!'BV'oMQ2BO2SoXQ1af!8^X%oY!sy$f7QoM!tN&!sX&!sM%!CVi$O!#R?+7rO2!sR'4uO!#QmR!#QgG!+j`&!s+$!ALSA5!66P$p!#Q{$!'KU%!#M9$e!w1&Z!sC$!#=T%z!sZ,QoZ!sq,O2Q5:Qn!4t{%o[Q1l!s4,\p+05g!tF2Qnz!#Ro$3p!+@3&Lp!/g\&!#Ro$OB!zH$b!vt2Qn!/NK%!ta%!wB:p+05d!wE0!s8%!wH5!#r#~!#r#~!#r#,!zf14W!QZ:%So]Qm!'wA&M!ul$So^!vI0]Qn!#jJ%n}!sG&_!v8,!t$6ECQo0!#6`$`O2Soa!t0%!s}2a!s}%!sr<1VQ!se%b!to/1V!x72b!tl/!sD&!su&g08DYQn~!sq&!4:S,@!s9$0O4g08EeSocQ:Sg08FFSod!z@$!$Co'5h!zX$O3O2Soe!#V2+4ZQdY!'h=$dYO4Sof!#VT8E!'F\-E!'F\%SogQ:UO3SohQ4!1HI$!#[K'3!#5O&ofO3SoiO2Soj!#R[&!SXA0!GU9,okQo!+u9+AZ!sj0lQ!;4t&!vR&lg08GaSo!#Qw&ag08Hn!t&,>!?nN&2Son!t#$!se4J:So!1mY%1aQo!0@'%op!sT'!sQ-KLSo!C:K+o!C:K%or!sQ&!s$'Q2!L}B=5i!wR$O3SosO3So!Liz$!L}H&!vS,!wf0V!wf&VO4Sou!#Uz$!v;/uO3!L}h3O!R?`,m!+dQ&o5O2Sov!#ZD'mb!#VK/o6O!#Z<%w!$9PC`!sc$!#YE$bO2Qov!#Z<%!#Xb$!#Z<Qo5Qo!-:q&!tT$!#Z<%VO4QowQ4fQm!2wt+m!2wl14\O2So!74Y/oxO1So!74Y+o<!#Yo1o!8Bu+o=Qo<!#Yo,o<!#Yo-o=!#YoSnO4SozO1So{O2So|O1So!?P>%!#Yi$!3N5/f!3N5/h;!#YiUn:Qn;Qn<Qn>Qn?Qn@QnAQnCQnDQnEQnFQnIQnJQnMQ!#zw$nPQnQQnRQnTQnUQnVQnWQnYQnZQn\Q!#wX$n_Qn`QnaQncQndQneQnfQnhQniQnkQ!#tQ;!#s[&7I!EK#:!:ov~!:ov$RQ6;Q!:oh,!#pP`U!#J91~!suC!#s#~!#s#$!=]X$R!#s#m!<|2'p0!su+MaO!+5w|!<vx,!:o8+QPJ!+62%1_QTT!Q}$&5!R_]$_f6Q4Zf!=yO%2!#Dujf0Q!#o@&!#o5$hQn!Qu],!#o07!#n~%!'fW&!#;>/4ZQnz!tr&!#BM~!#BM~!#BM+ojeO3QocQ:SQoeQogQ:UQ!Sr&1!#:c1p!04p%!#E_'!AFa%p1!SqJ:dYp!09S%!sZ+E!sZ$!sq&O2Q!#@]&os!#@#2F!#@#-F!#@#&p2!/sn$k!#<|@jp+05i!#]G$!u92G!t]/G!u9&3!SnWP5k!t3$O3Sp4!t16!4DG%eX!SnS2!ud'p4!ud3H!ud/!O0F$O4O3Sp5f!SmT:5mp+05l!u[8!,1c&p!SmM?5n!sm$!sh1!E5W$5!>1s%gIQ!Sm3%!#EO3o!sh$O3Sp6!uD3L!uD/L!x&+!?3I%!SlI160!st$!tT1!05}%N!ws/!7a9$Q!Sl<5p!$Ln%!sQ+!75Y$Q4A!u/663p+062O3!u+3P!u+/P!wJ+f!Sk?,p!$=F%!t7+R!t7&DO2Q6!/1E$!#GP4!t62!Ie]%p8!s6+7rO2Sp9O4Sp:O3Sp;!#@d+_QokQ!s7$!#Ga1!sP%<!#Ga1p<Q!#G\&on!s^$!sD3!#G;%op!sD'!sA,!#G'%or!sA&!s$'Sp=!{u@67!$<z$3Sp>!zK2!u{<T!w3/T!y9+?!#G+3p?!#G+3Sp@O2SpA!w:%p=QpAg08L\SpBQ16Qp@f9Q8v!tu&9!tu,!s'$5O3O3SpC!tu,9O1Qp!$'I%p9Q!Sak$!Sm~,2SpD!u}%Ef5!#{w5hO2Sp!JmdA6!0rr&pGO2Sp!Jmd/pFO1Sp!Jmd3pGO1Sp!Jmd&p!JmdCpFQp!'-L&pIO2Qp!6-{&pJ!#I1UpGQp!1mj&p!Jmd+4dO4Qp!Jmd>6!0rr&p!Jmd/p!Jmd34jO2Sp!1m6/p!JmdN6!:p6,Sp!<HA2p!-:|+!vw%pNO2SpOQp!<HL-p!<HL/p!<HLS6<!+3k5nG!#J#-nGO!+3s0!$/1'8O2Sp!=Lq%pQ!#}&[!;E{15_!#}&4!4AC%pRO2Sp!1F:04!$A_$!#}0+n3O!$[V0n!;C@%p!;F>5n!E\^2n8!#}C/!sb&O2Qp!5Up1n!:rI5!$AF%!t;$!1jS%pU!#}V3!sI&!$[S2n!5ZP%p!,N}%p!:?84nz!#}a4n!1H9$!#wJ2w!#}^4!w~+EO2Sp!61p%p!7+z2!s?&SpXeQpX!#}h%!;Ff45h!#}h2!Cx9&!wy&!1kL%pY!#}u3!;F}5!sY%!1EM%p!5\K%p!5\K65!;G25!sd%!;tP%p!6T>%p!6W>65!;G?75!;G?95!;G?75!;G?'5!;G?4!sC&Sp\eQp!Jm</6KO2Sp!Jm<:6LO2Sp!8Zf0p!Jm<-!s3&Sp!+b01p!Jm?@6MO2Sp!6V?%paO2Spb!vz$!+cA$!zU/p!8[%5!sp/NO2Sp!8-2$Sp!|}&p!;KD3Qp!Jlc2!$<f-OO2Sp!=e:&!zo0!s<'!$[g7PO2Sp!M_m%p!2Hb1Q!s?&SpgeQpg!#8j+!@17=PCO!Exo`!#{C%!#rl$GQ6\O3Sph!#RWI!RXN-b!#RyZ!#t_'Spi!#uEARQ6OQ!tl+!#t&$!#S=L!vo-_Q!DJ|$tO2SpjQ1a!LH}%2!DtR$2O2Sp!M2T$_f2Q!=J%$!#q2-!M0~%1af2f4O2O!#S44!#Rt1f0Q2=f!?#8$64Q2:fZO1fQfR!ExG12:fYO!'PN%63!#n026!tF+!sO'2=f!EAX$!#Rj~!#Rj~!#Rj-!%/|$pCQpEO2SpleQple!s9&!#DR0!-iz%p<Q!#D?$O2!R5o$!$xq$@!s+$!S&P200!RN-1!sL$B!sLHC!sL7!%;h$!sL%f!S&B%1_QdVp!#TN+p!#RH&O!#@v&e!#RM$!sE&3p!#Q\%!#Pm$_!-_S&O2Qfq!#l`<!#I91!E7@%pm!s6+!#I<&nO3SpoO2Spp!#L60!2I/'!#IV,!sS$q!#L62q!#L6/!%I@%!sD/!#L6,!sD%!sA,!#L6,!=O;'!sI%!#L35p6!#Ky;p7!#KT47!#kZA!#F['`O2Spr!#J4A0O4O1SpsO2Sp!~t$u!#J7/rO1Spv!#J73tO1SpwO2SpxO2SpyO3Spz!#J=CrQp!/Z'&pvO2Qpu!#J=&w!#J=VtQpw!su'w!#J=+\O4Qpz!#J=>1!uj%{O2Sp!/#a/p|O1Sp}!#JC1bO2Sp!<kY/p~!#JCN3O4Sq0!#JF'q1!#JF1!s7$!#JF-q!sM$2Qq!00f-q!00f/q2!#JFS4!#JF5!+LO&!uP%hh!#mG/l!#J-[!3f+15!3f+%mz!sv1l!$iQ&!t@&nK!#In1k!#HY%q3!#In4p!7OR2k7!#In/!sb+4O2Qq3!#BR0!sC&!#Iq2l!7NZ%q!48m%q5!#Iq3l1!#Iq7l!029%q!un&q!-%'4!sI&!#Iq/lq!#Iq6l!4l+5m!?_t%q7QmI!#Av1!sB+8eQq!,'x&!3f045!F#_25!3vZ%q9O!#Ij&!s8':!#Ij3!3fJ/pSQ1uQpR!#IU6!3fB:5!3fB%q!#:c%q!ImH65!3fB75!3fB95!3fB75!3:]%q<!s3$!#IX4!sF'=eQq=Q56!$03&!$lm,w!#I>+nxO2Qn!$Kj0!$\V&!#I'2p!9M6%q!@WK%q>!#Hs4!GZJ@6FO2Sq!3fZ%q!={\%q!={\4q?!#Hs=GO2SqA!#Hs6qA!#Hs=HO2Sq!:,I%qCQq!-X&1Q!sB+DeQqD!$I=K!S'@4!>U8'GQ!Sqi$!FC|<!$HE~!$HE$@!$HE~!#KKG!;>f'oI!$@v<!$GKpoKQ7V!$G0L!#z:D7^!sHD!$GRf!Sa^C!#y],piO8!$BD~!$BDY4Q!$B:2Q1_QoTf1!=ql$!$Au4f;Qpk!#Ds,TR!;jF$4O2Q!=q1'9!~H$SqEQ!$Aw$!,;p$f7!s/'8Q1af!:N#$!#Ns3!s+G!$A+g!-+H$lO2SqF!$A$%m!$A$1!3j&%qG!sC$!s@&!#4P&JO2SqH!sj&!#H>%qG!$E]$qFO2Q5:Qq!;Vf&l!s1'SqIQ!s\%n!t0%!#|r1:p+05;fRp+05Sp+05^p+05!t\$bOC!y9$!#|y1!ty%!R+&$!$@J~!$@J~!$@J/!uS/p!vQ$JeQqJeQppe!#Pl%D!s+$E!#PFBf!Rwt-00!Rwt,g08M6SqK!#~0$O2O6O6Q20!#~?%!$=r$ofQohO3O3g08MW!t`$p+05jQosp+05ffB!$>C4QdV!%8#$dV!$n8'p2!?f_+5CfEfDf0O:!%^/&!sy'fBO4g08O4!s<+g!/1}$H!t43ebQeaO4SqL!s@4!P\C%5G!#Q3&qM!$?a$qNO3SqOp+05@fFfE!$${%:S!#Q71f0O3SqPp!/4g%qQ!{?'PQ!&gq2G!%WP6!s/$!TpuAqR!|r'Qq!#C<$SqS!#Pv'!tP%!C]2$2i402ivpB0140SqUQqLQqN!#Pm+o!7I~&mjO2Sq!%P-+oyQmmO3SqW!$pOCxQo!7I~&oyO2Qq!%Oc'!36uVmjQm!/YA&m!36u+4XO4SqXQqWQ4fQo:O1SqY!#C1%o;O2SqZ!#OM/^O2Sq[O1Sq!C}n$nQ4WQq[!#Nr$]!%OHJoO4Sq^O1Sq_!#OV&`O2Sqa!#OY0!Fm=2!sK%bQq!Fm=-q!Fm=/qb!#OY'SqcQpy!sd$!,I4+qd!u,&gs!#O,/?!#8=0Sqe!#O0M!0Ex%q!;mJ$n!s9$O!#r;3!4ra%qgO2Sqh!t<1iQ4!%LU+q!<Tu$nQje!#OQ-m!2`z1SqkQ56!%<_'ql!#OL+m!;2c'dQo>O2!sb$!#<=&SqmQ5;!$oB'qn!#OG/o?O2SqoQ1uQo?!#O?/SqpQ5>!$o1'qq!$ph0!6{J%n!6{J0SqrQ5B!%<L'qs!#O@/p!;8d3SqtQ5D!s?'Squ!sV,q3Qk!%69+qv!#H>%!#Qy'weSqxQq!%NG&!%;u%qy!#OD/\!#OD+oAO2Qm!;8k,Sqz!#O,%!$oH%q{!#qt/o!%A/%o!,#I0Sq|!#O;%!$o-%q}!$pq0!#q`%n!#q`0Sq~!#O4%!%;u%r0!#O72_!#O72Sr1!#O:%!0Ci%r!#O=,q!#Qd$!sR,3!#O3+!#Qh%r4eSr5Qr4Q56!%;X'r6!#O9,!46U,oDO2Qn!%/X-r7Q5;!$oW'r8!#O?/o!,WZ%o!C\'0Sr9!yL$!$oC%r:!$pz0!6nS%nj!v:1r;!yL$!%;\%r<!#NI+o[!v-0=Q5D!$Z]'r>!sN,nyQnw!sN,?!$ps&!%-y%r@eSrAQr@Q!#E[41!$pj,!%<;:!s/&!SQ`,QS!#Nb$!>Iv5!%<$B5}!%<$?!<9f-~!sP/SrB!s_1!#rMD!,VZD!$l>D!$GHf!SLKD!$l3f7V!$l6X!$G|$9Q17QqRO2SrC!$imMrC!0#B$rD!$l8/!$iEt!%:^:nqQ!$gb$3O2SrEQnrQnsQ7aQ!$gQ'1_f!SWb$rF!#A}$f!u_%Q1_QqSQoYO2!#LoS!%9XO!#Z7%p+05hQq@p+05j!$eL0iQq?!#K?$7p+05Op!$eB&\p+05]p+05^O>!vO$!#uu&pW!sv$!#mz+W!uK/1aQpW!&^x'!$dz~!$dz~!$dz1!#oZ-qLO3SrGp!#s:%!uz%rG!uz/!#pA'qL!#AZ$O2e!#H?%qUQqMQ:UQ!#D;$qYQqZQq\Qq]QqaQ!#B%'qdQ!#AQIqfQqiQqjQqkQqlQqmQqnQqpQqqQqrQqsQqtQquQqvQ!#=L$qyQqzQq{Qq|Qq}Qq~Qr0Qr1Qr2Qr3Q!#:T$r6Qr7Qr8Qr9Qr:Qr;Qr<Qr=Qr>Qr?QrAQr@!#Vb9!$%[1!A3WE!#]WOF[!ER+?!EQ4<!EPq<F^!#^l;dQoI!#],L6c!#5}B!$wrFGQoQO3SrH!$Wc0!#6]V!sj%!#6RI!#6D$!06`-!$'_O!#\{R27!EPY$!EPc&3!EP^&f5Q!EPc$6O!#\R+1_Qpjf!#}U+1af!Mym$SrI!UK=$!};%I!#470f2!#Xb%O!$+IA!$uvO!7Wv$!#6:$!#[t0!T5`%rJ!sC$!tW&?!sZ,Qr!U2]/p!$i^'p+0!#Gs$MO9!v~$!T6`/5!R{N$SrK!#6v0rK!ue1!sQ%!uh,!#6x~!#6x~!#6x<MO3SrL!#6x1L!#6x8M!#6x+!#[+$qU!#[+/!#XH$!#X-,g08PKSr!4u$+r!4u$%!#W2&!#W+$QqOO3eO9!&8A'!#ZB$O!@G4,e!,\G$Sr!+5\$r!#[0-m!$UH+lp+05kO3f!GiX%!V_f4Ep+05n!A<e%UQ1Rf!Mvf25G!%Ji-!sn&!tg&!sd$J!$'U%\!sd$!|P&]!s3$p+05Kf!6N\%gK!z10Kg08QXSrOO2f!$\p'!+Uy$!/ii%!/i\%!#qn%f!6rE,!s>'!v7$eQ!Y\~$!sQ,!#do$Qm<O!4`},SrP!sJ$qp+05L!$1=%!#tz's!$mO3r!8tC%rQQ!Y\j&!sT+x!sT5R!sG&u!xF$R!&uf+!Nwe$20Q17Q23QozO!&:_,!s$;pB013OQ8v!xG/lQp4fD!x8;D!xj$O7Sr!#_W$!x;$D!x;3F!x;1Sr!#O%$!x>&!sj$IO3Sr!NKL$!xA$DO2Sr!NK9$!xD$!sK$JQrNO4SrW!wo$!TG2+!sB&OO2QrNO2Sr!NK+$_QrN!t&%2SrYQ1rQ!0CU%!wx'r!CW[,SrZQ!xO/d!xO$Sr[Q1rQ!x4/K!x4AmO4Sr\!x4&!O%k$O2Sr]Q!x7;!sW$^O2Sr!B{5$!x:%^!x:2Sr`!x=-8O3SraO2SrbO2SrcO2SrdO2SreO2SrfO2SrgO2SrhO2SriO2SrjO2SrkO2SrlO2SrmO2SrnO2SroO2SrpO2f1Q8vQrSQrp!xp$!x8&!,rd&!xK-!-As4r\O!-Ac5r^O!-AS1O4Srq!sq/!-jl:o9!zP$!yL2rQ2!V,X<o|O2O!Uqh&E!-mGDo{!V,;>SrsO2SrtO2SruO2f!{|$rqQrufP!s1$rQrtfQQpBQ2IQr!4$a$!,OG%!$8,-]O2Srv!tq':O2SrwO3Srx!uy+!twE9O4!sq%!tz2p+04Yf!Go@'O4QrSe!tk$TQro!,P~$rUQrnf0!s1$VQrmf^!s1$WQrlQ4SQrx!{s&4WQrvO1SryQo=O3Sr!$8wCrvQr!#h-&ryO2Qr!0:4&o;!#h-Uo:Qo!/;+&o!CE~+4YO4Sr{QrzQ4fQo|O1Sr|!|V&o}O2Sr}!#h-/_O2Sr~O1Ss!UEq&4WQr!K$+$s1!#h-%pxO2Ss!$[N1xO!$Z}'yQpx!$[C-x!#gH-py!#gH+s!%]50p}!s<%4Q!#g[%!GIZ%s!2WY$nQgrO2Ss6Q4nQh!G6R/Ss7!#gVM!5}:$Ss!F/k%!s9$!#gV4!0Sy%s!,gq1Ss:Q4!%||+s!9i=$nQmt!#gS$q!Ag]0s<Q56!#fk's=!$Za,!DaG,nHO2Qo!,a`,Ss>Q5;!#fk's?!#gK/!#fk$uQnL!#gH0s@Q5>!#fk'sA!$7g2!#fU&s!%Y=%s!%Y=0SsCQ5B!sL,D!#f{,!90O-SsEQ5D!#fx's!%~t,q5Ql!70i'SsG!#a,%!$9j&sHeSsIQs!U3y%!#fg&sJ!#gK/!5|b,nXO2Qo!F-],SsK!#gK%!#fl%sL!#gK/!#fl$uQn!3|=0SsM!#gK%!#fl%sN!$7c5!#fT%s!$oK%s!8cs0SsP!#gX%!sN'Q!#f|,9!v?0R!#gN%!#fw%sS!sP,pRp+05!,j|'SsT!#gN+!$aw%sUeSsVQsU!$a2&!{l$W!#gN,!?eu,ngO2Qo!Cu@,SsX!$a0&!s^$Y!%YD0!CuF%n!ENr0SsZ!$a'&!s[$[!#gN/o!3@+%o\!v02\!$`~&!s[$]!#f~,x!v-0^!$`|&!sN$_!sN,q>!$`j,Ss`!$`m,!sQ$aeSsbQsa!&5e'qA!&5X4q?!&5K'q!>e'$Ssc!@k,~!@k,~!@k,4fEQrN!G3Z'fy!ul$]Q!@hw%5L!@iJ,FQ4ZQf!:O$$!&l[,8vQfsQrkp+05>Q8vQrXQrjQ!#8g$r|Qr}Qs0Qs1Qs2Qs3Q!#7$$s5Q!#6UIs8Qs:Qs;Qs<Qs=Qs>Qs?Qs@QsAQsCQsDQsEQsFQsGQ!~[%sJQsKQsLQsMQsNQsPQsQQsRQsSQsTQ!{`%sWQsXQsYQsZQs[Qs\Qs]Qs^Qs_Qs`Q!y&%!#\KZ!AhDK!$^x'!%Uj1!s%'!HQy+O1O1SsdO2!AiX$!AhZ'!#XyH!u@&M!$18$af1QsdO2Q!AhD;qAp!%%U&^O!Ah7+!#IA%j!sd%sc!#UB~!#UB~!#UB-rX!#Br$YQri!zo~!zo~!zof!#qe-!zo?NP!#aU/!z;P1_f0!G]m$_Q4Zf!8-Y$f2!z@9!y}%!zE%]!z@/scp!#]{$!z8~!z8~!z8/8vQeYQrhp+05;!zB$ZQrg!zBx4lQ4ZQmt!#:Z%!?TM/s!?TM24ZQnG!sP&!$mk%sg!#E{0Q56!sw$u!%L%$1!$O^/sfQ!$qv-!sj&O2Qsg!$Of0!s@&!$Of24ZQn!&%Y$Ss!-#E%si!#?;$s!:Mi4!sI&!$Oq24ZQpP!sk&!#?p$Ssk!#BU%!D/X4s!-#S25:Q4ZQk!AxM%s!6H^&!$Om/s!9xY54ZQl!{@%Ss!TTE%s!<i|1Q!s?&SsneQsn!%t~&!$Y}/!%t~+d!%t~&!$|m$q!4fG1!s@&!$|m3!#G6&o!vV&o!#I?/!%u1&!$Yz5!%#'%Ss!6G8%s!6G84!%#N&!$|m/!5r+&!%u93!sP0pT!%u-8!t@$qeQsq!#I/%!3k<45!3k<,!$/e$!<oe&Qq!<pE35!3kF5!#HQ$!4@W%s!D66%sr!#I=/!#I:%!>s6:5!4@D%s!&\W%s!&\W3!sK,!$1c2!3k`95!3E\2pYp!%VA$!vC/p!%#0+steQstQ56!$W,+!}/'qB!}/0!$Vh%O2Qq!02G0!s@'!${t;IO2Ssu!zd&!&9T%sv!}15u!}15q!05q%q!05q4q!A8%5!$~H&!yN1!$~^'!sP'p_Qp^!yN2!$~I&sweQsw!#9[&!s%5!%{M07J!$1R3d!&GO+7K!$1[+!&Gl'x!%|0+!s/%QP!$Yh,`Q7H!$20%O2Ssx!t?&sx!&GBN!$1t'!?T@,!?U2:!%|H/8QQW!T\7$!$30&8!$2OP!s=;!$[?O!#FF%!T\D1GQ6HO!&wE$!T\3g!tV@!G^/$:!%#b3!#{X8!GwvH!su+!u+_!vgJ!A>Y%@!A>Y$sy!&Kj/6G!v]~!v]'OQsyO!%'AH!srF!wQ5CxO8!&Mxf!UGEE!$^Ae!&L8-!y@C!=L&-sz!$^n2!/cjlQ!#5::!$^U,!?QN+!#8+-!$$R$uf!&4P1!s^'Q4Zf6!#@D%{Q1aQ7_f!$rK-!#DW%{!#DW,f!Uq=1Q7`Q6n!tU&!1zN$Ss!#g0$af9!?Q5$:O2Q1_!U<U$Qq!0ug/!s+P!$9AI!s+$_!$9G$!%6M':Q4Z!s4$!uc$!6[E$p+060QpdQpcp+06!3w/-1lQ!sK&f6fGfHfIp!/9:&Wp+05bp+05ep+05fOA!xD$b!#D;/p`!#GH,1n!#[z&d!s+$!s2%!UC[$g!s+$hpB!CuK&!&L,~!&L,o!#LO?r[Qrfp+059!s4$PQreQ=6Q8v!#wS,rdp+057!sG$]Q!#zt$!sI$r_Qr!w#$5!s4$`Qra!#TP~!#TP~!#TP/!APk=!#6nV!#\3&!J}I$S!J}I,:!VTt$!#92&Ss!$n@+s~!#4FB!ty$uQ1af0!$$F2!s=%1!s=2!}V/f0!'AJ2NO4St0p!,pW$!t6$b!sn%!sO3MO4St!t&3!#UD~!#UD~!#UD'p!5?p%!s$B!$,{%!#|Z$fEO2St2O2f4O6g08Rn!$1E+p!$+%'p+05FQm<Qt2p+05!|[$Kp+05Jp+05IO<St3eQt3g08T@St4QrQQo{QrR!I&{$!,]-'t!'Ny3oO4St5Qq!2qF3!s?$6!I'g2!sg461O4Qp{!xO31!%_5$O!I'zAg08UUSt7Q2fQ:o!O$Q$t8Q:ZQ6gQ:YQt8O1f2g08VdSt9Qt8Q:T!sO%Q30Q:nO1Q:]g08X1St:!y~63O4St;!y~,O1St<!u83!sK$=Qq0Q1WQ:^g08Y=Qt!<-J%:^!$#{%4O2Qt9!'Q&&fQ2!HB;%!{x%O2St>O1St?!u;&@Q:TQ!s4$Q3SQt>Q:T!sY2g08ZGStA!t9$StBQ2o!s1$!t8$:]Qt<Q!td1ZeStCQtBQ2n!'@t':!t;$DO2!tz3!,c[1t8!'VC'Q37!va%f0O3StE!'VQ:2qQ!w_&v!uJ&F!w{$!'V\,:xQ:yQ:zQ:{Q!Nl$62!Nl$-Q:}O2Q:~O2StG!'W<%Rf0O7QtF!t5$!NkW%!tn$v!tn+H!w3$!Nke1Q;4!tn,64!tn&IQ:ZQt9QtIQ:T!s=%Q6=Q:]Q:af0O1g08[oStJ!s2&]>StK!%B6$!w$&^IStLf8O1Q!O,L%!xg+!NigE!%Hx%4QAZ!tJ%f0O!A\=&MStM!s1&NQ!Nku/100!'Z113N13O!s:&!NkY/QAZ!v7/N!G@4$3MStO!t&'!'Z|K!sr$!xs,P!sr'O4!'ZES63!%K;$2!,H?~!,H?~!,H?~!,H?+l!B#u%tQ!'Z@-FO2StR!'GB3!,VW%tS!-J5/j!,8\%tTO!'[,/HO2St!,g50!,fL,6@O2StV!sm-!-2K$St!,Hn8j!+Zg%tX!++BPAO2StY!ug-!-Ge%tZ!tz/EO2St!7pf1ZQk!,8^%t\!,Hr6GO2St]!tM6;ZQk!,J_%t^!-I?/j!,YE%t_!,I'7j!C<m%t`!'\o9H!'\oh!X+e:!#A`$a!']&7t!+,[2t!+,[KP!']&aL!s1%!']&$!X'+1!']&3!X&z'!']&9kQq!Ju#;5jO!'\u3L!tC&Qq!Ju#%!'f~%6I!'\uf!X$|26!X$|&6K!t^$!'\uWi!'\uE!T9:%!,fS~!,fS~!,fS~!,fS\k!2|8+jVQi?O4Qj!'hd&i:QlxQl!L}0$m!,FV0i!,EF3!&M1$mRO4Q!-X|'iCQDbQkZ!#5P>iKQj]!#45,!C77%tbO4Q!-XD'iHQlZQl!+#S4h!&$g$!uU6!+ke3LO2O2Stc!'Wx'm2O4Qj!Cg{&iPQ;wQk!Oh#'p+05Q!']A%PQ31f!NDx-3i413G!L^<$41!,e]'!#IK40O4Qps!#3e20O4O3Std!Hvh%8_Sp+06!|\$!&'_$p!&,?'p!$VB'p!&0r'p!&KI'p+05fp!#YL&dp+05cp!#Y`&!u1$`p+05_p!%8q&]p!$ld&[p!$ls&Yp!&72&!3<%$p+05Up+05Tp!%9U&!-i@$p+05Pp!$mW&Np!&7n&!0?Q$p!#M\'p+05HfHfSfT!0?b$ap+04]f!t$$Ef!tk$!wY$Ap!/G@&?p!1?;&=p!0k+&;p!%;0&!7~n$p!$n~&6p!&UQ&3p!0@^&1p!1@3%!<h@%fWfXfYp!?'9&WfKfJfZfIp+02Dfa!L%k$f5f4f3f0p$1IpB014!x7+dQ<!%7y$a4St!v{$KO1Q2fQ2fQ6gQ17O2Stf!s-&gQ4`Qtg!1-%&tgQ!sY%LO1f0O3Q2fQ!sR$!sC0N!sC&!--P@t7Q!#JLSQtAQiSO1Sth!#JU8!#JR%PQ:]Q!#OT$iS!#OA-!{'36!'z43!s9$1WQ:^QtCQthQ!#MP3!#KS3!#KF?!#J2';8!#K++Q!#K#$Q!#Jz-QtLQtAQjdO1!#J{1p!#J250!#J2M!#I}+!#I1V6!#<P$5!#I1~!#I1~!#I1~Qt\!#E[-IO2Sti!#7S2l!D5+%tjQ@vQtZ!#F70K!#821!#Hd-CO2StkQt`!#HS-t^!#HBPDO2StlQtXO4Qt!-2/3l!BJX%tm!#G|6J!'j\;!,Po%tnQA@QtQ!#Gh-tS!#GW9!Qjzh6!Qjz:6!QjzH6QO4Sto!#Gg2o!#GgJ!Qjza6!Qjz-6!QjzA6!QjzA5nQq!S3|;5!Qjm46O!tC&Qq!S3|%5!IH>$6L!#Ggf!Qjm26!Qjm&6N!t^$!#GgW!QjmE5m!#Gg~!#Gg~!#Gg~!#GgblA!'xW+FQiHO4Q!-vw'iKQlxQt!#Gg8!HFB25PO2O2QiPO4Qk!-RC'RQDbQm2!#4u>j[QiAQiCO4Qj!-/X'EQlZQmR!#GV31aQhh!--gP!3>q$!#G[&!#JA3;w!#JA%!#G[&T!#G[%SQ31f!NLR0423WBDpB1142f1Qt!#B,+!#AT2RO1Q:T!#Am$f1f0!|B$!#AaxjcO1Stp!#Aa?T!#Aa+jc!#Aa>:!#Aa4:!#Aa/p!#Aa~!#Aa6k5!#Aa~!#AaU:!#6J$9!#Aa~!#Aa~!#Aa~Qtj!#?@-MO2St!K-X3t!,j5%trQ@vQt\!#?t0OO2St!Br20@zQt]Qt^!-+t?6?O2St!,lK%tu!#AuGtUQtm!tK/LO2Stv!u#4!-Lq%tw!#Au6NO2Stx!v67!tk-BO2St!#d~&zQA@QtS!#B,/n!#B,9!Qo~h6!Qo~:6!Qo~H6UO4St{!#B,2{!#B,J!Qo~a6!Qo~-6!Qo~A6!Qo~A62Qpc!#B,:61!#B,4S!tC&Qpc!#B,$6!&^p$6P!#B,f!Qoq26!Qoq&6R!t^$!#B,V6!QoqE61!#B,~!#B,~!#B,~!#B,bt!MBu+!-WH&!-W;'j^QlxQiH!#B,6j!8T;25TO2O2!-V\$!/:#'iNQDbQiP!#B,?xQ!-Yh&!/=k'j[QlZQi!C4~7hn!#B,P!+;t%!#B,&:O4Q!/@&'i=Q;wQi!#bb/X!#B,%WQ31fP!#4s-!#A~$pB113Of0!#A~8U!#A~,Q:T!sK%f2f1O4!#B3&;Qtg!sJ63f2O4f1O4Qt!+7R'kQ6gf!N3+$!s9$k!&s|$1nO3St!/Pq$_Q26f2O2St}!&Gy$>!VS?%St~O2Su0Q3O!#^O'p-0!+Y@$!tA$!#>&$!t6+!+Bq$Su1Qt~O2i433bad!#@2/014313Oi441w!zI&Q!s?&3M144O!H;#%3M!$0F%!v5+W!v580f3O4f!TQ{$!uh%u1!u^,!M$k$Su2!u^,!&@8$f3!u[&Su3O2Su4O2Su5Q3OQu5!tQ%1142f3!tP0V!tP7Q6h!w<'O3Q!VG[%kQ6gQ6h!v+&6!v+$Su7!t-$7O1Su8Qu!t{%6Qu4Q6kf0Qu6Q27QTS!ty,6O2Su9!&xH$!wY'QCT!t&&6gQ6g!wT%4uQ6kn01!N6;$!s'$i451epB0145Q5FQ<3f1O6Q6kQ<}!t=$O!$9Y$zi462_H!sO$6i472Hb!s2$7!%w#BQu8!%wY%42!vCF<!zY+O3g08bD!zA%2g08bdSu:Qt|Q3OQt!2AL$u:Qu2!vK$2O1!{//Q<3!vr&;!xS,!%%P$Su<!vX,!2<e$f4!{0,u=O2Su>!s{$>O1O2f0Qu<Q!WZQ$!st/!7x9$Su?!st,5O2Su@Q1_f5!yL+AO2SuBO2SuC!sz$C!PDT$u;QuBQ<4Q4EQu?QuA!$/-$O3i482W!vZ$48!&Gd$OQu<O1g08cDSuD!t6&!uq$@!sC$@!v%+9!s6$9!v%+!t}%ns!tp,7O2SuE!%\v$!ui,FO2SuG!sc$G!ui'EQuDf8!sK$Qu:!&'9$>!v:$H!sO$H!tD'1_f9!s@&I!s@$I!tN2s!#3C,!$L#%:!sW&!OA]%SuK!s`$K!tK'J!w60Qp!sg,!&<\$f;!v~+LO2SuMO2SuN!sj$NO1SuO!w%'MQ<4Q6wQQpQuL!&Js45!|H$P!&JsA!E|E%SuQO2SuRO!&Jp,uPO1SuS!&F32uQO1Su!%JT$3SuU!%8qBuPQu!1yE&uSO2QuR!%8q%uT!%8qUuQQu!B,=&!tT$!%8q$52O4QuU!&Jj>!3Wm&u!:s8+4WQu!3gl$!%95,58O2Su!GbN/u!GbNN6I!&n%,uX!&Ja1u!3iV&!%z-&uXO2SuYQu!<I5-u!<I5/uYQ1!&JaQJ!uc'ZO1Su[!yf%\Q!&n2%!&AI%!uV%nw!$r9-q@O!$Ta0!%:0L!6H=&_!%:,%mO!%:,3o!$jg/!t0'lQp!:Dx/p`!&J|1p!%zs%u]!sa256Qp!FN92p!+9_0p!+9_'u]!$iW0!s@&!$o}2p!Ih$$Su^O2Q1uQu!<I-4!sI&!$o}2!$j9'!|[$!M8g$Su!3e7%u`!$ib3u_!$p24!sj+RO2Sua!$p?6!s<'!&n-7SO2Su!9Lr%ucQu!<IC2!sB+deQu!<IC%65!$pW366!$pW16!2QC&!x8%!s5&Su!;sd3!s@&!$pd46!FM6%uf!vv&f!$pd5!sK&!$pd46!F%R%u!1cl%u!;Gf6!sK&!$pd169!$pd8!s>'!&KZ06!3Vq%uh!s3$!$pq3!sF+ieQui!&n4/YO2Suj!$p~1!sD+ZO2Suk!$q3/u!;/q&Q1l!s3,!zb/!s;&!$q;;[O2Su!<H=%um!vw&m!$`O05>Qu!:uE5!sm/\O2Su!G?`%u!&^l%u!6:l4u!FvB5!sj+]O2Sup!$][+!zo-p!s]2!tI/^O2Su!+MX%urQu!FvL2!sB+seQu!FvLC!$XiV!%wO,!#=Q$!1Jk&Suu!$i[`E!&JS/Suv!suD!K%T8szO!K$w+!$nl9uvQuu!%xl&!$ZSE_f0!ue&w!#?f%1O2SuxQt|!V{}+uyQu!wU&!s+212Xf0f\fQfTfW!IM|'!#@Z'!&-,$f[!#@Z%!&lg~!&lg~!&lg+!#F?%93W15pB0149!#F@'JO1Q6wQuNQuOQuN!#Cc+7c!v/,!1XO$f<!#Eq,z!#Lb%!#HG,!39h$!s\,?!s\%?!#Li+!sQ+@!sQ2!&W#$f@!sQ&!t&%!sQ%!'{j$!#DQ5!xm${!#DQA!3<L&u|O2Su}!#DQ/{O1Su~!#DQ3|O1Sv0O2Sv1O2Sv2O3Sv!3A+Cu{Qu!0k?&u~O2Qu}!#DW%v!2=:Vu|Qv!2=:&v!2=:+59O4Sv4Qv!3A/>6!3=^&v5O1Sv!0QZ&4WQ!s7%7O2Sv8!#Dc/?O2Sv9O1Sv:!sT-!'7y$v;!#DiJ!Vm}-v<O2Sv=!#Dl/v!'Vq+!w:%!sK%>Qv!'V|-v!'V|/v!>~S+Sv?!#DoJ!1jA/Sv!G\<&!%&S%SvA!#C2&!FG\%p!GZQ/SvB!#DgL6!G3^%v!:D\$n!s9$!#Dj-u!Fk81SvDQ!CH8,6TO2Sv!0kL%v!Q8~$nQvE!#Ds1!sU+VO2Sv!%W:%vH!t%3I!#=i/UO2Sv!FFi%vK!#E;+v!G:g0!su+LO2Qv!4|W,SvMQ5;!sF,N!#ED2!t8+WO2Sv!3tD$SvP!#=`$vP!#EQ/SvQQ5>Q!sL+R!#EW;XO2Sv!@Um%v!1%f%v!<3P0SvUQ5BQ!sL+V!#E]/uj!#EP2SvWQ5D!s?'SvX!#EV/u!+6/%u!0;''Sv!D6t&!sB&SvZeSv[QvZ!#EL%!3pv%v\!#EO/=!#EO2!3@q%v]O!#ER&!;>{&!t9,^!#ER%!sR'_!#EU5!3pY%v!,?8%v`!#EU/Sva!#EX%!sN'b!#E[5!2k{%v!3-z%v!;iY0Svd!#E^%!sN'e!#Ea2!2l%3Svf!#Ed%!3AD%vg!#Eg2!0d2$!s0$!s\,h!#Eg+!2@e%vieSvjQv!#Ej0`O2Sv!0?O%vl!#Em5aO2Svm!#Em/v!%>z%vn!w9$!s6'!w7/o!{<$!sN'p!#Ev;bO2Sv!#CH%v!%;U%v!FJe0Svs!{<$!sL't!#E|;cO2Sv!%9$%v!+`Z%v!+`Z1vw!{<$!sL'x!#F&8!zM$!6S;%v!8[M-Sv{Q5DQ!sB+|!#F38eO2Sv!8Zu%v}!sc,~!{Y&!sB&Sw0eSw1Qw!&+K'!'5>7!%6f&!%6|81QD@!IlF0O4Sw2!#Fr`!AvC$0O2Sw3!%,r0w4!#Frew!$yD'w5!#FrYw4O6Sw!#Fu+!ImN$!%/NF!ImP'DCQuxQuyf4!wf%!s+2!%+P%!N}q&cfQf[f!J,~+!ImH~!ImH~!ImH,i4:2HwpB014!'-,$!#D\'!0pq$fA!#D\&!#AH$v6Qv8Qv:Qv;Qv=Qv?Q!#>7$vAQ!#=gIvCQvDQvFQvIQvKQvMQvNQvQQvRQvUQvVQvWQvXQvYQ!#8X$v\Qv^Qv_QvaQvbQvdQveQvfQvgQvhQ!#4}$vlQvoQvpQvsQvtQvwQvxQv{Qv|Qv~Q!|m'!|p:!|7F!#Mf8DB!{OAw3Q6OQ!#P:+w!&;LF!{Q:!KQ>-!sa:!|VE!|:-F[O8Sw8!|?NB!1u%1rf1Qu!1$L$f1!#P6$w9!#O~'Qt}Qu2!KRh+6!|n8!|t2!s+$s!|z$!zC&cO2!}+$X!}-$!F,U&!IwP~!IwP~!IwP/!}$'!#sC,!&j~,!#sE$!#sw$!#skDO!#sk&9f0O1i4;1l!#yE%N!Vds$14;1112S!tK$Ni4<2W8!sW$<!#QZ'EO1!#w>%!#P}$oV!~j,8O2Qu!3KD%Sw:Q3OQw:O1Sw;Qw:!sY,qE!sY,9O2QuI!#Pv+u;Quz!#QR+=!#QR1!:,#$f=!#QR/6q!#QH5:O2Sw<!#QH%uZO2Sw!5QJ/w<O1Sw>Qu\O3Sw?!#PbBw<Qw!5Q2&w>O2Qw!5Q2&u[!#PbVZQu!0mp&u!;46+56O4Sw@Qw?!#Pb>!FEr%SwAO1Sw!=?'$n!uJ$!XIE$wC!#P_/<O2SwDO1SwE!sQ-!YzJ$wF!#P_%v!s4$G!#P201!#Oa+2Qv!'9P-v!'9P/v2!#P#+wH!#P#/v7!s<%!=j#&!'+~&w!1}|$nQqB!#mK/I!#M\1wK!#OeM!@h+%wLQ!#Oe'1!#mQ36!4Bh6SwMQ4l!#jf&Sw!0tG$nQu_!#Ob-u!7z71SwOQ56!#je&SwP!#O=+ub!#O=/!#jK%O2!sj$!#Cm'wQQ5;!#jh'wR!#O:2!#QB&w!+|<%wS!#O,0wTQ5>!sL,U!#O,2!#Q#&w!'\L%w!'\L0SwWQ5B!sL,!#NH,v!3er-SwYQ5D!#Q2'wZ!sN-PQvO!sN,[!#F5&!#Ph%w\eSw]Qw\!#Nh%!#jG$Sw^!#Nh/!4BZ26!4BZ'u!G=6,Sw_!#N[%!#jW%w`!#N[5!4BS%w!0ly%w!>{G0Swb!#N[%!sN'c!#N[5!#P^%w!#sO%w!'X>0Swe!#N[%!sN'f!#N#+v]!vV0g!#NQ%!#P]%wh!sP-`p!-j6$!sR'i!#NG+!#PH%wjeSwkQwj!y|$!=\=%w!#N:,u!,8[0u!,8['u!6Nb,Swm!y|$!#M,%wn!#Mz;_O2Sw!<am%wp!v_&p!#Mz0wqQ5>Q!sL+r!#Mz2!#P1&w!%bS%w!%bS0Swt!z1$!sL'u!#M,+v!2ge-Swv!z1$!#P#%ww!sN-rQv!#lJ'Swx!z1'!uV'yeSwzQwyp!25k;!'9Z1wQ!X-7$!'9D8!#M`/!#Mf/7QrB!X%~,TI!&in9!s\14Q5}!W;S~!W;S6\!%^56JO3!,#5P!#O7Dw!#ETC!+3x~!+3xJ!+T='!Dj^&!JZQJ!%yn,oJ!%Y,x!J?S+!s%4!%Y,'3Q1aQnp!2MV/TSQns!#G}+rEQ6pQ!+Rx$1af7!%Wx$8O2QrFf!?c9/!s+J!%WkM!#Re%Qvzf`p+06F!~u$!2}`%vyp+06!4DY,f6fQf[p!${x&mp!/o{&;p+06<O@!vd$!#IC~!#IC~!#IC9!#FO+!:uo$f>!#FO&!#D'$wBQwCQwEQwFQwGQwHQ!#Aw$wJQ!#AGIwLQwMQwNQwOQwPQwQQwRQwTQwUQwWQwXQwYQwZQw[Q!#=5$w^Qw_Qw`QwbQwcQweQwfQwgQwhQwiQ!#9{$wlQwmQwnQwqQwrQwtQwuQwvQwwQwxQ!#6r&!#SErw5QDB!#Rp\5!#Rp,w!#Q}]!wv&0!Du&$Qux!|{,uyf5!|C?!#Qh2f`!x\$f`!#Qh$!&9M%!#Qf~!#Qf~!#Qf|w;!#Qf&<!sx+!#Qa9p!$CQ'!sL35!sL32!$Hi%1!%P^$!$ft$!$GS&f0!0|\%!$MZ&3!$Nj11!#QG'uxQw!&Un$2Q3Og08chSw{!sn&!#Ms$|eQw|Q27Q!$Ns$!sD%WO1O1!$kPy!$^31?O4Sw}O1Sw~!$kc?Y!$kc+w}!$kc>?!$kc4?!$kc-w~!$kc~!$kc6lp!$kc~!$kcU?!$`$$>!$kc~!$kc~!$kc~Qt!F#z-6R!$[72ZQtR!$hp$x0Q@vQtn!$i_0TO2Sx!$\a0@zQtvQtw!$k`7t!>tN%x2!$kSHqQt!MKa-6Q!to6!Pst%x3!$kP6SO2Sx!OJV9t!07b%x5QA@Qtu!%O47t!D+6%x6!$kT9!YbPh6!YbP:6Z!$kTH!tr$7!$kT1x7!$kTJ\O4Sx8!$kW_!YbS-6!YbSA6Y!$kWA7Qub!$kW;6!$kW4X!tC&Qub!$kW%!+H^$6U!$kWf!YbO26!YbO&6W!t^$!$kWW5!$kWE6!$kW~!$kW~!$kW~!$kWbi:!%OG+!0#0%l!F##&j}QlxQi=O!$kW6z!$io2!+-_$j[O4Q!0F0'jxQDbQi!O-u?k3Qj\!/~3$l!/8z'4QlZQiKO!$kW5nK!$kWP!+wy$!$kW'NO4Q!0E]'jaQ;wQi!K]G-5]!$kW%\Q31f!NqO/f!2fz$kQ6gf!Ov,%u4!#hC%!s;$6!s;&=!#Awyk~O1Sx9!#Ad?[!#Ad+k~!#Ad>A!#Ad4A!#Ad-x9!#Ad~!#Ad6!#7,1!$\w$!#At~!#AtRA!#6E$@!#At~!#At~!#At~Qx2O4Q!#A61;ZQt!5X%%@!#A>$!#?v-V!%I+4tx!#Bd$!#Ad'x0!#ASHsQx6O4Q!#@m'x5!#A86U!#3::ti!tt%A@!#BC$!#A2'x!-Fx:V!#@yh\!#@y:\!#@y9x8!#@f28!#@fJ^!%,<aZ!#@c-Y!#@cA[!#@cA9Qv!U;q;68!#@c4Z!tC&Qv!U;q%6!+a2$6W!#@cf]!#@c2Z!#@c&Y!t^$!#@cW7!#@cE8!#@c~!#@c~!#@c~!#@cc!D8G+!/ec6lx!0AR&!#@c1k}!#>{2!?Cp$!#AM3Db!#AM%!#4A:lP!/ge'j!/ge,lZQiN!#@c6k7!#@cPZO!#@c-!#As3;w!#As%!#@c&_!#@c%^Q31fW!#@c2kQ6gf8!#@K%Fg08e8p+06!%<H$p!-y^'p!/cu'p!0;g%6<p!#j&&!$gh$p!0[;'p!+f['p!1=i'p+06!|c$!|q$!%iA~!%iA5fZfefff!so$3p+04of!t$$W!3TF$!%iC_p+!1a}%Ep+0!&\9$Cp!%i<%4mp+04lfifjfkp!FNn'f]f\flf[p+02VfsfJfIfHfGfFfEfBf:!Nk>%1f0p$1Oi4=3WOKpB014=i4>2BF!s2$>!#c+1!WsP7!#`k+XO1O1g08fY!x9~!x9~!x9'p!%nT5fVfafbfcp!4Z1%4kf!t$$!3[r%!x9P!2@i$p!x>0!},$!%nO5!9v`$h!yr+!FxJ%fYfXfhfWp+02Rfo!xE$!TdC%f>!%mp/Ni4?3N!xK&?f!WxI;i4@3DECpB214@!sS$2!s+$4i4A2wr!s2$A!s+$3!y+-13M!XTv&013OpB013M!sF83M13Of0!'&O$4!GCV$M!#L7E8!&7s&!&<8D!#I[52O4Sx:O1Sx;Q2oQx:!&<F,:Q1aQx:!#L3>2!#L342!#L3/;Q!&<c6!&<U/!&<HB!#Ni4!&;]'Q!&;]$!&7}U!&7p`2!#A1$1!#fE~!#fE~!#fE~QtZO4Q!&4i't\Q@vQm!%DD$!&4K1@zQttQt!FHN/t`!#K7HVQtWO4Qt!E^k&tX!#K7,!&8x1tSQA@QtT!%QH/Q!#Jw9!To:h6!To::6!To::t1!%Q521!#JwJ!To#a6!To#-6!To#A6!To#A5jQq!N|:;5!Tnr46K!tC&Qq!N|:%!/Ec%6H!#JwWta!#Jg0!Tnb&6!'`_$!%l+W!TnbE5i!&4m~!&4m~!&4m~!&4mcW!#Jg+]Q!&3:4x!&3:&!%l+2RQtc!&2_4Db!&2_'!&4[9EQjZ!&5;4lZ!&5;%!#JU/gtO!#JMJ!;q'$!#JM&lb!&75$!t-&?Q;wQk<!#JM-P!#JM%OQ!De]-O7O3!%I^$1!$$44pB214!'BK$0!#>tJ!R@@2Q:qQ:]Qt6Qt5Qq^!#=L'4Sx<O5!#=KjN!&R&6!&QuB!&Qj$!R>>'8f0O4Q!&P::!#bpZp!#?'~!#?'25o!'nI$n!#?'~!#?'~!#?'~!#=C$t!#V3&tQQ@vQk}!#=s$!Euv0@zQlNQlo!#?'/!;@~HlmQmHO4Q!&NL't!;@1-t!MZ`0t`QA@Ql!1oJ/t_!#?'9D!#?'hJ!#?':J!#|wHJO4Sx!@$$2x!@$$J6L!#?>aH!#?>-G!#?>AI!#?>AgQnz!#?>;f!#?>4H!tC&Qnz!#?>%!0{7$6E!#c7fK!#c72H!#?N&G!t^$!#?NWe!#?NEf!#?N~!#?N~!#?N~!#?N6Sx>!#?QO=!%iP+<!#=94lx!#=9%!#?Q3C!#>'2!$h>$kZO4Qj!?si&mRQDbQk:!#?c?HQiJQlA!#@{$!#3g%bQlZQkW!#?c3!Z,l$!uD7!#?c3HO!#?c-k?O4Qi!KNn&m2Q;wQkB!#?c-M!#?c%LQ31f!6PI-x?O3Sx@eQx@e!1N$~!1N$:M!/B9Yx!RQxV!#=5+!y^0x?O3ei4B4HPR!#BR$Bi4C4AUX0!s4$Ci4D3HP!s3%Di4E4WOKS!s4$Ei4F4ERR!sB%Fi4G3USP!s3$GOBi4H3sfE!s5$H!,{%$!s-7!s0%3~p!$H3+~!s89!$G/$3~!#h,$QjK!#h-$!L_H~!L_H;5<!/G<k^O!&wA3^!/G<4!sL$!/G9^!/e^$5]!#B{~!#B{~!#B{~!%xF4@v!%xF&!1P01@zQk0!%x4$!#B{'iN!/G+H!%x45!0Y},!&I;0jWQA@!%wT$!1Pz+!F:r96!Vo0h6!Vo0:6!Vo0H69O4Sx!F{02x!F{0J6!Vo0a6!Vo0-66!#B{A!Vo0A5VQhn!#B{;!Vo0+p>Qhn!#Bl%!Vny$64!#BlWjb!#B\0!Vni&66!t?$!#B\W!VniE5U!#[+~!#[+~!#[+~!#[+bb!G[1+!1NQ6j<!1NQ&k!2Bd0kA!2#J&!1M\/Db!1M\'!#3c2!1PD1AR!1PD%!#~M2d9!#~MP!ExV$!#]>$k!2#_4;w!1xR%!#BA&<QjPp+05;Q31f4!#44/!1N9117!#=V%KyQ<!Onz+xB!1NP2jo!#=v$!1N@:jp!sf-f!1N11jr!%|Y$xCQ>sQxC!s='!P2f%xD!#>'%xDQxC!s2&?I!1Mv+xD!M]I%juQj!C-l54TO2SxE!2smAd!%,P%xFO2SxGO!%/v,xEO1SxH!%U+2xFO1Sx!0TJ$3SxJ!%06BxEQx!<mT&xHO2QxG!%06%xI!%06UxFQx!,gE&!tT$!+1>%PO4QxJ!%03/jw!uQ%!<md/x!<md%!+1J,VO2Sx!,fc/x!,fc%!%YP9lMO!%Y@&x!9&:2x!9&:+!vW%xMO2SxNQx!9&E-x!9&E/x!9&E,mY!sa$l!4;V'!tc%dM!%/{$g!B[<H!%v@4!4-_&!%/m%5K!%/m35M!%/m5!+3,&dO2Qs6!/AV0!%v8%x!=<=5h!J5j2h!%v80h!%v8'x!5=F1h!%v88h!4Bw%x!%We%x!%We0Q5>!sI'!%/X2!/Cl%Sx!,uG%x!?@K4!/D7&!%WL-h!HO47h!HO42mpQh!7U[1!/4J'xReQx!?r6%!+vB%!'g7/T!%/K1!+66%O!,A}&!s5'!v=-!s=,!%/O%qhQ1uQq!=jq6!+w7%!%/4/s!3Fy%s!3Fy7!:]d%!'fw1!,HV&!'fw2W!sT2mxp+05!A#s1p!/CF+xSeQxSQ56Qn!4o12pP!%-t/!,mc%O2Qp!>D51!s@&!%-n2k!+0d%x!>=t%x!>=t4!sI&!%-[2l!/0E%x!=k#%x!=k#4l!/@95!/Bc&!y41!/By'!sP'm~Ql!%s{2!/Bq&xVeQxVp-!QQJ~GvO2Q!QQG6!MtAIjv!Mt8~!Mt8~!Mt8J!#U'G!#B{$3~!#r`8!sL&0OBOBOBi4I4Heq!uv$4Ii4J2m!#V{$Ji4K2S!u:$4Ki4L2WM!s2$Li4M2M!uL$4Mi4N3dWD!s3$Ni4O3dS!$4l$Oi4P4dHPQ!s4$Pi4Q9diet_hul!w7$4Qi4R3dHd!s3$Ri4S3dH!s@%Si4T3dHa!s3$Ti4U2AR!s2$Ui4V2N!t-%Vi4W2EL!s2$Wi4X3EX!ty%Xi4Y3ZZA!s3$Yi4Z3ZZF!s3$Zi4[3ZO!#YD$[i4\3Z4!w#$4!w?$4O!ty%!tl%!te%!t^%!tW']2CH!s2$]i4^2MI!s2$^i4_2H!#Yr$_!#Yz%Ii4`2m!#[A$`!s+$K!s+$!t}%!ve%N!tBG!s+$!w1%!yW$4!yW$4!yW$4!yW$4!yW$4!yW$!u>I!s+$!y{$4!y{$4_i4a3F!#\a%a!u9'!s+$J!s+$!u3~!u3e!s+$!u+1!w9~!w9k!s+$!u+'!tl%!t~%!{\$!%$-%a!}|$}!$=`'!Ym^,!,h\-i4b3ST!&D:$b!sS'1!Yn373!#a\%3|p!#3;+|!s89!#aR%|!#I^%KN!#aR~!#aRA2n!E~skP!#aR3!s9$!#K,0!sL%!#aR]3!Waa$3O!#aR~!#aR~!#aR~!G{T$!G{G'KfQ@vQK6O4O4Q!Gzt1@zQL<!GzV$!#aR'K<!#aRG!G}b&!HK['Kc!#aR,!H#01K_QA@QJw!#aR-J!0Qx93e!#aRg3k!#aR93k!#aRG3kO4Sx!U/12x!U/1J3m!#aR`3i!#aR,3h!#aR@3j!#aR@3HQJ!7TO;3G!#}O3!B>N$hO3QJ!7TO%3F!}#%f!#aaWKj!#aa/3i!#aa%3h!tN$!#aaV3F!#aaD3G!#aa~!#aa~!#aa~!#aabB!M~:+!Gy76!#_}02!-g}$!GyI%!Gy<1Ku!H>V-!s:%DKQDb!Gxq'!#4+2!G{<1AR!G{<%Q!G|`+o!H>8/;w!H>8%!#a,%2nQKVp+02m!#a,4!Gx`1xB!GxA2K{!#`n@K|!#`n=K~!#`n%XQ>sQxX!s='!L|0$SxY!#=G%xYQxX!s2&?I!Gwg+xY!#`n%L2QL3Q!GP?$LhQLiQLkQLlQLoQLqQ!GM>$LsQ!GLnILuQLvQLwQLzQL{QL|QL}QM0QM1QM3QM4QM5QM6QM8Q!GH1$M;QM<QM=QM?QM@QMBQMCQMDQMEQMFQ!GDY$MJQMLQMMQMOQMPQMSQMTQMVQMWQMYQM[QMZ!#RFzmB!#R>^L3!#R>~!#R>~!#R>J!#EoG!#3X$3|!#R>9!sL%0!#L8~!#L8?!#J+S!$'9'!wZ%z!s2,!s8,013p!uf:!sJ%!uf&!NK2<!sj$o!sj:o!sj'!$+u&!#I\8!PYH~!PYH~!PYHh!#9h:!#FT$A7O4Q!ObN'A:Q@vQD!'<,$A!MzP4uQAB!#FT-A!378H@{Q@}O4QA!#9F&A!25`-!OhT1@uQA@Q@!0qN/@r!#FT9!<]&9!PRz~!PRz~!PRzS!xN+!PPl4!OUw7?hO2!PPE&?WQ!PO=$p+02>Q!PJ{;O3e!}\&!Ph=;pB013`!}\:`!}\3!s<$!R1yA!sx$R!sx:R!sx'!~N&;KQ;~!tu$O6!#U68!T,P&Q!T,C'gQ!Sf>fO7eO7!tA0!UGQY!Y9T-2M!UGQ$!t2,!vV$!#8P%!t<gf!t</K!t<%J!#5v~!#5v~!#5va!R'g$!QAN2!Ph@+Yp!Nj+$!Ph@5!T'OF!w$$!v~$!R'g5`!#TCg2f!#TC92f!#TCG2fO4SxZ!#TC2Z!#TC;:!2`U_2d!#T3,2c!#T3@2e!#T3@2CQ=!V,v<B!#T33!Pm$%O3Q=!V,v&!%A3$2a!#T3&!Sd]^g!$R\12d!#TC%!PnC$B!#TCV2A!#TCD2B!#TC~!#TC~!#TC~!#TC6!~Q,Ep+!U{mH!#S~'1fO!UHJ,e!UHJ-<p!T&~lp+!UHc&!UHJ$j!SfI%i!#=2%F!#33,7ei4c4ERRhpB214ci4d3ZK!s3%di4e4Z104pB014ei4f3Z96!s3$f!%0nBi4g3Z9!w6$4g!#l;6!sS1h3Z8!&?Y$h!sSC!sL$[!sLHZ!sLHY!tmEi3Z5!uo%i!syH\!syEj3Z4!#n}$j!sSEk3Z3!tN%k!sSEl3Z3!w?%l!sSEm3Z2!xN%m!sSEn3Z1!tU%n!sSEo3Z1!tU%o!sSEp2Z!xm%p!sREq2Z!vW%q!sR?213Hi4r3PV!#Dd$r!#A-bf!Ubl-1G!W4X$F!#A'~!#A'~!#A'f!XZ14!#A'&!WsY&!#A'5!WYRQ!#A'41\!#A'g1b!#A'91b!#A'G1bO4Sx[!#A'2[!#nHI1d!#nH`1`!#A;,1_!#A;@1a!#A;=f~!&>H'1[O2Sx\!#AE7f}!#AB3!V'>%O3Qx\Q3Ff|O1p+01]!#A?e1c!#A?11`!#A?%1_f}!#A<Sf|!#A9Af}!#A6~!#A6~!#A6~!#A6?!XtR7!#@l$fa!#@v&f`O!\:k&!Yq|?!\:s$OOfeQ3]f!Ua[%1B!#@71s2A!#Q{$spB014Xi4t2RL!s2$t!#8Z&1!#=-=21!#9$6!$,,-!sr$W!#=zGV!t@G4U!sr=i4u3WBR!sM$ui4v4PVAB!s4$vi4w5PVBL!%Fz$wi4x3PV!#;;$xi4y3PV!#;t$yi4z3ZS!%Lb$zi4{3IDS!s3${i4|3CFG!s3$|i4}3AN1!s3$}i4~3AN!st%~i503SCHpB0150i513FR!xc$51i523RAE!s3$2i532TP!s2$3i544SP!#>G$54i552!u,%55i564SP!s4&6i574LOS!s\%7i583AT!ws$5!u3%!uS%^i593AUX!s?$9i5:3ER!v2$5:i5;8ALLOCINJ!s8$;i5<4LBL!u2$5<i5=2H!t,%=i5>4errv!s4$>i5?2wb!s2$?i5@2p!s>%@i5A2a!s>%Ai5B2lo!s2$Bi5C2fc!s2$Ci5D2F!tP%Di5E2t!u_%Ei5F2t5!s2$Fi5G2t4!s2$Gi5H2t3!s2$Hi5I3s1!w-$5Ii5J3s![2~$5Ji5K2s9!s2$Ki5L2s!uz$5Li5M2s7!s2$Mi5N2s!t<%Ni5O2s!t<%Oi5P2s!t<%Pi5Q2s!t<%Qi5R2s!~1$5Ri5S2a!sn%Si5T2a!sn%Ti5U2a!sn%Ui5V2a!sn%Vi5W2s!tw%Wi5X2s!tv%Xi5Y2t!sz%Yi5Z2t!sJ%Zi5[2t!sJ%[i5\2tp!s2$\i5]2g!s2%]i5^2s!s2%^i5_2ra!s2$_pB012Ri5`2HA!s8$`i5a3LB!x{%ai5b2L!yJ%bi5c2!]_&$5!wU$3Fg08h9eo").
Qed.
End Init2P.

(** the hook steps from malloc's and free's contracts (HookRawPProof) *)
Section Discharge2.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  Theorem init2_P2_ok : inflateInit2_stmtP2.
  Proof.
    exact (init2_P2 HookRawPProof.zalloc_hook_denied_ok (HookRawPProof.zalloc_hook_granted_ok MALLOC)
                    (HookRawPProof.zfree_hook_raw_ok FREE)).
  Qed.

  (** ZI_P's zi_init2 field at the concrete representation, by conversion *)
  Theorem init2_P_ok : ZiStmtDP.inflateInit2_stmtP ZiRepP.srep_inf.
  Proof. exact init2_P2_ok. Qed.
End Discharge2.
