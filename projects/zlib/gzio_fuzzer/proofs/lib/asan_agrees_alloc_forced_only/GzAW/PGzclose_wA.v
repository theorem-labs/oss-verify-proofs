(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzKeepA KitA WalkA RtCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import GzLeafA GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import KitAW GzCreditA GzWriteContractsA GzWriteCallsA GzDeflCallsA GzSzA.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzclose_wA () := KReplay.lz_vm "#&[fI99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib4Init9Datatypes4li!sFAprod!sF/7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u?<6option00C!w$h1A8RT_iface3rtsI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00C56Stdlib6ZArith6BinInt1Z2lt!v`>Z01C!yNr6g_self!t_<3add!t`@!wuH1!t-=powC4!sC&5Lists4List2InK!zjA!v%t=GZ_STATE_SIZEC!tL15Logic3notI!s?72eq!z0k!wb1ize!t?83and!y^@e!t\s8g_direct!x:=oppC:!tDg4GzAW;PGzclose_wA8GzCloseW6gw_atPC!#48?7Z_to_bv!uyl5GzRel:head_cells!xs:x00C!#3$95!~p$7Prelude5bvmap!tni3Lib6MState2MS!szm5Frame3mkR!w4A;bv_unsigne!#31@3K!#7[B2!u4i6Common8PropExec7seg_rom!w6nImageA5asegs!s}m2FP4frm0!|T~!|T$3gwI!u+m4Step8rw!|%%!#7]<list02I!z_mCells4cell00K!s}x1!uDB1!vdnExec3ev!#9W84True00!#:478eq_ind_r!sD86!sD%!yi~!yi$8gwI!#?1$!#BVi6Shadow3acc!#9h<sub!#Cns6rt_sp!#Dnt9STACK_WIN!t%t7rt_liv!#>2i3GzA4KitA=acc_zero_byte!#C,'9micromega;ZifyClasses7rew_iff!z}3Peano2l!z{53Nat3addK!#=<j;GzContracts5gz_fn0A!t'~0D!t'~06!t'~0G!|`<6of_nat!xZB5mkrel!#NB;3nat!#Es44Znat5Nat2Z6inj_l!yhC6mkapp2!sn+5!sm$8!yg$Na!yV+!t6>7inj_!#L0/!#I&11!w+x9gz_callee05!tl>9is_nonneg!wU<>pow_po!sND:pow!sJ&!w\<:comparison!#JX=7!sL%eI!wb5:ZM!wm,!s\$!vO$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#XN<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203!spE!sIF!#@X=!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#[t-!sF81!t@A=!t@0C!y}<4find!{W<=mod!|q$bound!{1@1!wwI5!#6\<modulo!ty69SatDivModCZ_mod!~'&!s,&!td@3!|QF8!sJF5!sJF!z#F4!#G9l3Mem8bytes_a!#Vu<6shiftr!tEq@!tE'_ov_readK!#;3?1!sEA2!#;0A;!#Ar%_revC!sp;6lengthC!#baY!u>&_!uO$!vKq2wa!#U1C1!uN,!#`u$7ListDef6firstn!sE;5skipn!#:M<add_0_r!#JA<div!#>=73and!#bw=7div_pos!sG<Bdiv_lt_upper!#3C;!|'27!sIE!#3D<3mul!sC<?!{l%_!u,%w2!#J%q:keep_intro!t$r4kee!#^Hm8StepFast;sf_evt_stepK!#nwC1!#]z@D!#b0%_obligation_1K!#`y?5Instr5instr05!sRG;branch_co!#?Q$!#b#F4tree02!sSO1!#c%H6bv_eqb!#3uY:fetch_word!#={A2!t0Z8is_ecallI!wMM!#etBDecodeC:d!s-$_any!zWv8sf_cong!xP<!uoB>!#sS&result!x>C3Sem2w0!{FA6bv_add!y0I4sext!v7v<sf_!{i&p!#[:=eqb!tKm7ZBridgeBinr64!#i>'_lit!t3u6zr!t#$!#@X;eqb_eq!#`U79False_i!#9\7!#E[51!#CTE7!#bI75!t8$!#P1>eqb_neq!v?i!#ks26!zH$i!znA9bv_!wp%!wlm4StepD!xp+!#8@&!{}D3Sem5alu64!#8_Galuop!#g_j!v[38alu!v]$!#::M8!#5:}T!y:|srli!w6N7!#51Iz!#51k!wa8!u+L!wa%9!tYy5!{<%!|HqF!|H7_r!u8y7!{N&!vjN:!#3X@:bv_extrac!$0P>N!#<\<!#=L26BvBase@le!#N1$_to_wor!w=n3Mem3sxb!#7O;9add_assoc!tCqAsext!vL'!#m2$!xTx9b_add!#?T}load_goal!y^N6!sRHmsize!#xmn!u-+?sf_install!u6$I!#:;C4core00K!sOJ!#J>I9bvmap_se!wcw7sf_refl!#MMS2!#Y5;4negb!{nq4sx32!sym!$#_$6cbytes!$$^x2!#4+qle!#`}q@!#3a/!t,p4Step@!$,}&!#^K$a!z{j!$<c,x_hav!$<+s3g_x!y%y5!tyl!$;+$7pad0_14!uxs5x_pos!wutg_mod!wut4g_fd!#49;3fs!z6ug_path!s}vwan!t|t7g_level!s~s:g_strategy!z>tg_err!|;r8msg_addr!#9<r7cell!#55k!s~,5csize!#A9M3!tPm!$E{%A!#ZC-_wrap!#Y#75proj!#y8+4Bool!s'$=negb_true_iff!#9VmExec8evt_done!$,I9x!#s13!$=6-!t}7>!t}$f!#[D$!t~l!#kD&>mod64_int_eq_l!#n]D6!tOr7sx32_wz!s}m<!$0X,A5env_A!}ll!$5b/ow!#\nk!t%23gzf!t#x6src_ok!t&i!$]r-ART!s{t7call!t|l3GzA?GzLib!y4,;errno_cellA!#8~r8GZ_WRITE!t#s6g_seek!|?z4TP_AI!#}B:Forall!$Bi3!#@i,snd!$_v64incl!y8t9rt_frames!$[~~!$[~+X!u8t8entry_!#D>m9GzEnvLaws8env_laws!t&v;law_mem_inv!t,v7law_stk!t%v=!t%%ack_s!$#_j!w=1law_perm!u3{own_write!u3|ush!xC{po!w:w?law!~h%_local!t1v>!t1,refl!u;~me_trans!u;~me_mono!u;~me_above!u;{client!}yz@!t0-!|xn!#]{&7!#67o3!$k2+!#60k!#:@-RT_STACK!t$t:U!$]h$TO!$qFAD!$m8,_in_range!#r,Dmodulus!$2~Y5wview!xgq3m!#r^j!#@837gw_sp3!$Oz6!$S~:!$PND5Psatz06!sOK!tLO1!yft<af_sp0!y5&!{ntSEGTO!#GC/!#U0-or!$}Wm!#[c$5fp_of!s{r7gzf_r!#_`m!$aU2o!#C;l!#jq+n!#xRk!u$27POS_MAX!t'x6in_i!#dkt5g_how!s|s7g_star!t|we!{+n!#ie-s!#hfvre!#zqk!#Tb0kip!vzts_ain!t{wt!#L,m!s}'s_nou!vyus_a!s}v7GZ_READ!s~s4zle!wxub_data!tztg_!ytn!#oX%ou!$ybn!#3n/!xuwg_again!#my77f_equ!#P|m!vA&gz_!#h&m!#J>+:munch!#Qum!t%,5!t%$!u#twmono!u#yw!#R_l!s|,9stk_carve!%088!$ez$fl!$fNA3inj!sI68ZifyInst7Inj_Z_Z!$|UDap!$^Zm3TacA!$/g'split_CB!#g2<!tKt;mk_CB!%86&!$<aK7!#zNM4!#P=Y<write_to_me!%>#m!$5|%!$Mzv@!$>G,store!$EpQ=Z_to_!$Eu&!toz!tg$8!%Ip&!t2u=sf_addr_ztobv!%:};!#_v$!sD76eq_sym!tiv6!ti$!%=xnStep7zhandle!s}r5zsiz!s{n!$,D$:!#3p%!t%p!t~$>!#4u'bound!#4Up5dfa!zlo!$\H$!#ak%!{y%_c!}+r!t2$!#8',!t3$!#|jk!w=5!#e,q!yF%8cell_up!$WBr4ztg!%:2B9and_morph!%9MBeq!$3?p3Mem:!$}s$_!#8yo3Tac?!z,&tx!$wd$K!t+p4ibnd!$REn!}5$ib!zxp3Tac9!u}+!$j6E6!{>nFrame6inside!uIq4zins!syq=!#K#$!#AA$h!t&q:zin!#4F%!v}s;!#K,$!#rHrTac;stk!v,q!#h`-af!#vh$!t$t7a!#uS$K!#ia:!#l't=!#ww&tatic!uHuin!#Vtm!$3I-in_f!wLy@!t%+_shadow!{^s7out!#3^mGzP6GzCall>disj_all_keeps!$7w6;!$8Y$_imp!#U2s=disjoint_f!%eLk!#lI18!uX'!t+x5!vU%!w]kA7GzKeepA9gzf!wY&!%_u~!%_u&in!%%<k!$?M28ERRNO_IV!t-z9live_!%8il!~5/af!$,2&consts!#6J{!t,o!#G2'8r!$Fo$!u,l6LayoutHg_GOT!#5@%_offset!t7$!t6rOg!t2'memory_dynamic_addres!uMm!%gf%SHB!u8r@!vH%detect_uar!v@u!t&&!$@u$use_after_return!znt;af_acc!%gin!#M,%5wr!$][k!|o/af!t{$!$,An!#lm'6gz!$'#o!$'~'_head!s}r;GZ_OFF_STRM!u$szs!u$w9gz_fields!w~v!#fzk!t}0zstat!y}s<ivs_!#A_&!t&r5gz_f!$$|tb_ptr!&?`r6gz_src!&5Ut5s_src!x}scomp_liveK!u~z1!#DI~oseW9gw_skipn!{8j!%7B3v_aui!%I8=!%`?$l!%ChDconc!#94j!tt4b!tt%!#tuM!%&[q8load_u6!%%Yto!%%Yv!%?'5lui!t&zb_lu!%A_N1!{1}ddiw!%IwH32!sNFlow3!&:Ezw!t|%!vVN;!{9q3zx!%6aqAz!%?Qx3!%<A2load!#{-}!#yC$2!waN3!tTv:sf!#|9$MR!t+v7sf_btgt!#:_~oseW<g!#ts&ni!#[Fx3gzw!$nP~!$nP+!wNk!$|}&6gzw_wz".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read asegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** gzclose_w's four free sites (the returns after its calls of free) are allocation sites. *)
Lemma gw_site_o : In 0x8bc68 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_i : In 0x8bc84 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_p : In 0x8bcb0 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_s : In 0x8bce0 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_sp32 : forall (sp : word), 32 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32.
Proof.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** gzclose_w's result from close's result: Z_ERRNO if it failed, else [rv] (GzC2W/PGzCloseW's [cw_val]). *)
Definition gw_val (rv : Z) (rr : Z + Z) : Z := match rr with inr _ => Z_ERRNO | inl _ => rv end.

(** close's C result, and as a0 holds it. *)
Definition gw_rc (rr : Z + Z) : Z := match rr with inl _ => 0 | inr _ => -1 end.

(** close's result relation ([GzWriteCallsA.close_wr_cspecA]'s). *)
Definition gw_closeR {St : Type} (rr : Z + Z) (_ : St) (m' : mem) (a0' : word) : Prop :=
  match rr with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end /\ errno_cellA m'.

Lemma gw_lor_ones : forall y, 0 <= y < 2 ^ 64 -> Z.lor 18446744073709551615 y = 18446744073709551615.
Proof.
  intros y Hy. change 18446744073709551615 with (Z.ones 64). rewrite Z.lor_comm.
  destruct (Z.eq_dec y 0) as [E|E]; [subst y; reflexivity|].
  apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.

(** [((ret != -1) - 1) | s2] as the code computes it (sltiu, addw, or): s2 if close returned 0, else -1
    (GzC2W/PGzCloseW's [cw_or_val], in the form the ASan stepper leaves). *)
Lemma gw_or_val : forall rv rr,
  wz (Z.lor (bv_swrap 32 (Z.b2z (gw_rc rr mod 18446744073709551616 <? 18446744073709551615) + -1)
               mod 18446744073709551616)
            (bv_unsigned (gzw rv))) = gzw (gw_val rv rr).
Proof.
  intros rv [v|v]; cbn [gw_rc gw_val].
  - change (bv_swrap 32 (Z.b2z (0 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 0.
    rewrite Z.lor_0_l. apply Z_to_bv_bv_unsigned.
  - change (bv_swrap 32 (Z.b2z (-1 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 18446744073709551615.
    pose proof (bv_unsigned_in_range 64 (gzw rv)) as R. unfold bv_modulus in R. cbn in R.
    rewrite gw_lor_ones by lia. unfold gzw, Z_ERRNO. change ((-1) mod 2 ^ 64) with 18446744073709551615. reflexivity.
Qed.

Section GzCloseW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.
Hypothesis Hpc : pc_of FGzclose_w = 0x8bb1c.
Hypothesis Hpc_z : pc_of FGz_zero = 0x89bac.
Hypothesis Hpc_c : pc_of FGz_comp = 0x8b090.
Hypothesis Hpc_e : pc_of FGz_error = 0x889f8.
Hypothesis Hcpc_f : cpc_of CFree = 0x58868.
Hypothesis Hcpc_c : cpc_of CClose = 0xc4860.
Hypothesis Hcpc_d : cpc_of CDeflateEnd = 0x8c630.
Hypothesis Hstk_z : 32 + stack_of FGz_zero <= stack_of FGzclose_w.
Hypothesis Hstk_c : 32 + stack_of FGz_comp <= stack_of FGzclose_w.
Hypothesis Hstk_e : 32 + stack_of FGz_error <= stack_of FGzclose_w.
Hypothesis Hstk_d : 32 + cstack_of CDeflateEnd <= stack_of FGzclose_w.
Hypothesis Hstk_f : 32 + cstack_of CFree <= stack_of FGzclose_w.
Hypothesis Hstk_cl : 32 + cstack_of CClose <= stack_of FGzclose_w.
Hypothesis Hstk_rt : 32 + RT_STACK <= stack_of FGzclose_w.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
(** What the gz layer owns is 8-aligned (malloc chunks; PGzclose_rA and PGzlookOkA take the same law). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
(** The callees' budgets within gzclose_w's: each fake-frame depth at most gzclose_w's, the live chunks of gz_zero,
    gz_comp and gz_error added up, gz_error's credit and gz_init's part nonnegative. *)
Hypothesis Hfk_z : (fk_of FGz_zero <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_c : (fk_of FGz_comp <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_d : (cfk_of CDeflateEnd <= fk_of FGzclose_w)%nat.
Hypothesis Hlv : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzclose_w)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
(** The write side's credit (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hcomp : gz_comp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis HDEND : dend_cspecA gops addr zrd dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of cfk_of.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis HCLOSE : close_wr_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of wr_ok.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    cl_push law 9; PGzclose_rA takes the same two). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation FRC4 s2 s1 s0 ra := [C8 s2; C8 s1; C8 s0; C8 ra].

Local Ltac laws :=
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).

(** errno's cell across a call with no client writes. *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of client cfk_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree asegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA asegs node nstep obsF c0 s (fun a s' cf' => implMA asegs node nstep obsF (k a) s' Q cf') cf ->
  implMA asegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof using Hnobs gbind_mbind.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind asegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA asegs node nstep obsF (gret gops a) s Q cf.
Proof using gret_mret.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret asegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

(** ** Inside gzclose_w's frame *)

(** gzclose_w's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world (at
    the entry: [c], [s], [m], [Σ0]) framed below gzclose_w's frame, the runtime's invariant, and the live set's
    bookkeeping since the entry ([O0]). *)
Definition gwI (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 O : list (ptr * Z)) (Σ : rts RT)
    (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s st m m1 sp ERRNO_IV
  /\ mem_inv asegs m1 /\ ART RT Σ m1 /\ stk asegs m1 lo (bv_unsigned sp + -32)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O
  /\ errno_cellA m1.

(** At the frame push (the free stack lies above the image, so above errno's cell). *)
Lemma gwI_init : forall sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo ->
  munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> ART RT Σ m1 ->
  stk asegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp -> errno_cellA m -> 0x624000 <= lo ->
  gwI sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] MU WM Hmi HART Hst Hlo Hec Hseg.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite gw_sp32 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply live_keep_refl|].
  apply (errno_munch m m1 _ Hec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I].
Qed.

(** After a callee's return at gzclose_w's frame; the callee's client writes [Xc] lie within errno's cell. *)
Lemma gwI_call : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> (forall x, outside ERRNO_IV x -> outside Xc x) ->
  ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc
         (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & _)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' HXc HART' Hmi' Hst' Efr' Esp' Hlk' Hlo Hec'.
  laws.
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ Xc ERRNO_IV Hf' ltac:(rewrite gw_sp32 by lia; lia)
                                               HXc))|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  split; [exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk')| exact Hec'].
Qed.

(** What the gz layer owns, up to a permutation. *)
Lemma gwI_perm : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> Permutation O O' -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ st m1 (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & Hec)
         HP.
  laws.
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|].
  split; [exact Hf|]. split; [exact Hmi1|]. split; [exact HART|]. split; [exact Hst|].
  split.
  { rewrite Forall_forall in Hl |- *. intros x Hx. apply Hl.
    eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx]. }
  split; [exact Hcl|]. split; [exact Hcf|].
  split; [rewrite <- (Permutation_length HP); exact Hbd|].
  split; [exact Efr|]. split; [exact Esp|].
  split; [exact (live_keep_perm_r _ _ _ _ _ _ HP Hlk)| exact Hec].
Qed.

Lemma gwI_eqO : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  O = O' -> gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using. intros. subst. assumption. Qed.

Lemma gwI_envA : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> tp = wz TP_A -> env_A Σ c st m1 O (wz (bv_unsigned sp + -32)) tp lo.
Proof using.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & _ & Hl & Hcl & Hcf & Hbd & _) Htp.
  exact (conj He (conj Htp (conj Hl (conj Hcl (conj Hcf Hbd))))).
Qed.

(** A callee's [call_ok] at gzclose_w's frame. *)
Lemma gwI_call_ok : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> lo + 32 + RT_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  call_ok RT Σ m1 (wz (bv_unsigned sp + -32)) lo.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & Hst & _ & _ & _ & _ & _ & Esp & _) H0 H1 H2 H3.
  laws. pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  unfold RT_STACK in H1. unfold call_ok.
  rewrite gw_sp32 by lia.
  split; [exact Hst|]. split; [rewrite Esp; exact H0|]. split; [unfold RT_STACK; lia|]. split; [lia|].
  replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact H3.
Qed.

(** The state block: addressable, below the stack, a live chunk. *)
Lemma gwI_self : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1 (p : ptr),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> In (p, GZ_STATE_SIZE) O ->
  acc asegs m1 (addr p) 248 /\ 0 < addr p /\ addr p + 248 <= rt_sp0 RT Σ - STACK_WIN
  /\ In (addr p, GZ_STATE_SIZE) (rt_live RT Σ).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 p (_ & _ & _ & HART & _ & Hl & _) Hin.
  rewrite Forall_forall in Hl. pose proof (Hl _ Hin) as HinL. cbn [fst snd] in HinL.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART HinL) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART HinL) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe. split; [exact Hacc|]. split; [exact Hp0|]. split; [lia| exact HinL].
Qed.

(** gzclose_w's world, its frame across a callee, from the callee's post. *)
Lemma gw_ret : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (rao s0o s1o s2o : word)
    (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2 /\ rw_cells asegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR He Hf HXc HXf HART Hmi Hst Efr Esp Hlk
         Hlo Hec2.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  split; [exact (gwI_call sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc HI He Hf HXc HART Hmi Hst Efr Esp Hlk Hlo Hec2)|].
  apply (rw_cells_agree asegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
    [exact Hf| rewrite Es; lia| apply HXf; cbn [cells_size csize Nat.add Z.of_nat] in Hx; lia].
Qed.

(** At a callee's entry [pcc] from gzclose_w's frame (return address [rac]): the state block in s0, s1 [s1v], s2
    [s2v], the arguments [Pa] of a0..a2; what the gz layer owns [O]; the budget so far [Bud]; the head [hd] and
    what else the rest needs of memory [Pm]. *)
Definition gw_atX (rac pcc : Z) (Pa : word -> word -> word -> Prop) (s1v s2v : word) (A : Z)
    (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
           s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ Pa a0 a1 a2 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells asegs m1 A hd /\ Pm m1.

(** At [pc] inside gzclose_w (not a callee's entry): the same, with a0 as [Pa0] says. *)
Definition gw_atP (pc : Z) (Pa0 : word -> Prop) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m1 (seg_rom asegs)
    /\ Pa0 a0 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells asegs m1 A hd /\ Pm m1.

(** At a callee's return [rac] to gzclose_w's frame (memory [m1] at the call): the world carried across, the kept
    regions [K] unchanged since [m1], and the callee's result [P] of the memory and a0. *)
Definition gw_atR (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz rac) fc None m2 (seg_rom asegs)
    /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m2
    /\ rw_cells asegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ keeps asegs K m1 m2 /\ P m2 a0.

(** A callee's post at gzclose_w's frame, as [gw_atR]. *)
Lemma gw_after : forall {T : Type} (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (O' : T -> list (ptr * Z))
    (Xc K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (R : T -> St -> mem -> word -> Prop) (r : T) ms,
  ret_pc (wz rac) = wz rac -> lo + 32 <= bv_unsigned sp ->
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r) ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  (forall m2 a0, frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> R r st' m2 a0 -> errno_cellA m2) ->
  gz_post asegs (env_A Σ') frame (wz rac) (wz (bv_unsigned sp + -32)) gp tp (wz A) s1v s2v s3 s4 s5 s6 s7 s8 s9 s10 s11
    c st m1 lo Xc K O' R r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -32))) lo m1 (ms_mem ms) ->
  gw_atR rac s1v s2v A O0 (O' r) K sp gp tp lo c s m m1 Σ0 Σ' st' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 (R r st')
    ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros T rac s1v s2v A O0 O O' Xc K sp gp tp lo c s st st' m m1 Σ0 Σ Σ' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 R
         r ms Erac Hlo HI FR Efr Esp Hlk HXc HXf HE Hpost Haft.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -32)) in Hstk2.
  destruct (gw_ret sp tp lo c s m Σ0 O0 O (O' r) Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR Henv2 Hfr2 HXc HXf HART2 Hmi2
              Hstk2 Efr Esp Hlk Hlo (HE m2 b0 Hfr2 HR)) as (HI2 & FR2).
  unfold gw_atR. exists m2, u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2.
  rewrite Erac. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact FR2|]. split; [exact Hkp2| exact HR].
Qed.

(** A callee's return as a point inside gzclose_w, the head kept. *)
Lemma gw_RtoP : forall (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  In (A, kb) K -> A + Z.of_nat (cells_size hd) <= kb -> rw_cells asegs m1 A hd ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  gw_atP rac (fun _ => True) s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    hd Pm ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros rac s1v s2v A O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P Bud hd Pm
         ms HK Hkb Hhd HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & _).
  unfold gw_atP. exists m2, (wz rac), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [reflexivity|]. split; [exact I|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact HB|].
  split; [exact FR|]. split; [|exact (HPm m2 Hk)].
  apply (rw_cells_agree asegs m1 m2 _ _ Hhd). eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia].
Qed.

(** A point inside gzclose_w, what the gz layer owns restated, the budget and the memory facts weakened. *)
Lemma gw_atP_conv : forall pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (Bud Bud' : Prop) hd (Pm Pm' : mem -> Prop) ms,
  O = O' -> (Bud -> Bud') -> (forall m1, Pm m1 -> Pm' m1) ->
  gw_atP pc Pa0 s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  gw_atP pc Pa0 s1v s2v A O0 O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud' hd Pm' ms.
Proof using.
  intros pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Bud' hd Pm
         Pm' ms EO HB HP
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & H1 & H2 & H3 &
          H4 & H5 & H6 & H7).
  subst O'. exists m1, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact (HB H4)|].
  split; [exact H5|]. split; [exact H6| exact (HP m1 H7)].
Qed.

(** The path (a NUL-terminated string in a kept region) at a later memory. *)
Lemma gw_path_keeps : forall (m1 m2 : mem) (K : list (Z * Z)) (P : Z) (path : list Z),
  GzContracts.cstr asegs m1 P path -> In (P, P + (zlen path + 1)) K -> keeps asegs K m1 m2 ->
  GzContracts.cstr asegs m2 P path.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 m2 K P path [Hb Hf] Hin Hk. split; [|exact Hf].
  apply (bytes_at_agree asegs m1 m2 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| exact Hin| lia|].
  unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** The head as gz_error leaves it for gzclose_w: x.have [h], the error [e], no message. *)
Definition gw_hde (g : G) (h e nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : list cell :=
  gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
    (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1.

Lemma gw_hde_size : forall g h e nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. intros. unfold gw_hde. apply gz_head_size. Qed.

Lemma gw_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof using.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma gw_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof using. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

(** ** gzclose_w's post *)

(** The statement's result relation at [file]. *)
Definition gw_R (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m'.

Definition gw_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post asegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV []
               (fun r => owned (fst r)) (gw_R file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** gzclose_w's post, as [call_contract_Ar] states it, for the entry handle [f] at cost [CT] since the entry's
    [Σ0] (the refund of a result with no handle is 0). *)
Definition gw_Q (f : option G) (file CT : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) : option G * Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (gw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - CT + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned f) (owned (fst r)).

(** The epilogue at 0x8b15c: ra, s0..s2 back, the frame popped, the return. *)
Lemma gw_exit : forall (file : Z) (r : option G * Z) (O0 : list (ptr * Z)) (Σ0 Σ : rts RT)
    (rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  gwI sp tp lo c s m Σ0 O0 (owned (fst r)) Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  gw_R file r st m1 a0 -> frm0 fc -> lo + 32 <= bv_unsigned sp ->
  evt asegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r st)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x8bce4) fc None m1 (seg_rom asegs)).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file r O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0
         a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 F fc Henv0 Htp
         (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _) FR HR Hfc Hlo.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 32) with 32 in Hsfr. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 6 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs32; lia| rewrite Hs32; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge asegs m1 lo (bv_unsigned sp + -32) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL: Z_STREAM_ERROR, nothing touched. *)
Lemma gwA_wexit : forall (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A Σ c s m (owned None) sp tp lo ->
  GzContracts.at_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks None file s m a0 ->
  errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt asegs (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x8bb1c m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Hlaws client cfk_of.
  intros file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Henv [Hf Ha0] Hec Hlo Hfc HART Hcall.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x624000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  subst a0. unfold entry_st.
  destruct Hf as [Hfile _]. cbn in Hfile. subst file.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB asegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv asegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  zstep. if_lit.
  apply (gw_exit 0 (None, Z_STREAM_ERROR) (owned None) Σ Σ ra s0 s1 s2 sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11
           c s s m m1 lo); [exact Henv0| exact Htp| exact HI| exact FR| | exact Hfc| lia].
  unfold gw_R. cbn [fst snd].
  split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity]| exact I]|].
  split; [unfold Z_STREAM_ERROR; lia| split; [reflexivity| exact Hec1]].
Qed.

(** ** The tail: gz_error, free(path), close(fd), free(state) *)

(** gzclose_w once the buffers are gone, the result so far [rv]: gz_error(state, Z_OK, NULL), free(path), close(fd),
    free(state). *)
Definition gw_tail (g : G) (rv : Z) : M St (option G * Z) :=
  gbind gops (gz_error gops g Z_OK None) (fun g1 =>
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, gw_val rv rr))))).

(** From gz_error's return (0x8b10c): path's check passes; a0 := path; jal free. *)
Lemma gwA_aE : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  (forall m2 a0, P m2 a0 ->
     rw_cells asegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x8bc94 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt asegs (gw_atX 0x8bcb0 0x58868 (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HP HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  pose proof (HP m2 a0 Hr) as Hhead2. pose proof (HPm m2 Hk) as Hpm2. clear Hr.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 32). hb (addr (g_self g) + 32).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(path)'s return (0x8b128): fd's check passes; a0 := fd; jal close. *)
Lemma gwA_aP : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb -> - 2 ^ 31 <= g_fd g < 2 ^ 31 ->
  rw_cells asegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x8bcb0 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt asegs (gw_atX 0x8bccc 0xc4860 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp
               tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hfd Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x8bcb0 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud _ Pm ms HK ltac:(rewrite gw_hde_size; change (Z.of_nat 136) with 136; lia) Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 28). hb (addr (g_self g) + 28).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From close's return (0x8b144): s1 := ((ret != -1) - 1) | s2, the result (sltiu, addw, or); a0 := the state
    block; jal free. *)
Lemma gwA_aC : forall (g : G) (h e rv : Z) (rr : Z + Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells asegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x8bccc (wz 2147450880) (gzw rv) (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 (gw_closeR rr st) ms ->
  evt asegs (gw_atX 0x8bce0 0x58868 (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g h e rv rr O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp
         outp start skip how eof past rst pad0 pad1 Pm ms HK Hkb Hhead HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  assert (Hhead2 : rw_cells asegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree asegs m1 m2 _ _ Hhead). rewrite gw_hde_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia]. }
  pose proof (HPm m2 Hk) as Hpm2.
  destruct Hr as [Hr _].
  assert (Ea0 : a0 = wz (gw_rc rr)).
  { destruct rr as [v|v]; cbn [gw_rc]; [destruct Hr as [_ E]; exact E| rewrite Hr, gzw_wz; reflexivity]. }
  subst a0. clear Hr.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep.
  unfold keep in Kh, KI.
  rewrite gw_or_val.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(state)'s return (0x8b158): a0 := s1, then the epilogue. *)
Lemma gwA_aS : forall (file rv : Z) (rr : Z + Z) (O0 : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (A : Z)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) ms,
  env c s m O0 sp tp lo -> tp = wz TP_A -> lo + 32 <= bv_unsigned sp -> in_int rv ->
  gw_atR 0x8bce0 (gzw (gw_val rv rr)) (gzw rv) A O0 [] K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3
    s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt asegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file rv rr O0 K sp gp tp A lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms Henv0 Htp
         Hlo Hrv (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI &
                  FR & _ & _).
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec2).
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ FR) as KFR. clear FR.
  zstep.
  unfold keep in KI, KFR.
  apply (gw_exit file (None, gw_val rv rr) O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m2 lo);
    [exact Henv0| exact Htp| exact KI| exact KFR| | exact Hfc| exact Hlo].
  unfold gw_R. cbn [fst snd].
  split; [split; [reflexivity| exact I]|].
  split; [destruct rr; cbn [gw_val]; unfold Z_ERRNO, in_int in *; lia| split; [reflexivity| exact Hec2]].
Qed.

(** From gz_error's entry (the buffers gone, what the gz layer owns the state block, the message and the path) to
    gzclose_w's post: gz_error(state, Z_OK, NULL), free(path), close(fd), free(state), the result.  The budget so far
    leaves gz_error's credit and live chunks. *)
Lemma gw_tailA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkA.pin PMc mo0)
    (gw_atX 0x8bc94 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0) (wz 2147450880)
       (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA asegs node nstep obsF (gw_tail g rv) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> &
                   (-> & -> & ->) & Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & Hfrm1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & HecI).
  (* errno's cell lies in the image, below the frame (close's footprint) *)
  pose proof (af_sp0_range RT AF Σ m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  (* gz_error(state, Z_OK, NULL) *)
  unfold gw_tail. rewrite (gbind_mbind _ _ (gz_error gops g Z_OK None)).
  pose proof (HERR g Z_OK None 0 [(fst (g_path g), zlen (snd (g_path g)) + 1)] nxt inp outp start skip how eof past rst
                pad0 pad1 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 ltac:(unfold GZ_STATE_SIZE; lia)
                Hplen (or_introl eq_refl) ltac:(cbn; lia) HOr Hmok Hmr) as HE.
  cbv zeta in HE. rewrite Hpc_e in HE.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact HE. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [exact Hhead|]. split; [exact Hpcs|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros g' st1 cf1 (Σ1 & HAs1 & Hfr1 & Hcr1 & Hsp01 & Hvs1 & Hlv1 & Hlk1).
  (* gz_error's result: no message, the rest of the handle g's *)
  destruct (asta_eq RT Σ1 _ _ cf1 HAs1) as (ms1 & [Hp1 _] & _).
  destruct Hp1 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                   _ & _ & _ & _ & _ & HR1).
  destruct HR1 as ((h' & e' & msg' & Eg' & _ & _) & _ & Hnone & _).
  subst g'. pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'. clear Hnone.
  cbv beta.
  change (implMA asegs node nstep obsF
            (gbind gops (gfree gops (Some (fst (g_path g)))) (fun _ =>
             gbind gops (c_close gops (g_fd g)) (fun rr =>
             gbind gops (gfree gops (Some (g_self g))) (fun _ =>
             gret gops (None, gw_val rv rr))))) st1
            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf1).
  rewrite (gbind_mbind _ _ (gfree gops (Some (fst (g_path g))))).
  (* to free(path)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (gw_atX 0x8bcb0 0x58868 (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f)
              [(g_self g, GZ_STATE_SIZE); (fst (g_path g), zlen (snd (g_path g)) + 1)]
              sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ1
               /\ (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr asegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAs1)).
  { intros ms [Hpost Haft].
    eapply (gwA_aE g h' e').
    7: exact (gw_after 0x8bc94 _ _ _ _ _ _ [] _ sp gp tp lo c s st st1 m m1 Σ0 Σ Σ1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ _ ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr1 Hsp01 Hlk1 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf HecI) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - intros m2 a0' (_ & _ & _ & Hh2 & _). exact Hh2.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms2 c2 Hat2 HA2.
  destruct Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & -> & ->
                    & Hfc2 & HI2 & [Bcr2 Blen2] & FR2 & Hhead2 & _).
  pose proof HI2 as (_ & Hfrm2 & _ & HART2 & _ & _ & _ & _ & _ & Efr2 & Esp2 & _ & Hec2).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI2 ltac:(left; reflexivity)) as (_ & _ & HAst2 & _).
  (* free(path) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) (zlen (snd (g_path g)) + 1)) as HF.
  rewrite Hcpc_f in HF.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA2.
  { exact HF. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_p|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI2 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc2. }
  { exact (pin_fdfs_only _ (cfg_model cf1) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf1) mat_stable_true). }
  { exact HART2. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI2 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 (eq_trans Hvs1 Hvs)) as Ec. lia. }
  { rewrite Efr2. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HA3 & Hfr2' & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta. rewrite (gbind_mbind _ _ (c_close gops (g_fd g))).
  (* to close's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x8bccc 0xc4860 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HA3)).
  { intros ms [Hpost Haft].
    eapply (gwA_aP g h' e' _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    10: exact (gw_after 0x8bcb0 _ _ _ _ _ _ [] _ sp gp tp lo c s st1 st2 m m2 Σ0 Σ1 Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI2 FR2 Hfr2' Hsp02
                 Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec2) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - lia.
    - exact Hhead2.
    - intros m3 _. exact I.
    - split; lia. }
  intros ms3 c3 Hat3 HA4.
  destruct Hat3 as (m3 & v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & _).
  pose proof HI3 as (_ & Hfrm3 & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  (* close(fd) *)
  pose proof (HCLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(unfold in_int; lia)) as HCl. rewrite Hcpc_c in HCl.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA4.
  { exact HCl. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfrm3 Hwr0)| split; [reflexivity| exact Hec3]]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros rr st3 cf3 (Σ3 & HA5 & Hfr3' & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  cbv beta. rewrite (gbind_mbind _ _ (gfree gops (Some (g_self g)))).
  (* to free(state)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
           (gw_atX 0x8bce0 0x58868 (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ3 st3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ3
               /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf3 mat_stable_true (asta_pin RT Σ3 _ _ cf3 HA5)).
  { intros ms [Hpost Haft].
    eapply (gwA_aC g h' e' rv rr _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    6: exact (gw_after 0x8bccc _ _ _ _ _ _ ERRNO_IV _ sp gp tp lo c s st2 st3 m m3 Σ0 Σ2 Σ3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 gw_closeR rr ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr3' Hsp03 Hlk3
                (fun _ H => H) HXf3 (fun _ _ _ HR => proj2 HR) Hpost Haft).
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m4 _. exact I.
    - split; lia. }
  intros ms4 c4 Hat4 HA6.
  destruct Hat4 as (m4 & w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & fc4 & -> & ->
                    & Hfc4 & HI4 & [Bcr4 Blen4] & FR4 & _ & _).
  pose proof HI4 as (_ & _ & _ & HART4 & _ & _ & _ & _ & _ & Efr4 & Esp4 & Hlk4 & Hec4).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI4 ltac:(left; reflexivity)) as (_ & _ & HAst4 & _).
  (* free(state) *)
  pose proof (Hfree [] [] (g_self g) GZ_STATE_SIZE) as HFs. rewrite Hcpc_f in HFs.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA6.
  { exact HFs. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_s|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI4 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc4. }
  { exact (pin_fdfs_only _ (cfg_model cf3) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf3) mat_stable_true). }
  { exact HART4. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI4 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs)))) as Ec. lia. }
  { rewrite Efr4. lia. }
  { lia. }
  { lia. }
  intros u' st4 cf4 (Σ4 & HA7 & Hfr4' & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4').
  cbv beta. rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_post Σ4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st4) cf4
           mat_stable_true (asta_pin RT Σ4 _ _ cf4 HA7)).
  - intros ms [Hpost Haft].
    exact (gwA_aS file rv rr (owned f) _ sp gp tp (addr (g_self g)) lo c s m m4 Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 _ ms Henv0 Htp Hlo32 Hrv
             (gw_after 0x8bce0 _ _ _ _ _ _ [] _ sp gp tp lo c s st3 st4 m m4 Σ0 Σ3 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u' ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI4 FR4 Hfr4' Hsp04
                Hlk4' (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec4) Hpost Haft)).
  - intros c' H. destruct (asta_unpin RT Σ4 (fun _ => True) _ _ c' H) as [HA' _].
    exists Σ4. split; [exact HA'|].
    split; [rewrite Hfr4'; exact Efr4|]. split; [cbn [fst cr_backo]; lia|]. split; [rewrite Hsp04; exact Esp4|].
    split; [exact (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))))|]. split; [lia|].
    exact (live_keep_trans _ _ _ _ _ _ _ Hlk4 Hlk4').
Qed.

(** ** The buffers: deflateEnd and free(out) unless direct, free(in) *)

(** A runtime callee by its [call_contract_Au], with nothing after it in the model action (PGzclose_rA's). *)
Lemma implMA_callAu0 : forall {A : Type} (act : @M St A) s (Q : A -> St -> config -> Prop) pc stk fk cr lv O X K O'
    pre Bs R (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  unwind_ch m ra s0 sp ->
  env_A Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post asegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O'
                       R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) -> Q r s' cf') ->
  implMA asegs node nstep obsF act s Q cf.
Proof using.
  intros A act s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
         s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC0 Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
         Hlv0 HA Hk.
  eapply implMA_mono; [exact (HC0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 F fc m c s lo Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
                               Hfk Hcr Hlv0 HA)|].
  exact Hk.
Qed.

(** What gzclose_w does once gz_comp has run (plain GzC2W/PGzCloseW's model, cut at its callees): with buffers,
    deflateEnd and free(out) unless direct, then free(in). *)
Definition gw_bufs (g : G) : M St unit :=
  if negb (g_size g =? 0) then
    gbind gops (if g_direct g =? 0 then
                  gbind gops (match s_z (g_strm g) with
                              | ZDef d => gbind gops (gd_end gops d) (fun _ => gret gops tt)
                              | _ => gunr gops
                              end) (fun _ => gfree gops (b_ptr (g_out g)))
                else gret gops tt) (fun _ => gfree gops (b_ptr (g_in g)))
  else gret gops tt.

(** At 0x8b098 (size's check passed, a0 = &state->size): a0 := size. *)
Lemma gwA_wS : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 <= g_size g < 2 ^ 31 ->
  gw_atP 0x8bc20 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
    st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt asegs (gw_atP 0x8bc24 (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
               st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. rewrite sx32_wz by lia.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size = 0: beqz to 0x8b0fc. *)
Lemma gwA_wZ : forall (g : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  g_size g = 0 ->
  gw_atP 0x8bc24 (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt asegs (gw_atP 0x8bc84 (fun _ => True) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4
               s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using.
  intros g A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  rewrite Hsz.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. if_lit.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct = 0: a0 := the stream; jal deflateEnd. *)
Lemma gwA_wD : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g = 0 ->
  gw_atP 0x8bc24 (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt asegs (gw_atX 0x8bc4c 0x8c630 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself Hsz Hszr Hdir
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m1 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m1 (addr (g_self g) + 64). hb (addr (g_self g) + 64).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh. rewrite Hdir in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  do 2 zstep.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct <> 0: to 0x8b0e0. *)
Lemma gwA_wI : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g <> 0 -> - 2 ^ 31 <= g_direct g < 2 ^ 31 ->
  gw_atP 0x8bc24 (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt asegs (gw_atP 0x8bc68 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao
               s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  ltac2:(KReplay.run1z (kr_t_PGzclose_wA ()) [] "#3jSp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000p,3ptrp,2DSp,2ISO3g001GS10g001gS11!sH%g002GS12O2S13O1S14Q14g002eS15g003HS16g003fS17Q!s%1g004KS18O1O1S19O1S1:!s2%;O1S1<O1S1=O1S1>Q!s%&2p,2Clp,2StQ1>g0050S1?Q15Q16Q1:O1S1@O1S1AO1pB1000S1Bg005RS1Cp,2RTO1Q!s0+!sm'!s%Jp-0Q12!s%=0Q1AO1S1DQ1DQ1Bp-0!tQ%g006gS1Eg007nS1Fg008JS1Gp,4addrg008hS1H!w73fXO4O1O2Q!sX$:?S1I!sX&Q!sS6YO4O1g00:\S1J!w#/;:S1KQ!s%,!w3&LO1S1MO1S1NO1!s$%S1OO2g00;_S1PQ!sl&!sU&Q!s6$KQ1NO1S1RO1S1SO2S1T!sX$<<S1UQ13g00<SS1V!tl%!v3$!tx5ZO4g00=3S1WO4fX!yn$>QS1Xg00>jS1YQ12g00?DS1Z!sc4[O4Q1GO3!ub$@[S1[g00A6S1\Q1GQ!sW6\O4S1]!vd$Q1]Q1PQ!uB&!u?$^O2S1_O2O2Q1XQ!tI'ARS1`!sp4]!tI+Q1[Q1\g00BkQ1_O1S1aQ!sW6^O4S1b!tI&bQ!t6%g00CHS1cQ!wl,K!s/4!s5+!s%+!s5%:!wq'!ww'dO1S1eO1S1f!s7%gO1S1h!sI/i!uM$>g00DoS1jQ1=!vE7_O4!u|%!sG%J!}_2!s%CK!s%@R!u,1!s$IS1kO2S1lfN!{\>_O4O1f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfMfLfKfJfIfHfGfFfEfDg00EUS1m!sx3!t:&f_fCfBfAf@f?f>f=f<f;f:f9O@f8f7ORg00FoS1nQ1B!s%$n!#3'&!s/~!s/Pg00GIQ16!yS'!}}&oO1S1pQ1>O2S1qQ1q!sZ$!#6;$;O1S1rO1S1sQ1s!{J$YQ1EfKg00H5S1tg00IIS1ufA!y='Ig00J]S1vQ1=fp!{C$KG!sp&wO2S1xO2fofn!ve%!s\%!x<>sO4O1S1yO2Q1l!w;,f8f7f6fbfaf`f_!x\05f4f3f2OOf1!tb'iO2S1zf0g00KeS1{Q1>O1S1|fBg00LGS1}g00MeS1~O1O7O3!u_'!tm&!|'7sO4O2f=!sR$g00O<S20f0!~f$g00PNS21fpfnfmflfkfjfifrfqfhfgfBO<Q1[fX!sP%R2S22Q1~fBQ1xg00SJS23g00SjS24g00UAS25fcO1Q23Q24Q25fd!s3/e!s3/fO1g00VXS26Q24O1O3!s$&4Q1[Q!t6+yQ!{K=s!|:6NfMO@O4fLfBO1O2!s$/i202fcpB0120O2i211F!s3$1O2i222t6!s4$!sO$32t5!s4$3O2i242t4!s4$4O2i252t3!s4$5O2i262a7!s4$6O2i272a!sl%7O2i282a!sl%8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a2!s4$;O2i2<2a1!s4$<O2i2=2a0!s4$=O2i2>2t!sP%>O2i2?2t!sP%?O2i2@2t!sP%@O2i2A2ra!s4$AO2i2B2m!sP%Bg00W8S27Q1~Q!#7n/7!#7P,KQ1fO1S28!#5'129!#72$XKS2:pB0000S2;Q1lfP!|#>aO4O1!{c4!#5A2!x'$!#5A0!xk>afEfD!#5<4O@f:OQf9O3f0!#51~!#51\Q!#4g+!#4W0MQ1tQ!#4M/Q!#4H$rO2Q1wO2S2<O2fqfp!#4>IuO4O1S2=!#4>8dfc!#4B3!#4>/zf0Q1|fBQ1}Q!#3tMu!#3t,Q!#3o'Q21frfpfo!#3n'tfsfjfi!#3j&Z!~U/2<!#3<<!s3,g!s3/hO1Q!#3Q?2=!yd>u!#<i8O@S2>O4fN!#3T4!|[$0!s-&1!s-&!s>'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:O!~e+!s-$<!s-&=O!~S+!s-$?!s-&@!s-&AO2!{>~!{>K!{PLN!{P;s!{P+?O2frfq!{PJv!{P%@!{P9e!{R6!{P7C!{PRv!{P<s!}\$!{R'uftfkfjfC!{P%[!zT,CQ2?!{CL!s3'i!{PACQ2@!{P>v!#E=8O@O4fOfC!{M~!{MfQ!#:U'29Q!#9n$T!y,>eO4O1!#5?7!uz/!#>{/!#9v$!v^>e!#HU-!#9v+O@f>OQf=!#9n$!};~!};lP!};;u!};+AO2ftfs!};Jx!};%B!};9gff!}?4!};7E!};Rx!};<ufsfr!}?+wfv!}C$E!};%]!|?,EQ2A!|y?!s3'j!s3/k!};AEQ2B!y[>x!#A;8!};$QfE!};~!};`!{3~!{3K!{<CQ!{<&B!{<3v!{<+CO2fuft!{<Jy!{<%D!{<9h!{>6!{<7F!{<Ry!{<<v!}H$!{>'xfwfnfmfF!{<%^!z@,FQ2C!{/L!s3'l!{<AFQ2D!{<>y!#IS8O@S2EO4fRfF!{?~!{?^!#9L5X!y$>iO4O1!xh8!#9T-!#QQ5!vY>i!#['6fCO@fBOQfA!#9L~!#9LP!},:S!},&D!},3x!},+FO2fwfv!},J{!},%G!},9jfi!wG4!},7H!},R{!},<xfvfu!}1+zfy!}5$H!},%`!|1,HQ2F!|k?!s3'm!s3/n!},AHQ2G!yR>{!#@f8O@O4fTfH!}&~!}&X!{'~!{'bT!{'&E!{'3y!{'+HO2fxfwfA!{'H|!{'%I!{'9k!{,6!{'7I!{'R|!{'<y!}7$!{,'{fzfqfpfI!{'%a!z/,IQ2H!zvL!s3'o!{'AIQ2I!{'>|!#Hm8!{'$UfI!{'~!{'V!#9#5\!xu>mO4O1!#e2'!#9/:!#D>5!vN>m!#Ky2!#9/$O@fFOQfE!#9#~!#9#G!|q:V!|q&G!|q3{!|q+JO2fzfyfC!|qH~!|q%K!|q9m!w<6!|q7K!|qR~!|q<{fyfx!|u+}f|!|y$K!|q%c!{u,KQ2J!|W?!s3'p!s3/q!|qAKQ2K!yI>~!#Rd8!|q$WfK!|q~!|qP!zr~!zrYW!zr&H!zr3|!zr+LO2f{fzfDf@!zrEp+01@!zu%M!zu9n!zw6!zu7L!zuQ!tG'!zx9|!}+$!zz'~f}ftfsfL!zx%d!y|,LQ2L!zkL!s3'r!zxALQ2M!zx=!u-$!#H58!z{$XfL!z{~!z{N!#8f5`!#4j=qO4O1!#j2/!#8n6!#;\5!~C>q!#uf4fLfKO@fJOQfI!#8f~!#8f>!|i:Y!|i&J!|i3~!|i+NO2f}f|fFfB!|iIB!|i%O!|i9!w47!|i7N!|iUB!|i<~f|!~}$!|m$p+01A!{9%vfufN!|o%f!{s,NQ2N!|U?!s3's!s3/t!|oANQ2O!|oAB!#R&8O@S2PO4fZfN!|r~!|rH!zs~!zsPZ!zs&K!zs2!#6]$!zv'QO2f~f}fGfCf?!zvGC!zv%R!zv9q!zx6!zv7O!zvUC!zv;!zc%}!z{,!y>$!z~$fwfvfO!zy%g!y},OQ2Q!zlL!s3'u!zyAOQ2R!zyAC!#Z#8O@O4f[fO!zv~!zvF!#8b5dQ2=!#`T/!#8M6!#;55Q2>fNOQfM!#7l~!#7l5!{n:\!{n&M!{n6B!{n+SO2!#5H,IfE!#n/&!{tAE!{t%T!{t9!vY7!{t7Q!{tUE!{t?!{c$@!~6$!{{$p+01D!zA%yfxfQ!{w%i!z{,QQ2S!{]?!s3'v!s3/w!{wAQQ2T!{wAE!#Ps8!{w$]fQ!{w~!{w@!zn~!znG]!zn&N!zn6C!zn+U!zn%!#5=%JfF!#ma&!znAF!zn%V!zn%>!zn2!~K7!zn7R!znUF!zn$>!zn9C!}1-!zs&!y6$!zv$fzfyfR!zq%j!yu,RQ2U!zdL!s3'x!zqARQ2V!zqAF!#Xh8O@S2WO4f^fR!zt~!zt>!#7e5hQ2D!#U:,!#7m8!}56Q2EfROQfQ!#7e~!#7e+!{l:_!{l&P!{l6E!{l+X!{l%!#52%LfH!#lH&!{lAH!{l%Y!{l%@!{l2!vN7!{l7T!{lUH!{l$@!{l9E!{q+B!{v1p+01G!z<%|f{fT!{r%l!zv,TQ2X!{X?!s3'y!s3/z!{rATQ2Y!{rAH!#Op8O@O4f`fT!{o~!{o8!zf~!zf>`!zf&Q!zf6F!zf+Z!zf%!#5#%MfI!#l'&!zfAI!zf%[!zf%Af=!zf0!~87!zf7U!zfUI!zf$A!zf9Fp!}%+!zk4!y-$!zn$f}f|fU!zi%m!ym,UQ2Z!z\L!s3'{!ziAUQ2[!ziAI!#W]8!zi$afU!zi~!zi6!#7R5l!#Yu=}O4O1!#TH-!#4O7!uT6!#Yu=}!$8v8O@fVOQfU!#8H~!|W;b!|W&S!|W6H!|W+\!|W%!#5d%OfK!#ki&!|WAK!|W%]!|W%Cf?!|W0!vt7!|W7W!|WUK!|W$C!|W9H!|\+E!|a;J!z|$p!#8X%W!|]%o!{a,WQ2\!|C?!s3'|!s3/}!|]AWQ2]!|]AK!#a@8!|]$cfW!|]~!|]0!z^~!z^5c!z^&T!z^6I!z^+^!z^%!#5Y%PfL!#kU&!z^AL!z^%_!z^%Df@f<!z^-!~V7!z^7X!z^UL!z^$D!z^9!z6$!|y%p!zc:Kp!zc'!#8P%X!za%p!ye,XQ2^!zTL!s3'~!zaAXQ2_!zaAL!#WV8!za$dfX!za~!za-!#885pQ2Op!#L\3!xQ8!u76Q2PfZOQfY!#7Hv!{_:e!{_&V!{_6K!{_+`!{_%!#4^$fRfN!#jK&!{_AN!{_%a!{_%FfBf>!{_-!v87!{_7Z!{_UN!{_$F!{_9!{<$!{d$!~#%p!{i5M!y{$p!{s+fZ!{_%r!zc,ZQ2`!{E?!s3&p+01@!s62A!{eAZQ2a!{eAN!#`A8O@S2bO4fffZ!{h~!{h$!zY~!zY+f!zY&W!zY6L!zY+c!zY%!#4Y$fSfO!#j1&!zYAO!zY%d!zY%G!#>t%!zY'!}m7!zY7[!zYUO!zY$G!zY9!z1$!#>T+!z^7Np!z^'!#Rv%[!zY%s!yW,[Q2c!zLR!s6-B!z\A[Q2d!z\AO!#gy8O@O4fgf[!zY~129!#7;5tQ2Vp!#Be>!#7O8!#YI5Q2Wf^OQf]!#7Gm!{c:h!{c&Y!{c6N!{c+e!{c%!#4]$fUfQ!#i~&!{cAQ!{c%f!{c%IfEfAf=!{c'!v0;!{f7]!{fUQ!{f$I!{f9!{C$!{k$!#?a+!{p2Pp+01Op!{z+f]!{f%u!za,]Q2e!{IE!s6-C!s62D!{iA]Q2f!{iAQ!#_y8!{i$if]!{i{!zN~i!zN&Z!zN6O!zN+g!zN%!#4R$fVfR!#i^&!zNAR!zN%h!zN%J!#>h'!zN+!}]:!zQ7^!zQUR!zQ$J!zQ9!z%$!#>N+!zV7Qp!zV'!#Qp%^!zQ%v!yI,^Q2g!zAU!s6-E!zQA^Q2h!zQAR!#gN8O@S2iO4fjf^!zTy!#775x!x|AJO4O1p!#C&C!#7k?!#Y=5!v=AJ!$4k8O@fbOQfa!#8?d!|f:k!|f&\!|f6Q!|f+j!|f%!#5R$fXfT!#jX&!vhAT!|f%k!|f%LfH!#Q3%!|f+!vb@!|l7`!|lUT!|l$L!|l9!|I$!|q$!#@f+!|v2!}Y%p!x~+f`!|l%x!{d,`Q2j!|LE!s6-F!s62G!|lA`Q2k!yUAT!#`G8O@O4flf`!|is!zFul!zF&]!zF6R!zF+l!zF%!#5G$fYfU!#j8&!zFAU!zF%m!zF%M!#?X,!zF&!~/C!zI7a!zIUU!zI$M!zI9!yy$!#?D+!zN7Tp!zN'!#Rh%a!zI%y!yA,aQ2l!z9U!s6-H!zIAaQ2m!zIAU!#gl8!zI$mfa!zIq!#8+5|Q2ap!#;zC!#7xK!#Y45Q2bffOQfe!#7<[!{k:n!{k&_!{k6T!{k+n!{k%!#4F$f[fW!#iL&!{kAW!{k%o!{k%OfK!#Q+'!{k&!#:~H!{q7c!{qUW!{q$O!{q9!{N$!{v$!#@i+!{{2Vp+01Up!xQ+fc!{q%{!zi,cQ2n!{QE!s6-I!s62J!{qAcQ2o!{qAW!#pc8!{q$ofc!{qk!z>lo!z>&`!z>6U!z>+p!z>%!#4;$f\fX!#i+&!z>AX!z>%q!z>%P!#>M/!z>$!}IL!zA7d!zAUX!zA$P!zA9!yq$!#>9+!zF7Wp!zF'!#R^%d!zA%|!y9,dQ2p!z1U!s6-K!zAAdQ2q!zAAX!#f}8!zA$pfd!zAi!#7+4p+01AQ2hp!}z?!#7CY!#Us5Q2ifjOQfi!#78R!{o:q!{o&b!{o6W!{o+r!{o%!#49$f^fZ!#i<&!{oAZ!{o%s!{o%RfN!#Q$,6p!#:DT!{u7f!{uUZ!{u$R!{u9!{R$!{z$!#?j+!|#2Yp+01Xp!xU+ff!{u%~!zm,fQ2r!{UE!s6-L!s62M!{uAfQ2s!{uAZ!#ox8O@S2tO4frff!{xc!z9cr!z9&c!z96X!z9+u!z9%!#41$f_f[!#ht&!z9A[!z9%v!z9%S!#>D0p!#A\S!z98g!z9U[!z9$S!z99!yi$!#>,+!z>7Zp!z>'!#QX%g!z9$p+01@!y4,gQ2u!z+U!s6-N!z<AgQ2v!z<A[!#w88O@O4fsfg!z9a!#7'8E!y#AV!#X:&!~:A!#7_T!#MhA!vFAV!$3Q8O@fnOQfm!#83I!|o:t!|o&e!|o6Z!|o+w!|o%!#5'$faf]!#j$&!vnA]!|o%x!|o%UfQ!#P|-p!#;:S!|o8i!|oU]!|o$U!|o9!|L$!|t$!#@`+!x}2\p+0!|^%!y/%fi!|o+B!{g,iQ2w!|OE!s6-O!s62P!|oAiQ2x!yOA]p!#pb=!|u$ufi!|u[!z-Zu!z-&f!z-6[!z-+y!z-%!#4x$fbf^!#i`&!z-A^!z-%z!z-%V!#?40p!#BGSf6!z-6j!z-U^!z-$V!z-9!yM$!#>l+!z37!x6$!z3$!#4<$fj!z-+C!x~,jQ2y!yvU!s6-Q!z-AjQ2!#4WA^p!#wo@O@S2{O4fvfj!z4Y!#7{8IQ2sp!vcD!#7oT!#XhMQ2tfrOQfq!#73@!{z:w!{z&h!{z6]!{z+|!{z%!#4'$fdf`!#ht&!{zA`!{z%}!{z%XfT!#P{-p!#:lSf8!{z6l!{zU`!{z$X!{z9!{W$!{F$!#@Z+!xG2_p!z/'!xQ%fl!{z+E!zr,lQ2|!{ZE!s6-R!s62S!{zAlQ2}!{zA`p!#p0FO@O4fxfl!{}S!y~Qx!y~&i!y~6^!y~+~!y~%!#3{$fefa!#hT&!y~Aa!y~$30!y~%Y!#>+0p!#AqSf9f5!y~4m!y~Ua!y~$Y!y~9!yV$!#=d+!z'7!x-$!z'$!#R7%m!y~+F!xv,mQ2~!ynU!s6-T!y~AmQ30!y~Aap!#w5I!z%$yfm!z%Q!#6x8MQ2zp!#:?/!}kA!#74J!#DEPQ2{fvOQfu!#6{7!{r:z!{r&k!{r6`!{r'31!{r%!#3s$fgfc!#h[&!{rAc!{r%2!{r%[fW!#Pk-p!#JoSf;f7!{r4o!{rUc!{r$[!{r9!{O$!{w$!x<<bp!z#'!xF%fo!{r+H!zj,oQ3!{RF!s6-U!s62V!{rAoQ32!{rAcp!$$3O!{x${fo!{xK!yvH{!yv&l!yv6a!yv+3!yv%!#3k$fhfd!#h;&!yvAd!yv%4!yv%\!#=l0p!#@{Sf<f8f4!yv2p!yvUd!yv$\!yv9!yN$!#=L+!y{7!w~$!y{$!#Pw%p!yv+I!xn,pQ33!yfU!s6-W!yvApQ34!yvAdp!#v6R!yy$|fp!yyI!#6k8Q!y&Ab!#Wb&!w/$!#:U+!~1A!#7GE!#=NP!vXA!xK$!$2XIO@fzOQfy!#7|-!|{:}!|{&n!|{6c!|{+5!|{%!#4t$fjff!#iG&!vwAf!|{%6!|{%^fZ!#Pg-p!#K&S!#iO$!|{2r!|{Uf!|{$^!|{9!|X$!xwAep!{0'!y%%fr!|{+K!{s,rQ35!|[E!s6-X!s62Y!|{ArQ36!yIAfp!$$=XO@S37O4f~fr!}+C!yq?~!yq&o!yq6d!yq+8!yq%!#4o$fkfg!#i#&!yqAg!yq%9!yq%_!#>h0p!#QzS!$$M%3!yq0s!yqUg!yq$_!yq9!yI$!#>H+!yv7!wy$!yv$!#Qc%s!yq+L!xi,sQ38!yaU!s6-Z!yqAsQ39!yqAgp!#vpWAO@O4p+01@fs!yqA!#7o8UQ36p!}80!#;?+!#7c^!#X5PQ37f~OQf}!#6^$!{b6p+01A!{e&q!{e6f!{e+:!{e%!uG%fmfi!#gu&!{eAi!{e%;!{e%af]!#PE-p!#J]S!$9{%5!{e0u!{eUi!{e$a!{e9!{B$!w{Ahp!yr'!x,%fu!{e+N!z],uQ3:!{EE!s6-[!s62\!{eAuQ3;!{eAip!$#aX!{e'Bfu!{e;!yc9B!yc&r!yc6g!yc+<!yc%!#3K$fnfj!#gR&!ycAj!yc%!&DH%b!#=?0p!#QGS!$#h&OOf2!yc+v!ycUj!yc$b!yc9!y;$!~eA!wk$!yh$!#Q;%v!yc+O!x[,vQ3<!ySU!s6-]!ycAvQ3=!ycAjp+!$-KWO@S3>!yf%Cfv!yf9!#6E8YQ3!yP$!v@,!vm$!#9s+!#6YY!#3{PQ3>p!{{$!s:$B!#6K$!{]1D!{]&t!{]6i!{]+?!{]%!u?%fpfl!#g5&!{]Al!{]%!&DU%df`!#Ou-p!#IgS!$9:&OOf4!{]+x!{]Ul!{]$d!{]9!wx$!wsAkp!yj'!w}%fx!{]+Q!zU,xQ3?!{=E!s6-^!s62_!{]AxQ3@!{]A!zH$!#~SU!#6B&Efx!{Z3!yR0E!yR&u!yR6j!yR+A!yR%!{p%fqfm!#fa&!yRAm!yR%!&@l%e!#<p0p!#P@S!#}o&OOf5Q1zf1Q1|fy!yRUm!yR$e!yR+1!yR/!y&$!~LA!wZ$!yW$!#OQ%y!yR+R!xJ,yQ3A!yBU!s6-`!yRAyQ3B!yRAmp+!$,+W!yR'Ffy!yR1!#5~8]!xsAn!#V6&!t]$!vZ,!w/$!#6Z^!ySQ!vIAnp+!$0TWO@p!vP$!s\$F!#7C$!|i'G!|i&w!|i6l!|i&!|f%!v-%fsfo!#gU&!vqAoO4O1!|c%gfc!#O>-p!#Z/S!$9G&OOf7Q1zf3Q1|f{!|c/g00XgS3CQ!#33'x!uH6m!#33'D!uK%!xX%ftfp!#c&&!uK@20!#33$E!uN%h!#9a0p!#KwS!#yx&OOf8Q1zf4Q1|f|!uN,!uD$!#34E21O4O2fiO3S3!#qG$0f5!#37-np!{=C20p+01op!#EK+}!#37'V!~/,}!vn0n!vn&!~q0a!#3%1b!s62c!s62d!#3I@}!wXA1O4O1!|F@2!$:'Z!#3i&Jf}!#3i-S3G!#3l:a!tzA2!yT%H!tc'!w:-!wg$!#4'^!#S5P!vOA!$KI,p!vTO!#3o$KOQS3If1O3!',=$i2C2mspB012C!{4I0!{4$h!#;B'4!{1/!vC$!v>A!vp,!#T;%|!{1+U!yo,|Q3D!#:j4!{/S!zw=|Q3E!w-A!xm$!$0fU!zW'If|!#;B11[Q3FQ3G!z]&3I!#5c%z!#5c5o!#8,/!z?%fvfr!#gg'3H!#5=$jff!#PY-p!#Z@S!$95&OOf:Q1zf6Q1|f~!#7e-!#:1%!y,A3!y,$kO3g00YES3J!sWC4O4O2!sK$!y]$9!y]-!{J$!}6A24!tC$p!z$0B!y`+!&o>+!s>$!vy/!#uv$!#5n2e!yU2f!s62g!s62!&o_@!tC$!#3u@5!#5qD!t7$!$$3U!z@'!x{$!&pQ,S3K!#5r:e!t{A6!#5r$L!td'!wD,!wq%!#6-^!#RbP!vPA6p+!$'bW!#5r$OOQS3!&x^&~!}K5!$4=$!}K$S3N!us,fzfv!#[x'3LO2S3OQ1lf1!}S1p!#ULS!#qy&OOf>Q1zf:Q1|p!$AI$!}T,!#7n$pB012=!|Z&8!|Z/1p!w]C!x7,!wg-A!|Z+Y!{=0A!v001!|Z7d!|:2!|jH!|Z@A!z]A4!|ZE!{w$!$1bU!|Z'M!tU$!#7w-!#4f,3K!#7y&!yT,!y76!y+$!#5j?6O4O2!yL~!yL,f0Q20f;!y?/5p!~2C27p!|s'!y],E!y?+]!wz0E!y?05!y?7h!xw2i!s62j!s62k!y?D!$XL@28!y?E8p+!$#nW!y?'!yW$!&mb,!v~,6p!#67B!tK$!w'$!}b-F!v~+^!ua0F!v~06!v~7!vnH!s6-l!v~DF!v~A9!v~E9p+!$'sW!v~'!{w$!&iI'!#:l8i!ttA:!#:l$P!t]'!w=,!wj%!#;$^!#W0P!vIA:p+!$/CW!#:l$SO!&qL%p!~Z%!#:l37!#E9-!up&f~fzfv!#:i&PO2!#4`B:O4O2!#oi$!#4b&p!#Z4S!#oj&OOfBQ1zf>!#4`%G!#4`21!wt+!woA:p!xI'!wy,H!|V+a!{90I!v309!|V7l!|62m!s62n!s62o!|VDI!z`A<!|VE<p!#|uX!|V'!yA$!&`p'!v8&b!ts0J!v80:!v87!v$H!s6,20!v8DJ!v8A=!v8E=p+!$$4W!v8'!{#$J!v8%!#3f8m!trA>!#3f$Q!t['!wr$2;!zW1!#3zY!#W#P!vGA>p!$'ZX!#3f$W!#3f-G!#3f5;!#3f/!up+1Cf~!#RQ'3Q!#3iD>O4O2fr!#3k-p!#Z-S!#|W&OOfFQ1zfB!#3i%!&bb/f!w3$d!zN0M!uJ0=!{k6!{;%!s6-1!s622!s623!{kDM!ywA@!{kE!wi$!#yUU!{k'!xX$M!{k&!ti/N!v-0>!v-7!uvH!s6-4!v-DN!v-AA!v-EAp!#|bX!v-'!z1$NO1!~q:21!tpA!&Xm$3R!tY'!wf$2?p!}<&!#3,_!#S~P!vEABp!$$-X!~q%[!~q/!&TW5!&z#$!~q+!up+!#yh$C!#Sz'3R!~tE!&[>$v!~v/p!#W0S!#^t&OOfJQ1zfF!~t&O!#?_2!zG'P!uE0@!{d7!{D8!s6-5!s626!{dD!$M,@2D!{dEDp!#u{X!{d'!xS$Q!#s8$!tg-R!tgAE!tgEEp!#wiX!tg'!zA$RO!$?m825!tnA!&J\$3S!tW'!vE$2Cp!{n&!}_`!#J]P!vCAFp!#{3X!}K%_!}K/O!}K6C!}K0!up+!#iE$!}P%!}N'S!}NE!&M0$z!}P/p!#MjS!#XK&OOfNQ1zfJ!}N&S!}N;T!xXAG!zHE!u_$!$#=U!zH'!w9$UO1g00Ya!w|'!yhBH!tG'!#5a,V!u9:IO4S3T!$m~$^O?!'fZ$[JS3U!uy&V!uy'3TO1S3VQ1O!#3N$1FQ1GQ3V!}s%1\Q1IQ!sE%2g00\]S3Wg00]:S3Xp,2RT!t^$!sB$^RS3Y!#>@$UQ11!'yi$O2S3ZQ1V!'yw%3VQ1WO4g00_mS3[!sh/O3!#XQ+!tu+W!wpAJ!}J%\!u43\!u40!sE$2Q3WQ!u&-?O2Q!t},!tr0\!tr$Q!tm-?!tm'!#3@8:!ttA!&<o$3]!u$$!wd$!x=1!xj$!#3YY!#J<P!{;A!}y$!#zaU!#3@$d!#3@-!&8w52H!#3@/!up+!#dn$Lp!$jS$!#3@$]!#3@DKO4!#uD$@f{fw!$-J$fgp!#MLS!$-N&OOfSQ1zfO!#3C%X!#3C1!zQ+Y!x[AL!#3C$!zN/!sWAM!y4%^!zq0^!zq7B!zq=^!zq4B!zq+!tUI!&4;$3_!tU0_!tU7C!tU=_!tU4C!tU%!|F9>!taA!&-C$3`!tm$!vI$!w#$p!zi&!|Z`!#GiP!|FAOp!#u5X!|F%h!|F/X!|F6L!|F0!up+!#cp$!|K%!|F'`!|FEO!|F'D!|K2p!#J|S!$7s&OOfWQ1zfS!|I&\!#~M2!z<EPO!$8p%!z9&!sTA!&'g$3a!z\7F!z\=a!z\4F!z\&!tEI!%}^$3b!tE7G!tE=b!tE4GO2O!%#$82!#~FAS!tQ%c!t]$!v%$!v\$p!zD'!|5_!#F?P!{yA!t{$!#jBU!{y%l!{y/!%y152P!{y0!up+!#`%$!{~%!{y'c!{yES!{y'H!{~5p!#IUS!$id$f_OOf[Q1zfW!{|&`!{|3!z/ET!#9B&!z+3I!z+;!svAU!sv%!zL2JO2O3g00aFp+01c!siAV!z?%dQ1OQ1IQ3dQ1JQ1<O1S3eO2S3ff9g00bcS3gg00cJS3hg00cdS3iQ3ip,5lv_ofg00d;S3jO1!s8-eXS3kO1O2S3l!s=-g5S3m!s=%n!s=-hRS3o!#3:$\!y2$Ig00ioS3p!sK'Q3jO1O1S3qQ!s;/k!s;%rO2S3s!s@0m!s@%tO2S3u!s@0o!s@%vO2S3wg00jOS3xg00k4S3y!~C$hQ3p!+;w$kSS3zQ3nQ3ug00l5S3{Q3y!s%&!+B$&g00l[S3|Q3p!s%&!u6$m;S3}Q3lQ3sQ!s]7Q!sX1Q3}!uc0Q3qg00m^S3~!sS$qO2!un0Q3rQ!sA&rO2OB!uq0Q3t!sC't!sC1oO1Q3v!sC'vO2O<p,3HlvO4S40Q3wQ3gQ3hp,6cfk!wd%n8S41!xL$!s8$Q!wq,3p!sN+Q4!+,G$42!w3%!sQ-1S43O2S44Q3xQ!w%1Q3z!sh1Q42!tj&42!ug$!sn,Q43!sA'!su$5O<p,5Hfk_dO4S46Q44!u2'!s\'m!u+<!sH-O1S47!sz&8!tq:!sU-Q47!tU'7!tp6!te-eO4S49Q48!te3k!teD!{>%4:!te&;!teBkO1Q4:!te':!teAcO4S4<Q4;!te3j!teD!}:%4=!te&>!teBjO1Q4=!te'=!teAzO4S4?Q4>g00oYS4@!~&34A!~|$G!{9$S4BQ!sI$!x61C!sI&47O2S4DQ!sl/!u3&E!sl'qO2S4F!sl0!sI&G!sl'=O2S4H!sl0!w`&I!sl'rO2S4J!sl0!sI&K!sl':O2S4L!sl0!{}&M!sl'vO2S4N!sl0!sI&O!sl'!w8$P!sI$!}%3Q!sJ'2O2S4Rg010>S4SQ1QQ1SO2S4T!#SR%1QO2S4U!sU&1SO2!s?'TO2!+Q6%4V!s/'W!sN'!s\$XQ2:g010fS4Y!t$%!$J%$0000i2D2H!+9s$DS4ZQ!sS$!sd'!t%+pB1!sF$[Q!tj&^O2S4\Q!t_,^!t_,_O2S4]!tY'^!s/'_!t&&!tR&^!tR,!tL'`!tL1_!tL3af1Q3~g011Jg0120!uX'O2Q4UeS4bO1S4cQ4^f4Q!s3%dQ4VQ12Q26g012QS4eO1Q10Q4eO1g013=S4fQ12f1O2S4gg013[S4hQ12!sE$49S4ig014]S4j!s;'5HS4kg015gS4lQ4lg016GS4mg016gS4nQ12g017RS4oQ12Q18O2S4pg0185S4qg018\S4r!|e$pg019?S4s!}=$eO2O3S4tO4g019bS4uO7g01:BQ!tK&Q4mO2S4vg01:df0f2!v'%;VS4wg01<6S4xO2Q1YQ!s6%Vf0f!v:$xO3dg01=B!t_$Gf1O3O4S4yi2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!+@&$H!sr$\f0Q1If0!u4%2!wo$Hf0!#@J@kO4O1S4zO1i2I7__arith!t1$Ii2J7__sat15!s7$Ji2K!s7&3!s7$Ki2L!s7&2!s7$L!s='M!s=&4!s7$M!se'N5cstr7!s5$Ni2O!s5$6!s5$Oi2P!s5$!t:%Pi2Q!s5$!sh%Qi2R!s5$!tG%Ri2S!s5$!tE%Si2T!s5$1!s5$Ti2U!s5$0!s5$Ui2V4cstr!s4$Vi2W6Hfk_z!sD%Wi2X!s6$c!s6%Xi2Y!s6$e!s6%Yi2Z!s6$d!s6%Zi2[4Hlv!s4%[g01=aQ3fQ1J!+\u$4{Q!#>=$!#<7$!#:V$!#8u$4?Q4>Q4AQ4BQ4CQ4DQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ4RQ4TQ4WQ4ZQ4[Q4\Q4_Q4`Q4aQ!|p$Q!|i%26Q!|a2>HS4|!zm&!|W%Q4i!{$,kQ!|C$Q4mQ!|9$Q!{c%1GO2S4}g01>fS4~!s<&4{O2S50O4Q4uO7Q4vQ4y!uz$E!s+$F!s+$G!#3}%4{O2f!vA%I!s+$J!s+$K!s+$L!s2-M!sD-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[S51!$mc%\Q1Gg01?MS52Q3f!uA&3!#5{$53!s6$O2!w~~!w~4g01?mS54!#L\C!%-|$55!~2$S56!tz$!#7:%56!s1+!s</2Q1IQ4z!sX&7!uT&!#7c'000f2Q4bO1Q4^f5!#7B$58Q4V!+cn+!y`5@^S59!xu$fQ12f2O2f1Q!yr&O4Q!#7M+A<S5:!yy7g01A`S5;!z=9!zT@}Q4qQ!#7h%!+Wz%2S5<!zI&g01BDS5=!sh7f4O6S5>O7Q1{Q4l!{fDr!#9#$Bh!s4$tQ5<O3!{|'JQ1LO1S5?O2O3Q4~Q!#9/&!sG'OO2O3S5@!tf&O8!|3;!#7Z$i2\4__x!%$M$\i2]4__p!#7v$]!+hA,!z~&f!uj$Af2O2S5B!|u$IQ3WQ1If1!xY&Cf2O2Q5?O2!s<%!t_$!#=L-H!s+$\!s+$]!#\r$!yD$!zAA!$xO$5D!t4$!|J&E!z0%5EQ5DfFO!#7K$Ii2^!#8F%!#7z$^!s+$!~A%!~S;!sJ%!~Yri2_1H!s1$_!#74~!#74?!|U5Q4g!#7,'!|29!{nE~Q4p!yv&S5F!{<J!|N%t!s^+G!zYCS5!#?8$FQ1Gf0!#3a+C!ye1S5If0Q4zp!#jy$!sh$!#8=~!#8=?O8g01CK!#nO%cQ1Ig01DbS5J!#=5&!+ok'5KO2Q1k!$,L$1!'TE$@!#;=$5LQ26Q1AO1O3S5MO4g01EB!s{&dQ1IQ5J!|@DWO4O!}K%Q!t9+S5NQ5Mg01FaS5Og01G@S5PQ5OO1f0g01G_Q3hQ!s8&!s-'!w@&J!u/$!s-'O2S5Q!#P@7!se+!sX'!#P@$!s^-R!sI45RO<!#@@~!#@@NQ!#@;V!uS,SQ4qQ5S!#@0B5Q!#@$~!#@$FO4!w|$iQ5O!xX,g01HJQ1AQ5MO2O2eO8Q1YQ1?Q1DO1S5Tg01HjS5!#vp&dg01IoS5V!zR$NQ3p!sn&!yT-4g01K@S5WQ1Dg01KbS5X!t0$!sF%g01LAS5Y!s9$OQ5MO3O3O2S5ZO3Q3J!v|$I!{YJX!{Y8[!|c$!so$YQ5TQ!u4+fQ5Vf0!ty/Q5ZO3i2`1zpB012`f0Q5[g01L_Q5[O1O6!si3eQ5V!sA$!sj2Q3C!#=[$M@S5!#guDY!u/+S5!+xu&5K!#gl$!#<l,0O2S5^Q1Ff0!+yB,!+f{$M!#3[$_O1S5`O2S5aO!%?<&`g01M]S5b!#6@&\Q5]!#<2%c!#EV%cQ5a!xm$N8!sC%!}E~!}EA5HQ5I!#P?Bn!#>M$dp+02E!#8C~!#8CFQ5!{L%NY!vY&5aQ51!v_yS!y1$!xO$e!#Yb+5`!#Yb'5a!#[C'5f!s/'g!#Y_/5`!#Y_35h!#Y_/!sk,!#Y_%5i!x&Gf7!#I?%jQ5f!#?bu5@Q4~g01OES5k!#6|,QO2S5lQ16!+~+$3!#?J'm!#@&It!s~&h!t4$0Q!t+%!sy%5_!$Bo%!#GwH!#@A&If0!#r~$1TO2S5n!|t$Cg01PK!y9%!#G=2!{YB31O!%:\$2G!{V'i2a!#Fh%!#Ws$a!s+$!{gG^!sV-!#9Mr5O4Q5JQ5]Q5KO2S5og01Ph!s6%!#=z~!#=z}!#F9$!z&$5KO2!#V|C!|R%K!#V|~!#V|HO3O6!#95'Q5o!#8;%o!z=&fB!$Ap+g!#6o@ZO!$ApCZp!$Q|XO@O4g01QQS5p!$fY%Xp+02Vp+02Up+02Tp!$$G&!$&8+!t<$Yp!$&B-1hO<S5qfOO2g01RkS5rQ5qO1Q5p!u^,!$m&A\!u^E\p!$J,XO@O4S5sfDO2Q5rQ5sO1g01T?S5t!$,E5L!tvA!&JN$5u!t_+[p!v30!v`$Wp!veD!$,w6!$7%P!vKA]p!$MWXO!sU$6OQ!$,B%!&G'52!&N3&O2S5vp!up/!$Hb$^p!%1x$!s_$5uO2S5w!$,HB]O4O2S5xp!$si&Np!%H6&Fp+01Bf}fyp!$1<Sfu!%Qb$OOfeQ1zfa!$,Q%!&GI'g01U^S5yQ1r!#P5&K!,:A3!,:b@7!sJ:!#Q$+zO1S5{O!#so$5|O!,+H+5}O1!s$AS5~g01VAS60Q1rQ5~O2O3S61g01W4S62g01W`Q5yQ1p!#El&oO1S63O1S64Q60!s?&!t8$2O3!sQ'G!sA-|O1S65!sD+6Q1KQ!u'$66O1S67Q65Q60Q!s/$!tM%8O4S69!t?$9O1S6:Q1tg01XRS6;Q1>Q!s+@g01Y?!,6`$6<Q5WQ1>fiO2Q6<O4!s5%!x`$O2S6=!s;2ZO2S6!ss+<!s?+2GO2S6?!sT$S6@!sY-2YO2S6A!tT1!s_-KO2S6B!s_&C!t8,RO2S6D!sW6CO2S6E!sW$O4!tj/fO2S6F!uk7!u['y!u[&S6G!s8%Q1lO2S6H!t56EO2S6I!sU&J!t6/bO2S6K!uG<IO2S6L!s_&M!s],JO2S6N!ta3q!ta+O!uF&1|!x+=!s\'}!s\+P!u?&5wO2!t[6FO2S6Q!sR&R!w]/XO2S6S!u<<!t|$T!s_&U!u<,NO2S6V!t^3u!t^+W!wZ,Q5v!tb,!t5:LO2S6X!sb&Y!s^'x!uB8DO2S6Z!sR&[!wX/^O2S6\!t3<HO2S6]!s_&^!s],!v;$_!uB3m!uB+`!wX%O4feQ4w!|G&lS6aQ1=Q5!%T1'!{a$bO3S6!&hQ'!,JD4!s5+e!#3i56dO2S6e!sd4!sX%hO1S6f!sS,gO2S6hn010!s#$20000S6i!#6Z4O!$1Z$?Q1sO1S6j!uW$sQ61O2S6kO2Q1YQ6jg01ZYS6lQ1~Q1zO2Q6kO3dQ3~!#|&$[[S6mO2S6n!#|='\;S6oQ61O1Q6m!sR&1?Q11g01];S6pQ12O2S6qO1S6rQ5WQ6qQ1VQ!s?$Q69Q6:O4O2S6s!tR&rg01]gS6t!s{&s!#}<$^XS6u!w=%`4S6v!%XM%!|+<!xm6fj!#5-3CO2S6w!s;2[O2S6xQ6^!|1/ZO2S6y!sx'Y!sT,SO2S6zQ6[!#4/0!w_${!t\?z!yr+|Q6HQ!}H01cO2S6}!sY'!}&-KO2S6~!sr3r!sr'70!#3@M~!s\+1!s8%!z3%!#BS@^O4O!$u`$6@O4Q!#7t+!#7V,OO2S7!}m3fv!t=+3!~w-!#@a4!&`f&!t3%!u5<p+02MO2S74!s|&5!sx1Z!u4;2S76O2Q!#7o0_O2S77!t1'!#7Q,GO2S78!uB3n!uB&!~t+ff0fb!}'&k!$G2,2i2b1ypB012b!#3?$Q!#3:&g01a<S79O3g01aaS7:!u-$zg01bFS7;Q67Q1=Q68O3O3Q!sD'!uU&6:O2S7<O3!~Z-101Q6ig01c1S7=Q6cQ1iQ6dQ6gQ6:Q67Q68!#hW%6dO!$?<&6gO2O9O4Q6cQ4w!~I%f0O2S7>!~C%!t~&76Q6bO3f0O3!u>$!sA-!w7?`O4O2!s`,!$O|7P!z0A!&V%$7?!su$p+02_!x8$p!#H$&!#Iq^!$PeP!#I]@ap!$coX!#I]$:!$O|$!}k<!s+%`Q6_!#4]$6\Q6C!#4P-]O2S7@!|9<!}J$A!|9&B!{F,VO2S7C!~'$!{v/jO2S7D!st1PQ6HQ6MO4Q!#B9'75Q6VQ!#>$$!#3|C!#Dp%S7E!}`07?!~H%U!uD/\O2S7F!uD<NO2S7G!su&HQ6DQ6G!#3[?^!#3[LP!#4V'I!#3XEa!#3X$JO2!#9$$!#D<+YQ6NQ!#CQ&O4fi!~^%f1Q6eQ!#=K2fe!#3C%n!$SO-i2c1KpB112cf1!}&L_!}&+S7KQ4xO!$JE&!#lr$Y!s1%!v:%Q6bO2S7LO3S7MdS7NQ7M!#l#$Q7L!sO$!#>#%dQS7O!sZ&!tK?bO4S7PO2O2S7Q!#3O$R!tR$!#md%1!#l3$6!uD&!sz+!v`$!#6l$S!u&&J!tT$Q!tT+Q7Of0!sJ&T!sz/0Q7Pg01dnS7U!s1%fSS7VQ7P!#_Sw5eQ5gQ5hQ!#g82SQ1Q!#o$$7W!#hg+3e!#hg'!#no$!sH%X!#hr'7Y!s/'Z!#hr/3e!#hr37[!#hr/!sk,!#hr%7\!#a587YQ5jQ4Vf:!#hl$7]!#hl[!$2W]!$%g'7^!sVBpQ4~!#hP/1NO1O3S7_!si+`!$2j,!tb:!t5S=O3S7a!#i[&!#i]H[Q!#t<'_O2S7bO!s;%AQ1Ff1!wh$!#iZ2!|H93=O4S7c!#40%!t6$Ii2d!#iT%9!s7$d!s+$!#iZSi2e!sm&8!s7$e!ss-!#eDr!~W$d!~>/7P!}j&e!~6%!$5e+!~3'1!#3-$f!sF&YQ12f2f!x^$g!|%'h!s>&1f0O3S7i!sd,!$K-$7j!sd$S7k!sX%Q7k!sX&3f2O3S7l!s>%g01gl!t@%f1n20!#7+&12!s-%0i2f1m!xO$fi2g1n!s1$gS7m!u/&7h!x6$f!s+$gS7n!x?;2dO4S7o!$J9%S7p!#6y%!s9$O3S7qg01hLS7r!#AM8!%'NAe!#AM$s!t8$p+02!yQ$bp!#?p&!#Aa^!#dOE!#Aa,!#AM@ep!$tvX!#AM$>!#AMGOQ6N!#AM%KQ7B!#?/-aO2S7t!#>';S!#>''uQ6>Q6C!#A=0nO2S7v!sd07EQ6HQ75O4Q!#AW2!s~-Q!s~+w!#@++!#AXD!#Cc$S7x!#AX0sO2S7yO2Q7H!uR/`O2S7z!tR<R!tR+{Q7CQ6P!#AX?b!#AXLT!t#+|!#AXEeO!,z8$6Y!#Dh/I!#Dh-O4fmQ6efi!#A<$22!#A<-!#=[~!#=[4!$&q:jQ5fp-0!$CW%!#;~2!$Gz$!$H$%!#vW$f1!s6;g!$HA-!us$!$HQ5!$?@X!$H&'K!#hJ$7}O1S7~O2S80g01hkQ4}!#<1&81!#</+!#>&r8!$Pn'!$IF93O6!#=W-!$K0:iR!t9881O6!sc,>O8O8!#=DB!$H^$i2h4__p!$23$h!x>,!#8y$0Q1GO3Q5B!#9{&!s6$g01j6S8!#=\%f5!$N@-!$Hc3]!s+$hf0Q82Q1FQ7cQ1_O2Q7cfHp!#6J&QO!$G~$!#{[$!$$B~!$$BL!#?Y$c!s+$_!s2-!s8+012c!#<d&KQ6mO3Q!#JM9Q7R!sF$!#Ii9S!sc%!#IV5T!s]/0Q7PQ!#?1-e!s^%!#>~2f!s=&XQ7g!-8C'8!s7%iO!#MM&7j!sM$S84!#>^%84!sH$l!sY'g01jS!#>W>!#Zc$i2i1x!s1$iS85!t[&83!xd$b!s+$iS86Q7p!t+$qO1!v=$>g01k4S87Q7yg01lQS88Q16Q5{O1S89Q5yQ89Q3eQ60!s/%O2O3S8:O2S8;O!&'a$YQ1>f0!#7`'!#>\@!&nE$8<!#K3$8=O2S8>O3i2j1b!u4$jS8?!ti%!#8Z+7sQ8;O2O2Q8?Q3~!sB3!$bl$S8@!#PT%>Q8@Q8@O3!'ID2Q7yO2!sq&g01m9S8A!t'+6g01n]S8Bg01oES8CQ7yQ7;Q89Q1=Q8:O3S8DO3S8Eg0201Q7!v9$8:!$'N$!tE%EQ8@Q1>eO3Q!#~w7UQ8<p!#?b&!#ASm!#~|J!#AS$!#AN@fp!%7KX!#AN$?OQ!#?/<!#<O$0Q6~!#AK%}Q7I!#>w-bO2S8!#<x'|Q6xQ6Y!#A00oO2S8G!#@59!#jQ$S8HQ6H!#?z01kO2S8I!t%'{Q6zQ6|!#;+$S8J!#A6A78!t#&K!#?>/8<O2S8LO2!#Cb$!#CU'7u!tF,WO2S8MQ71!t8%N!#@v;c!#@v,S8O!tW9!vH+U!#@y&8P!#@yEf!#@y%75O4Q!#lm'7wQ72Q73O4S8Q!#>/%nQ6hfj!#@|%3!#@|&Q!$%38!$%<17!$%?<!s>%<O1S8!-<b'S8S!#sl38T!s95UQ!$$e$8U!#4'$Vg021PQ8C!$$5%!$$P-!sf$!$$P+4{!sA-S!sA&8:O4S8WQ6:!#I8+!xp/8NQ!wE2!w&+8>!vc-!vR-!wB&!#vQ,!#uc+O2S8X!vq5!#uO$!#uG'8VO2S8Y!#uG&Q!#uB$6hO2Q8YO3dQ!#u2&Q6oQ8V!#u,-!#tm4!uS$O4O2S8Z!#tm&Q6t!s^%8ZO3dg022<S8[!yO$>Q!#tfXsO!#tf2LO2S8\!s;2dO2S8]Q7wO4S8!#zy+2cO2S8_!w%2p+01\O2S8`!w-$!~{/0O2S8a!{~A1D!{~+b!~b$!#N2-1lO2S8c!{d'!}[-TO2S8d!uV3{!sr+e!}s%fO4S8g!#trFp+!+g%$!se%h!}Y/!#;f@!&|:$8i!}e%IO4Q!#5f-!t&+XO2S8j!tC6@!tC+k!u&%l!tJ/!#3w/d!#3w/m!uDA2V!t#+n!v=&!wV$oQ7HO4S8p!tQ,hO2S8q!u''{!s?,PO2S8r!w+3w!t#+sO4S8t!|c&oQ8Xfk!|D&4!#th0k1tpB012kQ8BQ8CQ8LQ8DO3Q8>f0O5!#@g&23XQ8>!uf$6!$3q$8uQ5yQ8uQ5KQ60!s/%!#3Z$v!w6$!#@\35JQ1IQ8i!#@<%w!$Fu$8xO2S8y!#D?%j!#E>%8=!#H~&!w3'5Jf0!$UA&!sU+`!#@O/5JQ8=!sJ&S8zO2!#@7%8>O2S8{Q7UQ8=Q7VQ8=!#P|~!#P|37WQ7ZQ7[Q!#f7BQ!#f0^m!#ONCF!#dyB5G!$OeEQ!#dk/!#dmF!$O:$!$o{$!$H3+1If!%'@$S8|!#jZ$8|!#dx2!$OZKA!~H%}p!#CP&XO!%#b$!#N;$!#e%Y!s+$!#dv~2O2!#Fn'!{&,{!{N+zO3eQ8Bg0255S8~Q8>g025aQ8u!{>$vO3S90O3S91g026LQ8>Q!}4$!sz'91Q8z!#Gj>VQ8ip!#E~&!#Gom!$GmOL!#Gj@gp!%X<X!#Gj$@!#Gj'!#9c-8lQ!#7K1!#70&!#Ed&wO2S92!#_t&8qQ!#6K$S93!#6N;!#C_BK!#C_0!s+466!#C+%94!#C?395!s956!#CR%96O2O3S97g027kQ8~!$E4+7}O1S98!#C?+!sn$!#CZ+!#Cu-!tD$2O3Q8vO4S99!#CZ/!vI0^Q!#?Q3Q8y!#CT%O4Q8aQ8f!#d6$!vM&!#CZ2!v/+gO1S9:O1S9;!uQ+2S9<!#:L6!#Cj/97O2S9=!#Cj18XO2Q9=!#Cj297!#Cj@9!$9Y'9>!#Cj-!s^$9>O3dQ!#Ceat!#Ce3MO2S9?!s;2eO2S9@Q7{O4S9A!#>o+dO2S9BQ8p!#CJ-!vH$C!tD>p+!,;3$6<O4S9DQ6H!#P101mO2S9E!s\&!#AI-UO2S9F!u;3|O!$5#+S9G!$98Hp+!+{g$!tS%H!|t/!#CD@hO4O1S9I!#CD$wO4Q!#F_7YO2S9J!tC6A!tC+KO!#j2>e!#j2LW!sy+L!su39I!#:k$9M!t~%!#GR/iO2S9!$IA&!#GR-QO2S9O!w-3x!w--O4S9PO4fpQ9<fl!{{&5!#CI-!#CD,~Q92Q90O3Q8y!#CD/8WQ8yQ!&tr$!#\T4Q5JQ9M!#Bn$9Q!$rl$9RO2S9S!#Bv&S9T!#\728x!$+X&lO2S9UO2O2S9VQ!sP9k!sE%W!sE$~Q1>Q9W!#\Q'9WQ9WO3eQ9Vg02:3Q1kQ8x!#:g$!wv0!#3m$!t:%Q8AQ8x!s3%6!#F;&!u[$3S9Xg02;Y!uk'!#;W+XQ9W!#;W>WQ9Ip!#9k&!#;\m!$\KP!#;W@hp!%lrX!#;W$A!#\C79AQ9B!|l'!#;Q09!zc$Y!#;Q%O4Q9CQ!~['!zY>!#;T<K!#;T67Q!#;l;9O1S9Z!#;@-[!#;S4\!s95]!#;f&]!#;f$^g02=7!#X:+!#;^/\!#;^/!sA0[!$Z#0JQ9ZO1S9_!sI&9_O2O3O4S9`!#;y;!v}89S!vr?!#;y2KQ!#;i0a!~l7!#;i0^O2S9b!#;i19<O2Q9b!#;i3^!#;iA`!#;i'c!#;i/^O1Q9c!#;iWWQ6V!#;G$6FQ7uO4S9d!#6k+eO2S9e!v_'LQ8oQ7B!#Wl02O2S9f!s{07xQ6H!#8}$!#}j'8P!#{a+S9g!#}8D!$#N$S9!#Vj/Q55!#8%${O4!x<06>Q7E!#9Y?f!#9YC6S!tA&i!tA16O2S9j!#We&!$#r'7|!$#W-S9kO4fqQ9afm!y&&6!#8p9CQ9YQ1lO3Q9S!#8p+Q87Q9SQ88Q!#ne'!$bN$!s/$!|L%lO2S9m!#97+!$aG%9n!%-t$Q9n!%'t'26f0!%'n-!uG$7;Q1@Q1=g02=cS9o!s1%>LS9pQ1@g02>jS9qf0O1O4O3S9rO2S9sQ1|i2l2bsn10112i00021112l00!s~%g02?jQ5LO1S9tO2S9u!#:Q+v!#:#29RQ9m!wK$9vg02A<S9wQ9QQ1k!#xb$!$12$9R!sR&!uq%!%0'+5JQ56!%/X,9x!#WL%!u{87!tF%f0O2S9y!v--!uL$!uF6!u1+`Q3CQ5T!uW$DQ5MO2Q5T!t62f0!sn@i2m1o!ss$m!u{&9!//&$!sk$8o!t;,jQ3~Q9nQ9uO!uB'9u!sE$e!wz+Q!wu$Q!wp$Q9qQ5M!wl%g02A_!wC$O6!xl-!#9/&xO2S9!%:F'O4f@O6!vy$x!vy$f0!#{h%!+_42!#5p$!wp&8A!w}+6!$R?%9S!#sR+9lO3S9{O3S9|g02C?S9}!{2$9!sA$!#>8$9ng02D_S9~!tq&5Q9|!%;c+DQ9r!v&$lS:0O5S:1!uv&!v,%!s5$Q9n!#>s;XQ55p!#=/&!#>xm!$tEP!#>s@ip!%{]X!#>s$BOQS:!#4i69dQ!#7J-!#:w%z!#G$%O4Q9fQ!#6p&!#4T=Q!$r/;7!#>k;7~!#>/1:3!#>B3:!#R>$rQ:4O2O3S:5g02F?S:6g02FkQ4x!#>/5!sn$!sT$7!sD398!~p$9lO5S:8!#>,<!v419u!v+:S:9!'^E+!$fD09:O1S:!/2%'S:;O2S:<!#8/6S:=!#>6/:5O2S:>!#>62aO2Q:>!#>62:5!#>6@!u\$O4O2S:?!#>6-!s^$:?!#oe$GWS:@!|#$!tb%!to%!}c&zQ9{O3!||+:0!#49%6vQ11g02I:S:AQ1BO2S:BQ1VQ!s4$g02IcS:Cg02JLS:D!wb$>Q:7f0!#<06!s+-73Q7!#Ss%6{Q7|O4S:E!#>r+fO2S:!#R9&!#<]1!%A4H!'[]$:!$Ns$S:H!#8`+O!#n#&!#@3-3O2S:I!tq08KQ6H!#?/$!#|m'8nQ!#zy+:J!#@3D!#~6$S:!#|50:G!tS%uO4!zB06xQ8H!t&%L!#@6;g!#@6,S:M!tG:!$[g%:!#|m0:HO2S:O!#TZ'!uh'8P!#~]&S:!#B`$:QO4O5fr!y7'aQ7<O3fnQ1|O5p+027O!+S:&i!#Dz%:=O2S:Rf0g02K<S:SQ:RO1O;!#76%:2Q!|X$!|-7!#3a<!s58K!#3y>!s%,L!#3k-!#|V,S:UO1!s$AS:V!#4C&V!#3m$WQ62g02LWS:X!#4>6U!$~H;:!#}9,67Q1OQ!$~5$!%]4%:YO4S:Z!#4V%!vA$!$tF%2MIS:[!$[n%9tQ6bO3O1S:\!#4<67!v84d!uO9]O2S:^!#L%5!#4w-_O2S:`!$t=1:!#F97!#5,0WO2S:!#L=2:<O2Q:!#L=3:W!#5,AZ!#5,'!#L=/!s^$:c!su$uQ1!#L:?:EQ!#3O-9u!~Y':IQ:JO4S:dQ1|Q:QO4S:efrf0!{J$!{H$!#Hm3!$lg&!w[/79O3O1!|5&:<Q!$l]':Y!$l],:<Q!$lR5:aQ7=Q:\Q:;Q:]Q:_!$lM%:Y!$`v%:]!$lM':_!$lM%!#J'+jQ!#Ib,!#F]8!#IZ%!s%+O!xQ,f!#Il/rQ!#Dp/rQ!#I],:gO2S:h!#FG8!#IW&MgS:!+DO'`!#799S:jO2S:kO1S:lO2S:!$>c&jS:n!#J#256!#E5&:nQ9wQ55Q3e!#Iz-56!sM&!#Iz/:H!#Ig>8Q9yQ!ur$!uG@Q!uBBk!zU%oO1O2S:p!#J26g02O:g02PQS:qQ!uj%rO1!#JF9!t\;!t&+!#JA&:lQ!#JA-!sF+!#JA&:m!#JA':mQ:m!#JA&!xO6g02Qh!th$!#JH'S:!s6%!#JH,7Q:O!vP$g02TY!s;,G!&f/%:!#AS%g02V9g02WP!xk<!'{}$!&fh%g02XdS:tQ:fQ!%XS$:fg02Z;!se8p+02EO5S:u!&M~$!&gR%!tI%p!$m_$!&gj,!ta+[RQ!tE1!t~/\h!#>y:!sU8^?!sUE!ta+!#@+$g02_T!s\%Q10Q12O1g02`1!so;3!ty8!$:C9!tw<aH!twN!$|l$!s>8L!t,/!+sz&!wx1Q!%]C$:fQ!w`$!wb,!t]'p!%5T$!sn,!se7!#4R-:!%/<+:v!s|3!tl/K!us6p!%28$!s>8G!vK9b_!vzPd7!sUMp!&N:%!ur0p!%4d$!uG6J!t@9eR!t@F!vtDv!vt,w!vt;g02fh!#QV=jO5!tB%!&qP1!s$NS:x!#:00!s%~!s%W:wO1!s$~!s$-S:yQ:r!|H$Of!$Nd$?!vu$Q5W!}#%O2S:z!#q6%!sA%g02h@Q:xQ:yO2Q:zO3eQ3~Q3yQ:f!sO%!s1$g02iXQ:rO1!sG&1>Q!%he$:GQ3pQ:!'mW$1S:{!t,&>Q:OQ:{O3eO<!#[F$:H!#[FBj!#[F/!#=D&!#Pa'jQ9{O3S:|Q9}Q9j!#[32Q!#[-'6Q:|Q:fQ1DQ:g!#[%&}O5S:~!#<{Hi!{q%O2S;0!#[X,~Q;0!#[X>YQ:Gp!#Yl&!#[]m!%P|P!#[X@jp!&X<X!#[X$COQS;1Q:efrQ:`!#FW4!#ZpB7!#Mu3!s/$63O1S;2!{52;!#Zx4;!#Zx&;!#Zx$;5Q:6g02jn!#Zs+!$-\-;!#Zs&;6!sD364!#Zs+;7!#Zs/!#I8$!s2&LQ!#Rq1:NQ:m!#RM'!#R<$O4!+3R+!/dN6!/UB&S;!/UK'S;9O2S;:!#J<6S;;!#Ls/;5O2S;<!#Ls2`O2Q;<!#Ls2;!#ZzA!uc$O4O2S;=!#Ls-!s^$;=O3dQ!#Zu37!#K<&O!#Zu$:fQ:}!#Dh%6vQ!#Z`,Q:CQ!#ZV';6!#ZVC8sQ8r!#ZV$8qQ8P!#Y:-gO2S;!w=-9u!w=$!sI/!u=$?!sx1hQ6H!#XY$!$Kr'9LQ8jQ!$H_$O4S;@!#Y]A!$MX%S;A!#X</4z!#Y]$|O4!#Ok/8`Q8b!t$%B!#Y];h!#Y]-;!$1896y!tG&D!sn057!#t3+!$MU'8nQ8dQ8eO4S;E!uP%O5fs!wq'`!#YW$o!#YW'8!#YW3;;O2S;Ff0Q:SQ;FO1O;!#J3&kQ1>!$ys8Z!&+<%jp!#5Ap!%_?P!#5<@kp!&fWX!#5<$D!$yP-!yB/;BQ!x#2;DQ8o!w^+!wM'fsQ;:!w@$p!&fq$!#UM'!#Mq&!#96$;1!sm&!#3xC!#:U%k!#_O,!#4$&S;GfrQ!#3O6!#^CN7!s8:<!#4^+H!#752!s$3S;I!#7E&I!#6t$JQ62Q!#]u'!#7@/H!#]u;1;!#]u0JQ17Q!#8l$S;K!#^&%;!$PE$;LO4S;M!#7e%!v$$!#YH1:k!#]}&;!-X'&29O2S;O!#7W3KQ!#7E-PO2S;Q!#]H1;R!#7V6!#7S0JO2S;S!#7S1;:O2Q;S!#7S3J!#7SAM!#7S'T!#7S/JO1Q;T!#]H;!ztD!yg&o!#3\,!z|,f0!z{8!#]J9:k!#]J0;:!#]J+;LO!#]J+;:!#]J6;RQ7=Q;NQ;9Q29Q;P!#]J%;L!#]?%29!#]J';P!#]J%;NQ4wQ!%Jg'!tZ,o!x\&!%Jl0!sF+!#C|>mO!%@k&!se&!#5U7]Q!&%N$mp+02!s8$kp!#5df!%K2P!#5U@np!&u=X!#5U$G!%0#G|Q6z!#=N%IQ9i!#='-jO2S;U!sU1<Q7F!#:y%VQ9uQ7|!#=_07O2S;W!#5M0KQ6HQ8n!#e2$!zx+!#o:'!#p;C!#ro%S;X!#<;0d!$+;$L!tN/iO2S;Y!sh3!sE+[!$CJ&;ZQ77Q8!$DK@kO!$1pB7@!su&[!sk1!zW8n!~_%\O2!#AW$!#sD':N!#sD+!}p$vQ!%J#&;OQ!#4k2fr!~2&;!#:/-i2n2K!&[O$n!%J$'!|>Hl!|>-S;]!%<Q$!$~6::[Q!%I[2!s{8oO4S;^!#AZ$_f0O2O1S;`!%I]=!t#/!vA$1G!s[%a!%Ib-;_!tY1TO1S;b!%I`052Q;^Q7XO2S;cg02kZQ;^O1S;d!t;2;c!t3+!%?_$g02m=S;f!sL052!uY930O4!#JD8!s%~!s%a8!00tW!s$cS;g!x=&S;hO1S;i!%CL'!%D,$!w$<1O4Q!sc-!%'f$!%'c%!sd%;h!%'z$;k!wz,;jO1S;l!y'&!%+#$2mXQ;hO1f0O4Q;kQ85Q86!yB%!tI92!tI&S;m!%B}&;n!08O'Q!s<$O3S;oO1g02n9!#9X5b!$c<@3O4O1S;p!t<$!ud$!yk$!|K$p!#8K&!#:<Y!$KiP!#9{?33p!&%ZXO@S;qp+02LOQS;r!#:%D8kQ8j!#:%%aQ;!%qj-2oO2S;s!#6|3t!#6|%tQ9uQ:N!#:%0<O2S;u!#7^8!#Qb%S;vQ6HQ;Z!s^/8O2S;w!#99;_!#99'x!s;+1`O2S;yQ8h!#:oG8d!sh&z!#9+/;pO2S;{O2Q;V!t_/nO2S;|!us4!#=M$S;}Q8]Q;A!#:h>!,;L$wO2S;~O2S<0!#:n:8!#=s%<1!#:nD33O4S<2O2S<3O2Q;DO4Q!#Tr1!vV/^!vV'<4!#So+O4O4S<5f{Q;Ofw!#:v%@!#Y8,<6g02oQS<7!0<6~!0<6_!+x9:!$a]M!#Ba%S<8Q8!&#+$Q6E!vb530O2S<9!sR&:!y:-3B!x@3!s\-4O2S<;!s\&<Q9u!wd6l!wd+=!y_$7A!tx:}!sM&>Q!&%?-;|!s=&?O4Q6B!tY<!yD$!#Aj%<A!#D>+6<Q6x!s=&B!|RH6{!vF%!ze-!#6n@!'\n$<CO2S<D!vL,<Q;s!tG&E!vo/AO2S<!%h,;33O2S<!%h,%<HQ!#Fq+<Q77!s=&I!}I@!/&m'<JO2S<K!$b^B35O2S<L!ul4!}S:FO4!#F5-!xY-!&$A'<MO4Q6!}h<31O2S<!$Rl%<O!#F,+6<Q8M!s=&!#Wc%!'Z4$OQ;Op!'h[$!~#$!'\/,Q!+6h$AQ<K!zm$!w%$!/i^%<DQ!/4n4!uh$!z|$p!#9{%!#;lB!,_t/;Of0Q!06X62:!s+$!+gh03C!t^$p+03@p+03?p+03!uz$!wq$<p+03Ep+03Dp+03;p+03:f!+F>'2kQ!'e~&fBQ<!/WZ+p+036!#|/,p+037!s628!s629O!+Lx?BQ<C!#=F@Fp!#Q}X!'_A%2_!07-~!07-h!s-$Bp+02@Q<7Q1!#8^~!#8^~!#8^<D!|m&QQ7D!~P-p!&kD$S<RQ<EO4Q!#4O'<H!#7}8k!~J+S!#7}$!%C6:K!sM&TQ6HQ!~w%T!t&'OQ!$_M+<Q6>!sQ&U!#7NHF!#7NQ!/@d$<VO2S<WO2Q<?!#7=-@O2S<X!th'!$u{,6O2S<Y!tF-!#li%<Z!#7+?!/Bc'<[O2S<\!#7+1<<!#6iEEO4S<]O2O2Q<=O4Q6!$k&&<:!$be+6<Q7C!ta&^!#63-N!#63%!'k<%2R!#636\p!#4N'!#63&W!#639!#6-K!y6$!#636!tT2!#66>Bp!#61>;p!#61&Cp+03:p+039!t+$!#69'!/<C+!tD%<[!#5d/!'we1!#6LH!'x,>2RQ<!/<U@3Ep!#a9X!#6?&^!uX%!#6B~!#6Bcp+02<!#6:~!#6:R!#61c9O!|k&_Q9N!#611AO2S<`!#3P$!#3C-!#61-;U!sf&a!#6#$4!t59!sz'1aO2S<b!sZ&cQ6H!~Z&L!~Z,!%&}+<Q9J!sQ&d!#64G9@!#64QD!#64$eO2S<fO2!#7i$!#64'?O2S<g!th'O!v8,5O2S<h!uU6]O2S<i!u&&j!#6A?A!#6A'kO2S<l!#6A2H!#6AED!#F+%<SO4Q6!#J4&<EQ9!#Lu,9!#QS&m!#6>-M!#6>%I!#4h%Q!#6>2p+02MQ<lp!#4Y'!#6A&f!#6A9!#6<Kp+02j!#6A:Q!#6AHAp!#6<>:p!#6<&Bp!#6<%38!t+$!#6A'i!#56/QQ<k!#5i/!+/81!#6QH!#6A?QQ<e!#6A@Dp!#pOX!#6A&]!uX%!#6A~!#6A[p+028!#69~!#69I!#60Z;vQ8q!#5w1@O2S<n!#3;$!#3--!#5w/Y!}4&o!~l$6X!#4h8;!$-x%<pQ6H!~-&]!~-,!%V5+<!#`|&S<q!#5jG8]!#5jQ!/gT$<rO2S<s!#B{&!#5j'>O2S<!vK'<:!#]Q,<Q8`!th&u!#5P?!/i@'<vO2S<w!#5P2A!#5PEC!#5P&aO4Q6Z!sa'?Q8cQ;z!#5?-L!#5?%H!#3f%P!#5?6LQ<wp!#3W-2H!#5B$s!#5B9!#hIP!#5B:P!#5BH@p!#5=>9p!#Up'p!#5=%37!t+$!#5B'h!#47/PQ<v!#4j/!+=d1!#5RH!#5B?PQ<r!#5B@Cp!$5LX!#5B&\!uX%!#5B~!#5BSp+024!#5:~!#5:@!#51[X!#aM0p!+3A$S<x!~Z%!~M/!#S57h!#S5'y!#5;$!#cP0<IQ6H!}`&?!}`-GQ!#^F&!#4q8<>!#4cL!+KB$<zO2S<{!#AH&!#4c'=O2S<!t1'<EQ:IQ<B!#4R?!+I;&S<}O2S<~!#4R2O!#4REBO4S=0!#4U$o!#hj-<MQ8IQ<8!#4U-K!#4U%G!~y&O!#4U6KQ<~p!~j/!$<l$Cf>Q<{!#4X9!#uvP!#4X:O!#4XH?p!#4S>8p!#ae/7p+036!t+$!#4X'g!#3M/OQ<}!#4$/2!#481!#4hG!#4X?OQ<!-:m@3Bp!$ByX!#4X&!uN$O!#4X~!#4XLp+020!#4P~!#4P7!#`gd!%@A$S=1!#^W0p!+Bb$S=!~O&!~B/!#Bc/>!sf&!&cg$!#`2'!sS&ZQ6H!}Y&!#\r'MQ7vQ!#\a&!#4N9T!~c08}O2S=4!#?{&!#4''<O2S=5!sZ'?Q9fQ!#a;$!#4';!+\_&S=6O2S=7!#4'2:!#4'EA!#AW&yO4Q<R!sa'=Q7DQ<Q!#4$-J!#4$%!+Un%2N!#4$6JQ=!}e$!~:+!$Ii$!|&$>Q=4!#4'9!$&vP!#4':N!#4'H>p!#3~>!u5$!#_Z+!#p8'2N!#4''f!~x0NQ=6!#3S/!+a%1!#4;H!#4'?NQ8!->v@3Ap!$OyX!#4'&Z!uX%!#4'~!#4'CQ<3!#3y~!#3y-!#^Nd!'%U%=8!#\;0p!+j6$S=9!~<%!~/0!#3p,:!#Yc%=:!#3p$L!}p1jQ6H!}I%!#ZL+=Q9EQ!#Z;&!#3p9c!#A@L!0I6$=;O2S=<!#?a&!#4;'!s=$=!s}'MQ9CQ!#_B$!#4;;!+l|&S=>O2S=?!#4;2E!#4;E@O4O2S=@O2Q=3O4Q<`!sd'SQ9NQ<_!#4>-I!#4>%E!~\&M!#4>6IQ=!}}$!~M+!$e?$!|=$=Q=<Q1lQ=@!#4?3!$82Q!#4?:M!#4?H=p!#4:>6p!#]X/!#39$!t+$!#4?'e!#34/MQ=>!#3g/!+qJ1!#4OH!#4??MQ=!,st@3@p!$kPX!#4?&Y!uX%!#4?~!#4?;Q9t!#47~!#NA^A!#ZF';u!}i%!}\0!#3h,9e!#3h%!$9q$!#[l'!sS&uQ6H!|s%!#Xd+S!#Xd-!#3h9p!#3hL?!#3h$BO2S=C!#?I&!#3h':O2S=!%Y&&<=Q8aQ!#]@$!#3h;<!#3h'EO2S=F!#3h2?!#3hE?!#3h$GO2Q=:O4Q<n!sd'aQ8qQ;v!#3h-H!#3h%D!~,&L!#3h6HQ=Fp!}v/!%N[$!{f$<Q=CQ1lQ=GQ9t!#3i2!$DpP!#3i:L!#3iH<p!#3d>!~T$!#\#+!#{&'2L!#3i'!+~G/2LQ=E!#39-2!,-Z1!#3yH!#3i?LQ=!'G}@3?p!%TmX!#3i&X!t5$!#3i~!#3i4p+01d!#3cx!#3ZZ:K!$>u&!#@Q+;O2S=!#?h%!}[/!#3g/!'C/%=!$<7$!$:H1<BQ6H!|r%!#Wv+a!#Wv-!#3g9I!#3gL!,2z$=JO2S=K!#>r&!#3g'9O2S=!#x~'S!#\6+!#3g;!,0s&S=MO2S=N!#3g2M!#3gE>!#3g$OO2Q=AO4Q<x!sd'oQ6{Q;X!#3g-G!#3g%C!~'&K!#3g6GQ=Np!$'f/Cp!',a&;Q=KQ1lQ=OQ9tp+01o!#3j0!$QWP!#3j:K!#3jH;p!#3e>4p!#[9/!#xS'2K!#3j'c!~_0KQ=M!#3j/!,;V1!#3zH!#3j?KQ=!&oc@!#lR$!%yNU!#3j&W!t5$!#3j~!#3j+p+01`!#3bo!#3YZ9h!$:Q&!#3Y+:O2S=P!}Z%!}M/!#3Y-8!&pM%=Q!#3Y$!%{T0<UQ6H!|d&!#WO'o!#WO-!#3Y9Z!#3YL=!#3Y$RO2S=S!#>c&!#3Y'8O2S=!$<g'a!#[A+!#3Y;!,Co&S=UO2S=V!#3Y2=!#3YE=!#3Y$WO2Q=IO4Q=!sj'<yQ6FQ=1!#3Y-F!#3Y%!,=&%2J!#3Y6FQ=Vp!$$~/!#Z?$!wn$Q=SQ1lQ=W!#3Y%np+01j!#3\-!$^0P!#3\:J!#3\H:p!#3W>3p!#Zj/!#vm'2J!#3\'!,HV/2JQ=U!#3L/!,HD1!#3lH!#3\?JQ=!0`}@!#kY$!&B]U!#3\&V!t5$!#3\~!,E4$\!#3Tf!#3K[HQ!$7h%!#3K+9O2S=X!}L%!}?/9uQ<!{m$!#X~+!sB&dQ6H!|E%!#VK+y!#VK-!#3:9j!#3:L<!#3:$YO2S=Z!#>6&!#3:'7O2S=[!s}'o!#Zc+!#3:;!,S=&S=\O2S=]!#3:2S!#3:E<!#3:$^O2Q=QO4Q=9!sd&=3Q9@Q=!#sZ/E!#3:%A!}P&I!#3:6EQ=]!}A0!#Y;%!w]$Q=ZQ1lQ=^!#3:%mp!,&+&e!#3=+!$}XP!#3=:I!#3=H9p!#38>2p!#Yh/!#uR+I!#3='!,X#/2IQ=\!~u0!,Wm1!#3MH!#3=?IQ=!0S\@!#jn$!&NoT!,WM&!$m3$!19?yp+01X!#35]!#3+Z8h!$5&&Q;w!}1%!||0uQ;t!~w%Z!|T1q!~w$Q!#UZ-=3!#UZ-!~w:u!~wM;!~w%_O2S=`!#=T&!~w+6O2S=!$6n&<y!#Yr+!~w<8!~w+bO2S=c!~w3a!~wF;!~w%dO2Q<1!#\5$!us&:!$ng+!~w'D!~w&@!}2&H!~w7DQ=c!|{0!#XJ%p+028Q=`!~w$d!~w&lp!,5x&dp+01`!~z'!$^PP!~z;H!~zI8p!~u?!#?\+9p!#tI/!,c{'2`!}o0HQ=b!~J0!,ly1!#32H!~z@HQ=!,iV@!#iR$!~uQp+02U!~z'T!t5$!~zqp+01T!~rU!~i\K!$lK&Q;W!#GQ%!|n-9uQ;}!~i%E!|F1PQ6H!{t%!#T\'=:!#T\-!~i:B!~iM!,p5$=eO2S=f!#='&<!#Lu&=3!#Xg+!~\<!,my&S=gO2S=h!~\3o!~\F!%@3$=iO2Q;tO4Q=!$s'&=AQ6}Q:K!~\/CQ;Of~!|i&G!~Y7CQ=h!|Z0!#W<%p+027Q=f!~Y$i!~Y&kp!,AN&cp!,Rs&[!~\%!$ZmP!~\;G!~\I7p!$nzB!#M-,!#rf+G!~\+_!}Q0GQ=!01S/2!,xg1!~lI!~\@GQ=!$O8A:p!~WTp+02T!~\'S!t5$!~\ip+01P!~TL!~K[7x!$gj&Q<Y!|]59uQ;x!|]$!#V%'!|5&^Q6H!{c&2!{c-!#SN+!~K:U!~KM9!~K%jO2S=k!#<W&<;!t<':!#WY+!~K<!-#i&S=lO2S=m!~K3y!~KF9!~K%nO2Q;}O4Q=P!tP'IQ6KQ9h!~K/BQ;Of}!|X&F!~K7BQ=m!|I0!#V-%p+026Q=k!~K$n!~K&jp!,Ln&bp!+3L'p!,ro%!$VzQ!~N;F!~NI6p!$k=B!#LB,!#qK+!-+Y'2!-+Y/2FQ=!0'j/2!-+G1!~^I!~N@FQ=j!~NA9p!~ITp+02!-+#&!%7~$!1nJap+01L!~FC!#US[DQ!$cf%Q<h!|O59uQ<!}c%!#U+'!|#&m!~=$}!#RQ/I!#RQ-!~=:d!~=M8!~=%oO2S=p!#<8&<!$wa&=A!#V\+!~=<!-7$&S=qO2S=r!~=2=3!~=F8!~=%sO2Q;xO4Q=!$[9&=QQ<bQ9H!~=/AQ;Of|!|G&E!~=7AQ=r!|80!#U1%p+025Q=p!~=$s!~=&!#U1$p!,`9&]p!,u<&!z&$!$SuS1Q!~@9E!~@I5p!$g<B!#Kc,!#oy+!-;s'2!-;s/2EQ=q!}h0!-;a1!~PI!~@@EQ=!0-<@!#?d$!~;Qp+02!-;A&!%C;$!2%}Yp+01H!~8:!#Hk[b!$`E&Q;?!|A6uQ;!+/h$!#T<'!s+%;z!~/$x!#Qa/Q!#Qa-!~/:q!~/M7!~/%tO2S=u!#;t&<!'|9&=I!#Ul+!~/<4!~/+vO2S=!$bJ2=!$GqF7!~/%xO2Q<4!#Wv$!uB&1Q!%ET,!~/%@Q;Of{!|6&D!~/7@Q=w!|#0!#TA%p+024Q=u!~/$x!~/&!#TA,p!,}F&Xp!,P=%!$QLT!,Yo%!~27D!~2I4p!$d+B!#K<,!#nO+D!~2+\!}#0DQ=!$bj/2!-VB1!~BI!~2@DQ=t!~2A7p!~,Tp+02Q!~2'P!t5$!~2Qp+01D!~&1!}y\H!%CL&Q:I!|359uQ;V!}y%x!}A18Q6H!{9%!#P~'<1!#P~-!}y:P!}yM!-Xc$=yO2S=z!#;X&<!&},&=Q!#T|+!}y<!-VO&S={O2S=|!}y3!$mEF6!}y%}O2!%R@$!%Dg';t!%bo+O4O4f~Q;Ofz!{z&C!}v7?Q=|!{k0!#S^%p+023Q=z!}v$}!}v&!#S^2p!-?J&!y]$!$O?S!-Sw$!,zS$!}y5C!}yI3p!$aMB!#Jj,!#m3+C!}y+[!|n0CQ={!}I0!-Wa1!~1I!}y@CQ=y!}yA6p!}tTp+02P!}y'O!t5$!}yIp+01!%A8$!#S'[E!%=f&Q9f!{z59uQ;!%<-$=!#Pm1QQ6H!{$%!#PC';t!#PC-!}h:^!}hM5!}h%~O2S>0!#;9&<!#I&&<1!#TA+!}h<2!}h'>1O2S>!%l52=I!}hF5!}h$>3!%Z5&!%?K';}Q6\Q7x!}h+}Q;Ofy!{i&B!}h7>Q>!#:P1!#R{$p+022Q>0Q1lQ>3!}h&!#R{:1!yL$!$LhS!+_J3!}k3!%MAI2p!$_5B!#J@,!#k|+!%MD+!-l\/2BQ>!};1e!}K2!}{H!}k@BQ=~!}kA!so$!}fQp+02!-l&&!%cx$!%MMAf{!}`$!#RERK!%91&Q9C!{i59uQ;D!}W%9!|w1_!}W$V!#O]-;}!#O]-!}W:m!}WM4!}W$>!|,$5!#:o'!%e|&;t!#S[+!}W<!-h`&S>6O2S>!$h/2=Q!}WF4!}W%8O2!%fG$!%:n';xQ<iQ9D!}W+|Q;Ofx!{U&A!}W7=Q>7!{F1!#R=$p+021Q>5!}W$8!}W&!#R=:1!y8$!$JVS!-i+$Ip!/Ea&AOO!u$%0!u$5!}W?1p!$\MB!#Ih,!#jw+!-mY'2!-mY/2AQ>!$hL/2!-mG1!}gI!}W@AQ>!,~a@!#>@$!}RQp+02!-m#&!&%b$A!}W9fwQ5b!}F&<6!xz,<Q<!#5=1!#M0$p+020Q;{Q1lQ<!#7S&!#M0:1!t[$!$CfS!-1F%p!,vN'OO!%jB<>9!x}2w!x}/0p!$UaB!#Do,!#eN+@O<S>:!y$&X!wu0@Q;!0#C/2!/3M1!y8I!y$3S>;!t43pQ;qO4S><p!&-h&@O1O2S>=O2S>>O2S>?O2S>@O2S>A!&2|%EQ>9O2Q5bQ2:Q>Ag02ok!s4$!v6%>@f!s5$>:Q>?fGQ5!wb$XQ>>fc!s>$;Q>=f_!s1$!tF0fFfZ!#3P&!s$O!%xe3Q!%xB~!%xBK!%wB%Q<6ORe!,NT%n!&T?$!s2-n!s>1012!&:S&;]!+'g@;`!+'g=;a!+'g-!&'[-;b!+'g0;cQ!&'>,;!+'g%!&'%';i!+'a%!s4%j!%~3,!s:'h!+C<$>B!s7'l!&#,,g030G!%~X+>BQ7mQ7nQ;nQ;oQ!+An'!%z]$!%tV$Q!}:7O3p+02Eg030iQ<2!ud$!'gM~!'gM354Q<]!&$@$>!,qH&<]O!,NM&!&%|$!,[;'!#<67G!&%%%O!'dq/S>D!'hF558Q4Vf8!+OQ$>E!+OQ~!+OQ2g032G!z+$_O2!+O[/Q7`O7S>!'hx+>F!,QtC>!sq$1!'g~$af0O2Q!+Mw&!s8%!3AT$f1!3<J%!'g~-S>Hf0!vk:L!#9n$]O!,A+-!'g4$!'gF$!'gjR!,ADr!z[~!z[4>CQ!y\=Q!yU%!,8JB!+Uk]!+?u&!,Y%F!+UU'!,90>!'nD'GO2Q4]!,981!xT~!xTSO5O1!z@&!#8&Gn0112j01!&Ha$f0O1!sJ-jOBQ:lg032jQ:j!+GY~!+GYPQ>GQ!}@$=0p+02S!}%0!+A0~!+A0MO6OBi2o3sf!ya%o!#9O%:2Q!'0j/Q6mQ:^Q!'/H2!'NX73eOBOB!su%!s-;!s+$!+BPA!xc:!sJ%jOBi2p3Kh!'tr$pi2q2K!vy%qi2r2H!,xO$ri2s2Hb!s2$si2t2RD!s2$!,yx$ti2u2S!,e<$ui2v3_H!,i3$vi2w3_H!+A/$w!+AQ$!+AO'1012!u{&!sF$_i2x2_!+H4$x!sREy4Hac!3?1$y!sT+1!sT3i2z1!xb%zi2{3Hp!+Z7${i2|3Hhd!s3$|!t;E}2FR!s2$}!sR'1!sR<~2HB!s2$~!te=!sR&302HIpB0130!sRE13H!3Aq$31!sSCfl!&q5$!s2$!sRBp+01H!sU51!sU;B012!t|8!',W$!sL-1!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLCi325HdirrpB0132i334Hdi!s4%3i344Hsz!s4%4i353Hsz!s3$5i365Hself!s5$6i373HA1!s3$7i383HA!t/$38!t5$Ci392Pm!s8$9i3:4pad!sS%:i3;4pad!sT%;i3<3rst!s3$<i3=4pa!s4&=i3>3eo!t>%>i3?3how!s3$?i3@4skip!s4$@i3A5star!s]%Ai3B4out!sC%Bi3C3in!s3%Ci3D3nx!sN%Di3E3Bud!s3$Ei3F3s1!tp%Fi3G3s1!to%Gi3H2s9!s2$Hi3I2s!uW$3Ii3J2s7!s2$Ji3K2s6!s2$Ki3L2s5!s2$Li3M2s4!s2$Mi3N2s3!s2$Ni3O3s2v!s3$Oi3P3s2o!s3$Pi3Q3s!']D$3Qi3R3s0!s3%Ri3S3ra!s3%Si3T2!vE&Ti3U2Σ!s2$Ui3V3Σ!u0%VpB012fi3W1s!s7$Wi3X1!#6Q$Xi3Y2l!ss%Yi3Z2!vM&Zi3[2g!s2%[i3\2s!s2%\i3]1O!s1$]i3^2O!t1%^i3_1g!s1$_o").
Qed.

(** From deflateEnd's return (0x8b0c4): out's check passes; a0 := out; jal free. *)
Lemma gwA_aD : forall (g : G) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells asegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x8bc4c (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt asegs (gw_atX 0x8bc68 0x58868 (fun a0 _ _ => a0 = wz outp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x8bc4c _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms HK
                ltac:(unfold head_cells; rewrite gz_head_size; change (Z.of_nat 136) with 136; lia)
                Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 56). hb (addr (g_self g) + 56).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0e0 (free(out)'s return, or a direct handle): in's check passes; a0 := in; jal free. *)
Lemma gwA_pO : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  gw_atP 0x8bc68 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
    s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt asegs (gw_atX 0x8bc84 0x58868 (fun a0 _ _ => a0 = wz inp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself
         (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
          HB & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 48). hb (addr (g_self g) + 48).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0fc (the buffers gone): a0 := the state block, a1 := 0, a2 := 0; gz_error(state, Z_OK, NULL).  What the
    gz layer owns is reordered for gz_error's statement (the message, then the path). *)
Lemma gwA_wE : forall (g : G) (O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) (Pa0 : word -> Prop) ms,
  gw_atP 0x8bc84 Pa0 (wz 2147450880) s2v (addr (g_self g)) O0
    ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) sp gp tp lo c s m Σ0 Σ st
    rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt asegs (gw_atX 0x8bc94 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
               (wz 2147450880) s2v (addr (g_self g)) O0
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
               sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using Hlaws client.
  intros g O0 sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm Pa0 ms
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof (gwI_perm sp tp lo c s m Σ0 O0 _ ((g_self g, GZ_STATE_SIZE) :: msg_allocs g
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) Σ st m1 HI
                (perm_skip _ (Permutation_cons_append (msg_allocs g) _))) as HI'.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  pose proof (keep_intro _ HI') as KI. clear HI HI'.
  do 4 zstep.
  unfold keep in Khd, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; [reflexivity| split; reflexivity]|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** What deflateEnd's call needs of a compressing handle with buffers (PGzclose_rA's [gc_iend_pre], for the
    deflate state). *)
Lemma gw_dend_pre : forall (g : G) (pi po : ptr) (d : DS),
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  owned (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) ++ dblocks d
  /\ disj_all ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
               :: fp_of addr (dblocks d))
       [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
        (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
  /\ owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       [(addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)]
  /\ Forall (fun iv => addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= addr (g_self g) + GZ_OFF_STRM)
       (fp_of addr (dblocks d))
  /\ Forall (fun iv => 0 < fst iv) (fp_of addr (dblocks d))
  /\ (forall sp', kx_off addr (((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                                :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), zlen (snd (g_path g)) + 1)
                                :: msg_allocs g) ++ dblocks d) sp'
                    [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
                     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))])
  /\ (forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (owned (Some g)))).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g pi po d Ez Ein Eout Hsz Hdisj Hrng.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  assert (Hdb : forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                   (fp_of addr (gz_owned dblocks iblocks g))).
  { exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Dpath : Forall (fun jv => addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) <= fst jv
                                    \/ snd jv <= addr (fst (g_path g))) (fp_of addr (dblocks d))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply gw_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  split.
  { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  split.
  { pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply gw_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply gw_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  split.
  { apply Forall_cons; [| apply Forall_nil]. exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE).
    split; [cbn [fp_of map fst snd]; left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  split.
  { rewrite Forall_forall. intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj.
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia. }
  split.
  { pose proof Hrng as R. rewrite Forall_forall in R |- *. intros jv Hj.
    assert (Hj' : In jv (gz_fp addr dblocks iblocks g)).
    { change (In jv ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (Hdb _ Hj). }
    exact (proj1 (R _ Hj')). }
  split.
  { intros sp'. unfold kx_off. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; left;
      (apply Forall_cons; [| apply Forall_nil]).
    - exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [cbn [fp_of map app fst snd]; left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)).
      split; [cbn [fp_of map app fst snd]; right; right; right; left; reflexivity|]. cbn [fst snd]. lia. }
  intros iv Hiv. right. exact (Hdb iv Hiv).
Qed.

(** From free(in)'s entry (what the gz layer owns: the state block, in, the path and the message) to gzclose_w's
    post: free(in), then the tail. *)
Lemma gw_freeinA : forall (g : G) (pi : ptr) (n : Z) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkA.pin PMc mo0)
    (gw_atX 0x8bc84 0x58868 (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: (pi, n) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA asegs node nstep obsF (gfree gops (Some pi)) st
    (fun _ s' cf' => implMA asegs node nstep obsF (gw_tail g rv) s'
                       (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf') cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi n f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI ltac:(left; reflexivity)) as (_ & _ & HAst1 & _).
  (* free(in) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) pi n)
    as HFi.
  rewrite Hcpc_f in HFi.
  eapply implMA_callAu0.
  17: exact HAe.
  { exact HFi. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_i|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta.
  (* to gz_error's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x8bc94 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr asegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply gwA_wE.
    eapply (gw_RtoP 0x8bc84 _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x8bc84 _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02
                Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_tailA g f file rv CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 c s m lo nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp
           Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From deflateEnd's entry (a compressing handle with buffers) to gzclose_w's post: deflateEnd, free(out), then
    free(in) and the tail. *)
Lemma gw_dendA : forall (g : G) (pi po : ptr) (d : DS) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt start skip how eof past rst ni no ti to ao : Z)
    (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  ASTA RT Σ (WalkA.pin PMc mo0)
    (gw_atX 0x8bc4c 0x8c630 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells asegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d)) cf ->
  implMA asegs node nstep obsF (gbind gops (gd_end gops d) (fun _ => gret gops tt)) st
    (fun _ x1 y1 => implMA asegs node nstep obsF (gfree gops (Some po)) x1
       (fun _ x2 y2 => implMA asegs node nstep obsF (gfree gops (Some pi)) x2
          (fun _ x3 y3 => implMA asegs node nstep obsF (gw_tail g rv) x3
                            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) y3) y2)
       y1) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi po d f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt start
         skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall
         Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8 HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (gw_dend_pre g pi po d Ez Ein Eout Hsz Hdisj Hrng) as (EO & HKx & HOS & HSEP & HIP & HKO & Hdb).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & (Hpcs & ZS1 & ZR1)).
  pose proof (gwI_eqO _ _ _ _ _ _ _ _ _ _ _ _ _ EO HI) as HI'.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _).
  (* deflateEnd(&state->strm) *)
  rewrite (gbind_mbind _ _ (gd_end gops d)).
  pose proof (HDEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                     :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                (addr (g_self g) + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to d (gz_live g) p1 p2 _ HKx HOS HSEP
                ltac:(unfold GZ_OFF_STRM; lia) ltac:(unfold GZ_OFF_STRM; clear - HA8; Z.div_mod_to_equations; lia) HIP)
    as DC.
  rewrite Hcpc_d in DC.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact DC. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI' Htp). }
  { split; [exact ZS1|]. split; [exact ZR1|]. split; [reflexivity| exact (HKO _)]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros rc st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  apply implMA_gret. cbv beta.
  (* to free(out)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x8bc68 0x58868 (fun a0 _ _ => a0 = wz (addr po)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr asegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply (gwA_aD g (owned f) _ _ (addr (g_self g) + GZ_OFF_STRM)).
    9: exact (gw_after 0x8bc4c _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ rc ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI' FR Hfr2 Hsp02 Hlk2 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_OFF_STRM. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  destruct Hat3 as (m3 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & Hcs3).
  pose proof HI3 as (_ & _ & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI3 ltac:(left; reflexivity)) as (_ & _ & HAst3 & _).
  (* free(out) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) po (zlen (b_data (g_out g)))) as HFo.
  rewrite Hcpc_f in HFo.
  eapply implMA_callAu0.
  17: exact HT3.
  { exact HFo. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_o|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 Hvs)) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros u st4 cf4 (Σ4 & HT4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
  cbv beta.
  (* to free(in)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_atX 0x8bc84 0x58868 (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ4
               /\ (length (rt_live RT Σ4) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr asegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HT4)).
  { intros ms [Hpost Haft].
    eapply (gwA_pO g (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi)
              (addr po) start skip how eof past rst pad0 pad1 _ ms HA0 HA1 ltac:(left; reflexivity)).
    eapply (gw_RtoP 0x8bc68 _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m3 Σ0 Σ4 st4 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x8bc68 _ _ _ _ _ _ [] _ sp gp tp lo c s st2 st4 m m3 Σ0 Σ2 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr4 Hsp04
                Hlk4 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec3) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m2 Hk2. eapply (gw_path_keeps m3 m2 _ _ _ Hcs3 _ Hk2). Unshelve. right. right. left. reflexivity.
    - split; lia. }
  intros ms5 c5 Hat5 HT5.
  exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ4 st4 (fun _ => True) (cfg_model cf4) c5 ra sp gp
           tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt (addr pi) (addr po) start skip how eof past rst pad0
           pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs4 (eq_trans Hvs2 Hvs)) Hfk
           Hcr Hlvr mat_stable_true fdfs_only_true
           ltac:(eapply asta_mono; [exact HT5|]; intros x <-; exact Hat5)).
Qed.

(** From the test on size at 0x8b098 (the handle [g] after gz_comp, the result so far [rv] in s2) to gzclose_w's
    post: the buffers, then the tail. *)
Lemma gw_restA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> g_mode g = GZ_WRITE -> msg_ok g -> fresh_ok g ->
  in_int rv ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkA.pin PMc mo0)
    (gw_atP 0x8bc20 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells asegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to)) cf ->
  implMA asegs node nstep obsF (gbind gops (gw_bufs g) (fun _ => gw_tail g rv)) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start
         skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmode Hmok Hfresh Hrv Hfields Hdisj Hrng HA8
         Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd HA.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
                  (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1))
                ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (R _ Hin) as R'. cbn [fst snd] in R'. unfold zlen in R'. lia. }
  pose proof Hfields as (Fin & Fout & _).
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  - (* no buffers: gz_error at once *)
    destruct (proj1 Hfresh Hsz0) as [_ Ezn].
    assert (EO : owned (Some g)
                 = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
    { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ezn.
      replace (0 =? 0) with true by reflexivity. cbn [app]. rewrite app_nil_r. reflexivity. }
    unfold gw_bufs. rewrite Hsz0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
    apply implMA_gbind. apply implMA_gret. cbv beta.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
             (gw_atX 0x8bc94 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
                (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
                ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
                sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
                (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g))))
             cf Hms HA).
    { intros ms Hat.
      eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt inp
                                outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
      intros ms1 H1.
      eapply evt_cut; [exact (gwA_wZ g _ _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _
                                ms1 Hsz0 H1)|].
      intros ms2 H2.
      eapply gwA_wE.
      eapply gw_atP_conv; [exact EO| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_tailA g f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp
             outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil
             Hvs Hfk Hcr Hlvr Hms Hfd).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - destruct (Fin Hsz) as (pi & Ein & Einp). subst inp.
    destruct (Z.eq_dec (g_direct g) 0) as [Hdir0|Hdir].
    + (* compressing: deflateEnd, free(out), free(in) *)
      destruct (Fout (conj Hsz (or_intror Hdir0))) as (po & Eout & Eoutp). subst outp.
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      rewrite Hdir0. replace (0 =? 0) with true by reflexivity. cbv iota.
      destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
      * (* no deflate state: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
      * apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. rewrite Ein, Eout.
        apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
                 (gw_atX 0x8bc4c 0x8c630 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
                    (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                    s9 s10 s11
                    (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                     /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                    (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
                    (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g))
                               /\ rw_cells asegs m1 (addr (g_self g) + GZ_OFF_STRM)
                                    (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                               /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d))
                 cf Hms HA).
        { intros ms Hat.
          eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                    (addr pi) (addr po) start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
          intros ms1 H1.
          eapply (gwA_wD g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9
                    s10 s11 _ nxt (addr pi)
                    (addr po) start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1 ltac:(left; reflexivity) Hsz ltac:(lia)
                    Hdir0).
          eapply gw_atP_conv; [reflexivity| exact (fun H => H)| | exact H1].
          intros m1 (Hc1 & Hz1 & Hq1). unfold gz_zstate in Hq1. rewrite Ez in Hq1. destruct Hq1 as (Hq1 & _ & _).
          exact (conj Hc1 (conj Hz1 Hq1)). }
        intros ms3 c3 Hat3 HT3.
        exact (gw_dendA g pi po d f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
                 m lo nxt start skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0
                 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8
                 ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
      * (* an inflate state on a write handle: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
    + (* direct: free(in) only *)
      destruct (proj2 Hfresh Hdir) as [Eout0 Ezn].
      assert (EO1 : owned (Some g)
                    = (g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                      :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
      { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ezn, Ein, Eout0.
        replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
        destruct (g_msg g) as [[p bs]|]; cbn [app]; rewrite ?app_nil_r; reflexivity. }
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      replace (g_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hdir). cbv iota.
      apply implMA_gbind. apply implMA_gbind. apply implMA_gret. cbv beta. rewrite Ein.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
               (gw_atX 0x8bc84 0x58868 (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
                  (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                   /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                  (head_cells addr g nxt (addr pi) outp start skip how eof past rst pad0 pad1)
                  (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g))))
               cf Hms HA).
      { intros ms Hat.
        eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
        intros ms1 H1.
        eapply evt_cut; [exact (gwA_wI g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5
                                  s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1
                                  ltac:(left; reflexivity) Hsz ltac:(lia) Hdir ltac:(lia) H1)|].
        intros ms2 H2.
        eapply (gwA_pO g (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi) outp
                  start skip how eof past rst pad0 pad1 _ ms2 HA0 HA1 ltac:(left; reflexivity)).
        eapply gw_atP_conv; [exact EO1| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
      intros ms3 c3 Hat3 HT3.
      exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 c s m lo nxt (addr pi) outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv
               HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
               ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
Qed.

(** ** The front: the pending seek, gz_zero, gz_comp *)

(** No head cells (a callee's entry carries the handle in [gzf] instead). *)
Lemma gw_cells_nil : forall (m1 : mem) (A : Z), 0 <= A < 2 ^ 63 -> rw_cells asegs m1 A [].
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 A H. unfold rw_cells, cells_at, bytes_at, wr_at. cbn [cells_wf cells_bytes cells_size length Z.of_nat].
  split; [split; [exact I|] |]; (split; [lia| split; [lia| intros i Hi; exfalso; lia]]).
Qed.

(** A callee's return with its memory and a0 named. *)
Lemma gw_atR_pin : forall rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (P : mem -> word -> Prop) ms,
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  exists m2 a0, P m2 a0
    /\ gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11
         (fun m' a' => m' = m2 /\ a' = a0) ms.
Proof using.
  intros rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & Hfc & HI & FR &
          Hk & HP).
  exists m2, a0. split; [exact HP|].
  exists m2, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact FR|]. split; [exact Hk| split; reflexivity].
Qed.

(** What gzclose_w does once it has called gz_comp (the result so far [rv1]): the buffers and the tail, the result
    the handle's err if gz_comp failed. *)
Definition gw_comp_k (rv1 : Z) : G * Z -> M St (option G * Z) :=
  fun y => match y with
           | (g2, r2) => gbind gops (gw_bufs g2) (fun _ => gw_tail g2 (if r2 =? -1 then g_err g2 else rv1))
           end.

(** 1.4: the ghost seek is (skip <> 0) (gz_ok): a zero ghost seek is a zero skip, and a nonzero one a nonzero skip. *)
Lemma gw_skip0 : forall g : G, gz_ok g -> g_seek g = 0 -> g_skip g = 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [apply Z.eqb_eq; exact E | discriminate Hs].
Qed.

Lemma gw_skipne : forall g : G, gz_ok g -> g_seek g <> 0 -> g_skip g <> 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [exfalso; apply Hs; reflexivity | apply Z.eqb_neq; exact E].
Qed.

(** From gzclose_w's entry, a writing handle with no seek pending: the frame pushed, s0 := the state block, the
    shadow base in s1, mode and seek read behind their checks; s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_wN : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g = 0 -> Bud ->
  evt asegs (gw_atX 0x8bba8 0x8b090 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
               (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x8bb1c m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Hzri Hzrd Hlaws client cfk_of.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Bud Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmd Hseek HB.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x624000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hf as Hf0. destruct Hf0 as [_ Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. clear Hok.
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB asegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv asegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps asegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps asegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Kf Hsrc Hk1)
    as Hf1.
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 112). hb (addr (g_self g) + 112).
  clear Hacc.
  pose proof Hf1 as Hf2. destruct Hf2 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & _).
  unfold gz_head in Hhead.
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _).
  subst skip.
  pose proof (gw_skip0 g Hgok Hseek) as Hsk0.
  pose proof (keep_intro _ Hf1) as Kf1. clear Hf1.
  pose proof (keep_intro _ HI) as KI. clear HI.
  clear MU WM Hk1 Kenv KART Kec Kf.
  (* beqz s0: a handle *)
  zstep. br K.
  (* the shadow base; the check on mode passes; mode = GZ_WRITE *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. rewrite Hmd.
  do 3 zstep. first [if_lit | br K2].
  (* the check on seek passes; seek = 0: to 0x8b010 *)
  do 5 zstep. first [if_lit | br K3].
  zstep.
  zstep.
  lazymatch goal with |- context [bv_eqb ?x ?y] =>
    let Eb := fresh "Eb" in
    assert (Eb : bv_eqb x y = true) by (rewrite Hsk0; reflexivity); rewrite Eb; cbv iota end.
  (* li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  do 4 zstep.
  unfold keep in Kf1, KI.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf1].
Qed.

(** From gzclose_w's entry, a writing handle with a seek pending: as [gwA_wN] to the seek, then seek = 0 stored
    (GzAS's [head_storeA]), the skip's shadow byte read after it, gz_zero(state, skip). *)
Lemma gwA_wK : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g <> 0 -> Bud ->
  evt asegs (gw_atX 0x8bb90 0x89bac (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
               s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x8bb1c m).
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Hzri Hzrd Hlaws client Hstk_rt cfk_of.
  ltac2:(KReplay.run1z (kr_t_PGzclose_wA ()) [] "#TwUp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp%dp%ep%fp'2p'3p'4p'5g0000p,3ptrp,2DSp,2ISO3S10g002eS11g003HS12g003fS13Q!s%1g004KS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%yg00GIQ!tq$;:S1<!th$!t`&=O1S1>Q1;O2S1?Q11Q12Q!tg%@O1S1A!sf%50S1B!sD'!u7$CO1S1DO1S1EpB1000S1Fp,2Clp,2Stg002GS1Gg005Rp,2RTO1p-0g034AS1H!sJ$!vu+Clp,4addrp,3envp,7cl_livep,9cl_frames!sk$f1f4f3f5g035^S1I!w`3p,7dblocksp,7i!s0%g01K@S1JQ10fVO2O6fTfRf2O@g0379S1Kg00MeS1L!tc1!sx+!th'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tU5f4f6!ss&g008hS1M!t:3fWO4O1Q!ty%WO2OBg038R!sM4XO4g00A6S1Nf5g00\]S1Og00J]S1PQ1:fWO2p,8stack_ofg00hRS1QO1O2O2g039nS1!w[%f5f9O3g03;CS1S!s9%6f:fYf7O5g00O<S1Tf<O1g03<\S1U!s2%0>jS1VQ1Gg02\hS1W!tq4^O4g03>BS1XO3g00>QS1YQ!sZ&3?[S1Z!sZ4_!uM$8JS1[O3O1f:f:Q!yA^<f?f>f@Q!y<I!w<&a!y7$_f]f=O@g00@[S1\!t:%f@f?fA!suQbO2O6S1]f`f^f>O7Q1\!u{$;f^g00DoS1^Q1:g03A2O2S1_O3Q1\g03BNS1`g001gS1a!t>%Q1GO2S1bQ1bg00<<S1cQ1aQ1G!s?&dg00<SS1e!s9%!z%+2_TS1f!sj+f0O3!x=$BoS1g!s=14S1hg00_mS1i!vb%>O2O3i202pnpB0120Q1]!tr'CLS1jQ1d!wJ,f@O1Q!sa'=O2S1k!sS$Q1j!ty%g00k4S1lO2S1m!wx/f@!tb$CeS1n!se+!yO$cJS1og01HJS1pQ1dQ1kO2g00cdS1qQ!s9$!tO1O2!s<$bQ1]O2!s$/g00W8S1rQ1Lg03E@S1sg00:\S1t!#7Z0<!s/-<!s5'!s226!#6<$uO1!s/%v!s/'w!s/'xO1S1y!s4%!s8%zQ!t8,!sr/!t883Q!t',{!sl,!s$1S1|!#86,!yn$2Q!yi$!xm&Q!#3k5fO4!~h$3pB0000!s+%i212a0!xR$1!sh%Q!v53!s%D<!s%O!#9u%}O1S1~O1S20O1S21O1S22O1S23!uX&24!us;!s$5S25O2S26fR!uu>cO4O1S27!~#Qc!~#$28Q28faf`f_f?fAf@fBf>f>f@fbf[fZfRfQfPfOfNfMfLfKfJfIf=g00VXS29g00SjS2:O1Q1FQ1KQ!#9h~ocksfAf0!v#>d!#9c,dO2S2;OBi222m1!xu$2ORg03FgS2<fb!uj&^f]f\f[fZ!y9&27O2fYfXfWfVfUfTfS!uy8HfGfFfEfDfC!{i4<!yW-wO1S2=O1S2>!xG3?fBOSO3f0!#72%BfAfC!x1K2;O6fbf`f@!#7$-aQ!#6n%Q1`Q1b!s%$cQ1dQ1h!#4s'AO2S2@!|9$120!yIQe!yI%A!#5Y+!#4X-C!#6%,@O2S2B!sN,!#5q0!sP$n!sP+O3Q1o!#5O$Q2BO2Q!#5]5C!#5],2A!#5]0!uw,b!uwFB!#3/%!utTf!ut%C!ut9DO1Q2@!uh;D!uh-A!uh2@!uh9D!uh/C!uf1rQ1LQ1sQ1zQ!#6-Vj!#6-6!#6$%26fV!sa>g!#3r$D!vYQg!vY%EQ2EfefdfcfC!|K$FfBfBfDff!}@$!}#7AQ29Q!#3h~!#3h2E!#3h?h!#3h,hO2OB!#3_&Q2<ff!uR&!#3b'!#3Z&DO2!#3m&!#3bHQ2?fF!~|%!xC&d!{@FEO2S2F!{CYi!wh%G!{C9G!~9-DO2S2H!{O;G!{O-D!{O2H!{O9G!{O/G!~74!ue<F!~#[j!ub%I!ub9HO1Q2F!uV;H!uV-E!uV2F!uV9H!uV/I!}}nn!}}AZ!sa>k!}}%J!vWQk!vW%KQ2KfifhfgfG!zn$JfFfFfHfj!{c$!{J7E!}}~!}}8I!}}@l!}}-lO2S2L!~$1j!uU&!~0+!~$'JO2!#>w2!~0AQ2?fJ!~$'!{1<HO2S2M!{4S2LO6!{&9KO1Q2M!{&;K!{&-H!{&2M!{&9K!#KL-!yIOmO2O6!~02!t{2L!#3c,IO2S2N!u/;L!u/-I!u/2N!u/9L!u/[n!u//!}adr!}aA^!sa>o!}a%O!u5Qo!}a%PQ2PfmflfkfK!zO$NfJfJfLfn!{D$!{'7I!}a~!}a8M!}a@p!}a-p!#<`2n!uR&!}f+!}^'OO2!#<{2!}fAQ2?fN!}^'!z_2N!z_-K!z5%!z\7O!z\-L!z\1!sd'L!yc%!ze5O!ze[q!ze1!tf7P!tf-M!tf9M!tf;P!tf[r!tf,!|Kdv!|KAb!sa>s!|K%Q!u3Qs!|K%RQ2RfqfpfofO!y<$RfNfNfPfr!z1$!yp7M!|K~!|K8Q!|K@t!|K-t!|K3r!uR&!|S+!|K'QO2!#;F2!|SAQ2?fR!|K-!z>1R!z>-O!z>9P!z>;S!z>[u!z>,p,5Hlawsg03HA!wX4!#eU35!u,$p,6clientO8!#aR$I]!sa83envO5S2S!sL%K<!sL@T!sL%LW!tR@O5S2U!sP%N8!ss:4S2V!sI%OT!uJKO7S2W!s[%Q5!s[CO6S2X!sS%RQ!uK@Y!sL%Sl!sL<!tO+6S2Z!sT%UO!sQ&!sK$!sE&3S2[!sE%W1!sE9\!sE%XT!sE9]!sE%Z6!sE9^!sE%[Y!vMB!xi'6S2_g03];!uPD!sZ,7S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2l!#6+c{!#6+@g!sa>x!#6+$m!|yQx!#6+$nQ2nfvfuftfT!~w$WfSfSfUfwfpfo!#3S7R!#6+~!#6+6V!#6+?y!#6+,y!#6+2w!uR&s!#66&!#6+&mO2!#?n4!#66>Q2?fW!#6+%2SQ2lQ1\Q2TQ2k!xjcp+01@!xmAk!uv>|!xm%o!xmQ|!xm%pQ2pfzfyfxfX!u^$[fWfWfYf{!vS$!v:7V!xm~!xm8Z!xm@}!xm-}!xm3{!uR&!xu+!xm'oO2!#<84!xu?Q2?f[!xm'!xd%\Q2UQ2j!xmgD!xmAo!sdAA!xp%q!xpP!s_%!xs$rQ2rf~f}f|f\!ud$_f[f[f]!zW$!v\$!vC7Z!xv~!xv8^!xv?p+01B!xy,!s5%!x|1!uE%!u^%!y/+!y#'qO2!#312!y/AQ2?f_!y#'!xv%\Q2VQ2i!y#gH!y#As!sdAE!y#%s!y#TE!y#%tQ2tp+01C!ve$!y@$f`!um$cf_f_fa!zr$!ve$!vL7^!y0~!y08b!y0CF!y01F!y06D!ug2!yD0!y<'sO2!#3X2!yDAQ2?fc!y<'!y3%\Q2WQ2h!y<gL!y<Aw!sdAI!y<%u!y<TI!y<%vQ2vp+01G!vq$p+01Efd!um$gfcfcfep+01H!vk-!vR7b!yB~!yB8f!yBCJ!yB1J!yB6H!um2p!yV;!yN'uO2!#4#2!yVAQ2?fg!yN'!yE%\Q2XQ2g!yNgP!yNA{!sdAM!yN%w!yNTM!yN%xQ2xp+01K!v}$p+01Ifh!um$kfgfgfip+01L!vw,!vR8f!yN~!yN8j!yNCN!yN1N!yN6L!um2p!yb;!yN'wO2p!#4E=!ybAQ2?fk!yZ'!yQ%\Q2YQ2f!yZgT!yZ@!tu$!sgAQ!y]%y!y]TQ!y]%zQ2zp+01Op+01Np+01Mfl!up$ofkfkfmp+01Pp!w-0!vX7j!y`~!y`8n!y`CR!y`1R!y`6P!up2p!yt;!y`'y!y`%!#4cF!ytAQ2?fo!yl'!yc%\Q2ZQ2e!ylgX!ylDD!sgAU!yl%{!ylTU!yl%|Q2|p+01!wO%p+01Qfp!up$sfofofqp+01Tp!w:0!vdCn!yx~!yx8r!yxCV!yx1V!yx6T!u|2p!z4;!yx'{!yx%!#55Fp!z4LQ2?fs!z+'!y{%\Q2[Q2d!z+g\!z+DH!sgAY!z+%}!z+TY!z+%~Q2~p+01Wp+01Vp+01Uft!up$wfsfsfup+01Xp!wF0!vpOr!z8~!z88v!z8CZ!z81Z!z86!uf$!v0-p!zL;!z8'}!z8%!#5eFp!zLXQ2?fw!zD'!z;%\Q2\Q2c!zDg`!zDDL!sgA]!zD$30!zDT]!zD$31Q31p+01[p+01Zp+01Yfx!up${fwfwfyp+01\p!wR0!v|Qfv!zG~!zG8z!zGC^!zG1^!zG6!ui$!v3-p!z[;!zG&30!zG%!#64Fp!z[dQ2?f{!zS'!zJ%\Q2]Q2b!zSgd!zSDP!sgAa!zS%2!zSTa!zS%3Q33p+01_p+01^p+01]f|f~f}!uy%{f{!s1%`p!wa0!w3Qfz!zV~!zV8~!zVCb!zV1b!zV6!ui$!v6-p!zj;!zV'2!zV%!#6RFp!zjmQ2?p+01@!zb'!zY%\Q2^Q2a!zbgh!zbDT!sgAe!zb%4!zbT!$M%$35Q35p+01cp+01bp+01ap!}\'!v#,!v6$@!s'+!s:$dp!x#0!wQQf~!zt~!zt7p+01C!zwCf!zw1f!zw6!ul$!vK2!{38!zw'4!zw%!#7&Fp!{3m!zw&D!zw'!zn%\Q2_Q2`!zwgl!zwDX!sgAi!zw%6!zwT!$Ig$37Q37p+01gp+01fp+01ep!}}'!v#,!v6$D!s'+!s:$hp!x#0!wQUC!zz~!zz;G!zzCj!zz1j!zz6!uo$!vN2!{68!zz'6!zz%!#7NFp!{6m!zz&H!zz'_Q2`!#kv$!{V,K!yMTlO2O!zV$jp!v%'HfvO8g03^_S38Q!tV&!ui%AQ!$q9%p!y['!sD$k!tO$O5!$'U$`5S39!s^&!u@$JQ1PQ1:!t=&S3:O4Q1\Q1NQ1Og00]:S3;!s|+IO2g00^RS3<!tB%J!$;N%Ng00:?S3=!s;$g03aIS3>O2Q3:!sH'Q3=Q3!$g=$7O1S3?O2g03bcS3@O2!}}$Gg01?MS3AQ3:Q3?O2Q1[O3!$:vhp+022!~^D^!znA!$DL$3B!x7T!$DO$3CQ3Cp+01m!w4$!wc+Kp!ym0!y|$J!s'+!s:$np!{m0!{?UI!~^~!~^;M!~^B20!~^020!~^6!uo$!vN2!{t$ip!~|1!~^'B!zW%!#3/<p!~|w!~^&!$FS&!|q+Op!#ZJ$!|q'nO2!|n-Q!|i-LO2Q!|d'M!|B-!s6$Q!|Z$!sl+oO2S3D!|g0D!|?%!|Z,Q3A!s<+!|U/!tI6M!tI-N!tI2N!tI120O2S3E!tI0E!tI8E!tI1!}vg6!}vDb!sgA3!}v%F!}vS23!}v%GQ3Gp+021!v$$!wP$!xS+!x{,!y2$N!s'+Pp+02!vz$!z{,!zMUM!}v~!}v;Q!}vC4!}v14!}v5!uo$!vN3!~28!}v'F!zF%!~=3p!~2~01S!}v&!$G~'!|13O!|1-P!|12Q!|123O2S3H!|10H!|18H!|13!s{-R!s{24O2S3I!s{0I!s{8I!s{/!}+g:!}+Df!sgA7!}+%J!}+T7!}+%KQ3Kp+025!u~$!w$$p!#7-&!x1,!x@$R!s'+Tp+0!tl%!z1,!y[UQ!}+~!}+;U!}+C8!}+18!}+66!vN5!}@9!}+'J!{A%!#<WFp!}@m!}+&V!}+,!{c%T!{c26!|,0!s>,7O2S3L!{m8L!{m1!sa48O2S3M!sa8M!sa,!|Ng>!|NDj!sgA;!|N%N!|NT;!|N%OQ3Op+029!un$!vV$p!#5^&!wS,!wb$V!s'+Xp+02:!yS0!x}VU!|N~!|N;Y!|NC<!|N1<!|N6:!vN5!|b9!|N'NO!#;/Kp!|bm!|N&Z!|N/!{I,:O2!{F7!sF+;!sF'1[O3g03d?!s?&<!|@+1[!sU,<O2S3PO2g007nS3QQ3Pg03e2Q1:!{F$2f>!#Fv+!tx$!sc-=!#Fv-!~j$\!t3,!sK'>!t'$;_S3R!%1^&4O1O1S3S!s6$9O1S3TO2S3UO2Q1G!sf%!v2$f0O2Q3Qf0!st,?!#Fp,!%D%$Eg03e[S3V!ts&ag01IoS3Wf1O1O3g00KeS3XQ1DO1S3Y!%@7$0FoS3ZQ1D!s%$!sl&fXS3[!sl&bQ3Wf2O1O3!yj$Df0O2S3\O3i231b!yo$3O2O2!%Kl$i241apB1124!#=5hD!#3eB2!{uB!$KM$3]!#3eS!$KM$3^Q3^!w6$!x1$!x[$!ze+!zt,`!zt+\!s:'2@p!|t0!|FU[!#3e~!#3e9_!#3eB!$L=02!$L=5!uo%!vN1!s?%;p!#4'0!#3e&]!#3e$!#46<p!#4'v!#3e%`!#G;,!}q$^!}q5AO2Q!}L4`!}L6BO2S3_!}O3Q!}J+dQ!}E'Q!}8%Q!}31Q!}-+e!}-,3\!{e$!|w0!|r,!#>:$_!tn5a!tn6C!#3<4!tk,e!tkLf!tkG!~]gH!~]D4!sgA!$Q'$3`!~]T!$Q'$3aQ3a!vW$!xL$!xz$p!#:X&!yb,!yq$`!s'+bp+02Dp!{b0!{4U_!~]~!~];c!~]C!$Qj02!$Qj5!uo%!vN1!~q9!~]'`!~]%!~|3p!~q~01e!~]&d!~]-!|4'D!~M7d!|]6FO2S3b!|`=h!|`Li!|`Gg03gj!tF$g00bcS3c!$uU3!x3$O2O2S3d!$u[5!uu$O1O2S3e!$uaUp!}I$2O6O2S3fO2S3gO2!#j=$ioS3hQ3dO1S3iQ3=Q3hQ3eO1S3j!s1$fO1S3kO2S3lO2S3mg00jOS3nQ1l!w,$oQ3h!sp%kSS3oQ3dQ3ig00m^S3pQ1GQ3iO2Q3gQ3lg00l5S3q!sa$l!sg'G!%XP$l[S3r!t@$!s%%=g00m;S3sQ3eQ3jQ!ss&jO2Q3fQ3k!s7'kO2OBO<p!$`@$Q3mQ!v|&qQ1qp,5lv!%`z$d;S3tO1!s8-eXS3u!vr%v!s=-g5S3w!s=%x!s='Q!%a]$!#X1&=Q3h!sA+3t!#D;$y!s;0u!s;%zO2S3{!s@0w!s@%|O2S3}!s@/!t2$1S3~O2S40Q!w%4Q3oQ3xQ3}Q!va7Q!v\1Q3sQ3vQ3{!sSJ!uE0Q3y!v}'yO2!uK0Q3z!sA'zO2OB!uN0Q3|!sC'|!sC01QO1Q3~!sC'~O2O<p,3HlvO4S41Q40!w|%p,6cf!%es%n8S42!ww$!s8$!wI/h!sN+Q42!vS$43!vh%!sQ-1S44O2S45!vh8!sh1Q43!tj&43!ug$!sn,Q44!sA'!su$6O<p,5Hfk_dO4S47Q45!u2'!s\&3w!u+<!sH-O1S48!sz&9!tq:!sU-Q48!tU'8!tp6!te-eO4S4:Q49!te3u!teD!zs%4;!te&<!teBuO1Q4;!te';!teAcO4S4=Q4<!te3t!teD!|o%4>!te&?!teBtO1Q4>!te'>!teAzO4S4@Q4?g00oYS4A!}_34B!#E8$!{9$S4CQ4A!#7`4jO2O2S4DO1!sS'hQ4!%T'$!sx$!xe1E!sK&48O2S4FQ!tC/!ub&G!sn'yO2S4H!sl0!sI&I!sl'>O2S4J!sl0!x7&K!sl'zO2S4L!sl0!sI&M!sl';O2S4N!sl/!|T'O!sl'~O2S4P!sl/!sI'Q!sl'!wg$R!vB'!#:CTWO2S4SO6O2S4T!vl0T!vl&!#;`526O1O2S4U!sW0U!wE+!#322V!t|'3O2S4Wg010>S4XQ3SQ3TO2S4YQ3Q!sm$SO2S4Z!s{'TO2!s?'U!#=w&S4[!s/'!#WA&!s\%]g00XKS4^g010fS4_!t,%f1!#G:&i252HapB0125S4`Q4]Q4^!si'U!#?#/5S4af1Q3pg011Jg!%IV$!t7%O2Q4ZeS4bO1S4cQ4[Q!#<B,SJS4dg012QS4eg03iIS4fg03j5S4g!%sz$j^S4h!$$r$G@S4iQ!s%$g01FaS4j!vN%kO1S4lO2S4mQ!s^$Q!sY$Q4kO2S4n!s:1iQ!s]$2S4o!s9'jO2O3O3S4pO3g03kGS4qO2Q29Q4e!#X0%1GS4r!s5$g01@^S4s!s`$s!th%>HS4tQ1GO1f3!s;+3=S4uQ1Gf!}1$vf3Q!sJ&O4O4f1Q!si-Q!sd2Q!s_%!xm$w!s_2!s40g013[S4x!s7$g01A<S4yg014]S4z!s;'5HS4{g015gS4|Q4|g016GS4}g0149S4~Q!sQ&Q4{Q!sG$Q!sB$6gS50!uA%9?S51!w|$[O2S52g0185S53g017RS54!sA$!%g9$=O1S55O1S56O2S57!tr$9bS58O7Q3XQ4|O1Q4y!tB7Q!tY9Q!tT$Q57Q!t?$BhS59!s7$!tE%4O2S5:!s4&55O2S5;O3O4Q!t@cg018\S5<!s~$!ut%t!&&A$5=O2S5>!s<-!%pp@9O1S5?O1S5@O!%j?05A!s,%BO2S5CO3Q53Q5;!u34!v6@>!s[$:!s[&O8O8O8g01:B!s[,}O2S5Dg01:df0f2!}_%;VS5Eg01<6S5FO2S5GQ1VQ!s9%Vf0f2O2Q5FO3dg01=B!xl%f1O3O4S5Hi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!%na$9i2:4__x2!s4$:i2;4__x!#Ka$;Q!#D1'1NQ1[!|K$5IQ1Nf3Q1Of1!s7%J!#Fj'5=Q5BO2f3!s8%5=f3!#4I,!s+/129!s+$:!s+$;f0p+02:!&&O,!#<m$!#NB'\O2fK!#P'$,7Hstk_rtO6i2<7__arith!uQ$<i2=7__sat13!s7$=i2>!s7&2!s7$>!s='?6cstr10!s6$?i2@5cstr9!s5$@i2A!s5$8!s5$Ai2B!s5$7!s5$Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$!t^%Fi2G!s5$!t\%Gi2H!s5$1!s5$Hi2I!s5$!td%Ii2J4cstr!s4$Ji2K6Hfk_z!sD%Ki2L!s6$c!s6%Li2M!s6$e!s6%Mi2N!s6$d!s6%Ni2O4Hlv!s4%Oi2P4Hb!sB&PO!#jz&!w7$!#Ta&=Q3bg00KGS5K!|{&LO2S5!%N{$5MO3g03l3!#@g$,2AFp!#Xt&hp+01^O5!#tc'g03mQS5NQ3<O2!$#{-dO2S5O!yF&OQ3@!t&$!#RR9eO!z/$P!#RR9hO1O2S5Q!#?5YJO2O6S5RO2S5SO2S5T!#E4&Q5PO1S5U!#RP%5QO1S5V!s1$SO1S5WO2S5XO2S5Y!#NH85PQ5U!#E;%5UO2Q5TQ5X!#NYJ5QQ5V!sd'VO2Q5SQ5W!s7'W!#R2+DO4Q5YQ!#M:$!#K4$!#IS$!#Gr$4@Q4?Q4BQ!#Eo9l!v}%Z!#AP-5Z!#AP$EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ!#CT^Y!#Vq%5[!tN0[!#CQ=8!x_%\!sW0\!sW%VQ4WQ4YQ4\Q4`Q4aQ4cQ4[p-0!w0,4dQ4eQ4fQ4pQ!#?K0S5]Q!#?I%!#>Y0!#>e8v!#>I0!s201!saAw!sa=O4Q!#?3%!#;x9g01A`S5^!#=VU!#<713!s%L<!s/43!&,b,5_O1S5`O1S5aO1S5bO1S5c!#<V0!s$7S5!~f$e!#?-&<Q!sk%fO2S5g!#<y%!#?;$aO2S5h!#<O%g01BDS5i!ua7f5O6S5j!#@xb!#@m$hQ!tU+:!#>PPe!#>P3Q5DQ5HpB212!#99$!#9N$8!#<~$!#<v$!#<n$i2Q4__p!#=@$Q!zz0!$+<'5df2O2f1!#<e+1Of!s2$S5kf!#S#%!sK%!#<r@!s+$Q!#|q%!#7G'2;O2S5l!#|n$3<Q5lp+02<fFf[O!u4%<i2R!#<R$3!#;:$Ri2S!s7&!#;<$S!s=%!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!vL%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2T2R!#:{$T!uw%!#96%fwp!#gM/iQ5Rp+02Hp+02Fp!#g_&UO8Q1`Q1dQ1dg03nkS5m!vz$g!wF%f0O3S5!$KX$!w<&!#@9&IO2Q1f!sM/oO2O2i2U2iv!x8$Ug03oES5p!#5w&!#kR$5RO3O3p+01c!#lx~!#lx-!u~$!$11AK!#l{0KO2OBQ1\g040ZS5q!tv$!tq~k!tlAL!tl1LO2O@Q1!&$S$BQ10O1S5r!sF,MO2S5!#9k%f0O2S5tO3!uD%21S5u!t13f1O4S5vQ1\!#T{$!t[ANO4O1S5w!#UQ$3=Q5wg00=3S5xO2Q3RQ!$+3$21O1S5yO2S5z!#wQ$!$&6&V1g!}=$V!#vUfP!t\%{!#vX?<!sjA!%;w$5|!#=dJ5sO6S5}Q5}!yB$p+02J!{{$p!#qX&!#qg+l!z@+!zE&+02Lp+02Ep!#sg&!$#77p!#s9=1g!#vN~!#vN9kf0Q5w!y{,NO2S5~!#v13!uR$!v11!#3}$Gp!#4&%!up&!#HN%5|!#v1$!#vdFp!#vYl!#v1%l!#v1%!~@~!~@&mQ5wQ5~!}n+!}f/PO2S60Q!}\&Q!}@L!%=8$61!}@+61Q!};$!}$%S6!#vs0V!#Q7$PQ3pQ5rQ60!#x<&!~p5!td%4!tV+Q5{!~M,{!t3/!sh?QO4Q6!$5Rg!%9+$63!~D@A!sjAR!sj%!$t;S2RO2O6S65Q6!yu$Pp+02Op+02N!yf'!yu,!z+$!#}P$m!s:+Qp!{u0!{GT1l!~N~!~N:20!$%vBS!#:30S!$%v5!uo$!vN12Mp!#3+5!~k&6!$t>$!#378p!#3+{!~k%21!~k'u!ue:!}MJT!z#%6!}M,6!|@/!|c,63!sI,3!sI,!|?gY!$34CE!sgAV!u;%7!|<TV!|<%8Q6!w<$T!vZ$p+02Rp!#78&!wA,!wP$1!s'+!s:$Up!yA0!xkU0!|<~!|<;4!|<CW!vn%9Q4S!|54!uh$!vG2!|I8!|5'7!|5%!#<ZKp!|Ih!|5&5!$iq&!{&%9!{&'!uvAXO4O!#:<,f5!|u:YO4f6!sB:Z!$Jx%!#s]%g02V9S6:g02WPS6;!sY7[O4S6<O1S6=!tv%6=!#Ey,0O1S6>O2S6?!}P'!t',43LS6@Q!sd%A!#Ln$6Ag01PKS6BQ3Sg00?DS6C!tF<DO2S6E!t$0g00BkS6Fg044cS6GO1g02[RS6H!t7&I!t7&IQ6G!s`&g046@S6JQ!&iu4!t9+KO1Q1\Q6Jg02^?S6L!sP:!sM%!u['Q6D!v4&DQ!uy4t!&q6$6Mg02aHS6N!tK<!#c`%6O!#Y]A2!#Xe86!&,~%!u5%0ARS6Q!u5@6Jg047\S6R!u\Hg0492S6S!u6<!#zd%6T!#7H,!t2$:JS6U!tYE;`S6V!sMD2b_S6W!sMEd7S6X!tCE=7S6Y!uvK>OS6Z!uv<[!uv&[!uv-!#jH%!s[;Q5E!#t_$dQS6\Q6[Q1[O2Q1[!xq$4O1n010!s#$20000!#FW$!uU$eRS6]!u-K?fS6^!sM,g04A<S6_!u@<`O3S6a!uE&a!~H&5=O2S6b!~@6BSS6c!sm,Q!sf%d!{5&dQ!}s1!s^,CjS6e!s^4f!tF&fQ!t;'!&t7%Q6Kg04EAS6gO3O1!t'$!se0!uG8\O4O3Q6BQ3SQ!#3k8\O4S6h!#Sa+O!$BZ-GQ6D!$dD$1!s6%g04FYS6i!s1%GnS6j!s{%g04IES6k!tS;2O2Q6B!x`%Q6\!#459\O4Q6gO2S6l!xr'Q3S!xu1Q!t|$3!t|%!#50$JZS6m!y{;!u>&i!s+$!t|,L2S6n!t|Il!#89%!zQ5!tZ3Q1`!#bT+3QQ1[f0O2S6o!$Fg%tQ5@O1O2O2i2W1cpB012WS6pQ!&u3'4rQ1!#7w$`1S6q!{J;3S6r!{v%3Q!uR'rO2!ze$!~9%MHS6s!|1<O2!s$Q!#D}f_!#D}CK!sgA\!#A5$t!#D}S\!#D}$uQ6up+02Zp+02Yp+02Xp!#@+&!#@;+;p!#@;&7!s:+[p!#B;/!#AeT6!#D}~!#D}9:!#D}B]O!#N;/]!#N;5!uo$!vN2Wp+02Vp!#EJ0!#E+&t!#E+$!#EU<p!#EJv!#E+%;!$Q3&!#@%':Q!#CY8!%YD$6v!#6l%v!#@H4[Q6@!sc:^O4S6wO1S6x!#84%x!#6a?!sV$yO2S6z!t316FQ6GO1Q6HQ!sv%{!sv&{!#C?+Q!#C:;!s}$|!#=d&Q!#C58^!#C54y!uk&y!uk46MQ!#C$8!t9$}!tk&}Q!#BK-Q!#BF8!tF+6JQ!#BA8!th6S!tJ<~!u&&~!#B</Q!#B78!tJ0V!sHDW!sHDX!sHDY!uXJZ!uX;7!$X\$Q70!#AvI^!#Av&Q6\Q70!#AqHQ!#Al8!tw6!#Ag,!#?A9!u+$1O3S72!u1&2Q!#AW4Q!#AR/!sV%!#v|%73Q!{w1!sY+e!sY44!t1&4!#AM4|Q!#AHO_O4S75O3S76!}k@!sN$7O2S78!#AQ:y!#AQ/!#?I1Q!#AB8_!#ABK!tO$9!#AE$7:!#AE<77!#?i0!#A@8^!#A@9Q!#A;8!tu47:!#A;<!tP3!#A;$!#@d5Q!#@_8^O4O3S7;!#@_17;!#@_+Q!#@Z8^!#@ZX!#83F!wE$<O1S7=!zm&=Q78O!#7f:!sQ%>!sQ&>!#7f079!#7LA_!}7477!{X&7!#7LL!u%$?!tQ&?!#7LF_!#7LC_!#7LI!tJ$@!u&&@!#7LF_!#7LC_!#7LC_!#7LC_!#7LC_!#7LI!uX$A!uX&A!#7LI_!#7L/A!#7L__!#7L@!#5'$B!to&B!#72D!sV$C!yE&C!{C2!zF+!#hP%76!#6x3!#4K$!#6xL`!#QBC`O4S7DO!#QB:77!#6oU`!#6oK`!#Q3&7E!#6l=D!#6lF_!#6lP!tr47E!#6l=D!#6l`_!#6l$F!#6l2F!#6lC_!#6lT!#PFfcO!#PFBO!sgA`O4O1S7G!#PFS`O2O6S7HQ7Hp+02^p+02]p+02\p!#i`&!#KK+!#KH$!s'+!s:$_p!#MK/!#LuT:!#PF~!#PF9>!#PFBa!#47$!vD'a!#PF5!uo$!vN2!#PZ7!#PF%7G!#PF$!#Pe2p!#PZ~2@!#PF%?!#PF3!#>T:!%{7$7!#k#%7I!#4}?a!~5%!#>p9!t/9b!t/%!$U@%7J!#OoFbO4S7K!#?IAb!#944C!ss<L!#8C%L!#?cL!s^$M!u,&M!#?cFb!#?cCb!#?cI!tJ$N!u&&N!#?cFb!#?cCb!#?cCb!#?cCb!#?cCb!#?cI!uX$O!uX&O!#?cIb!#?c/O!#?c_b!#?c@!#>08!u+$PO3S7Q!u1&Q!#?}D!sV$R!y_&R!|o&7L!|X1!sa+e!sa4S!t9&S!#@?4K!#@?PcO4S7TO3S7U!~F@!sN$VO2S7W!#@H:L!#@HUc!#@HK!tO$X!#@K%Y!#@K=V!#@KFb!#@KP!tu47Y!#@K=V!#@K`b!#@K$Z!#@K2Z!#@KCb!#@KV!#7]K!'Y^$7[!zu&[!#Of1X!#7CAc!|l47V!{,&V!#7%L!xu$\!tQ&\!#7%Fc!#7%Cc!#7%I!tJ$]!u&&]!#7%Fc!#7%Cc!#7%Cc!#7%Cc!#7%Cc!#7%I!uX$^!uX&^!#7%Ic!#7%/^!#7%_c!#7%@!#4X$_!to&_!#6gD!sV$`!yE&`Q7WO!#6_57U!sw&U!#6M4X!#6MPd!#OfCdO4S7aO!#Of;V!#6DUd!#6DKd!#Of'b!#6A=a!#6AFc!#6AP!tr47b!#6A=a!#6A`c!#6A$c!#6A2c!#6ACc!#6AR!#OdfgO!#OdBS!sgAd!#7A$d!#OdSd!#Od$eQ7ep+02bp+02ap+02`p!#t6&!#Ji+Cp!#Oi&?!s:+cp!#Li/!t\$!#L;O>!#Od~!#Od9B!#OdBe!#45$!vD'e!#Od5!uo$!vN2!#Ox7!#Od&d!#Od$!#y_Fp!#Oxl!#Od%C!#Od/!#>%C!&D>$7f!#67%f!#N`FfO4S7g!#>CAf!#8-4C!ss<h!#7=%h!#>]L!s^$i!u,&i!#>]Ff!#>]Cf!#>]I!tJ$j!u&&j!#>]Ff!#>]Cf!#>]Cf!#>]Cf!#>]Cf!#>]I!uX$k!uX&k!#>]If!#>]/k!#>]_f!#>]@!#=&8!u+$lO3S7m!u1&m!#>wD!sV$n!y_&n!#N`&h!#8B&!#?#0!#N`0!sa$o!t9&o!#?94g!#?9PgO4S7pO3S7q!#???!sN$rO2S7s!#?B:h!#?BUg!#?BK!tO$t!#?E%u!#?E=r!#?EFf!#?EP!tu47u!#?E=r!#?E`f!#?E$v!#?E2v!#?ECf!#?ET!{u$7t!#6WAg!|$47r!zA&r!#6=L!x1$w!{\&w!#6=Fg!#6=Cg!#6=I!tJ$x!u&&x!#6=Fg!#6=Cg!#6=Cg!#6=Cg!#6=Cg!#6=I!uX$!$3`%7y!#6=Ig!#6=/y!#6=_g!#6=@!#3l$z!to&z!#5{D!sV$!$76%7{Q7sO!#5s57q!sw&q!#5a4t!#5aPh!#MtChO4S7|O!#Mt;r!#5XUh!#5XKh!#Mt'}!#5U=|!#5UFg!#5UP!tr47}!#5U=|!#5U`g!#5U$~!#5U2~!#5UCg!#5UP!#MrfkO!#MrBW!sgAhO4O1S8!&s[S2hO2O6S81Q81p+02fp+02ep+02dp!#qb&!#Hw+Gp!#Mw&C!s:+gp!#Jw/!#JITB!#Mr~!#Mr9F!#MrBi!#43$!vD'i!#Mr5!uo$!vN2!#N-7!#Mr%8!&sv$!#w3Gp!#N-l!#Mr%G!#Mr%!#M0;i!#98-!#=T7j!#7?4C!sN:S82!#6N$82!#=nL!s^$!$?9%83!#=nFj!#=nCj!#=nI!tJ$!$@&%84!#=nFj!#=nCj!#=nCj!#=nCj!#=nCj!#=nI!uX$5!uX&5!#=nIj!#=n-85!#=n_j!#=n@!#<;8!u+$6O3S8!$<5%87!#>0C!sV%8!y_&8!#<y%8!#7U'!#M,=!sa%!$o'%89!#>J31!x5;!#>aPkO4S8:O3S8;!#>g?!sN$<O2S8=!#>j982!#>jUk!#>jK!tO$>!#>m$8?!#>m<8<!#>mFj!#>mP!tu48?!#>m<!tP3!#>mRjO4O3S8@!#>m18@!#>mCj!#>mR!#6a=k!|248<!zK&<!#6GL!w|$!$tR%8A!#6GFk!#6GCk!#6GI!tJ$!$@J%8B!#6GFk!#6GCk!#6GCk!#6GCk!#6GCk!#6GI!uX$C!uX&C!#6GIk!#6G/C!#6G_k!#6G@!#3_$!$wq%8D!#6,D!sV$E!yE&EQ8=O!#5}58;!sw&;!#5k3!#3#$!#5TLl!#M7ClO4S8FO!#M7:8<!#5KUl!#5KKl!#M7&8G!#5H=F!#5HFk!#5HP!tr48G!#5H=F!#5H`k!#5H$H!#5H2H!#5HCk!#5HN!#M5foO!#M5B!%6CAlO4O1S8I!#M5Sl!#M5$JQ8Jp+02jp+02ip+02hp!#o3&!#H:+Kp!#M:&G!s:+kp!#J:/!#IdTF!#M5~!#M59J!#M5Bm!#41$!vD'm!#M55!uo$!vN2!#MI7!#M5&I!#M5$!#t\Fp!#MIl!#M5%K!#M5+!#=08m!#6s4!#4i7nO4S8K!#6&%K!#=JL!s^$L!#7'%L!#=JFn!#=JCn!#=JI!tJ$M!u&&M!#=JFn!#=JCn!#=JCn!#=JCn!#=JCn!#=JI!uX$!$E-%8N!#=JIn!#=J/N!#=J_n!#=J@!#;o8!u+$OO3S8P!u1&P!#=dD!sV$Q!y_&Q!#Lk&K!#73&!#Lk>!sa$R!t9&R!#LkIn!#LkRoO4S8SO3S8T!#>C?!sN$UO2S8V!#>F:K!#>FUo!#>FK!tO$W!#>I%X!#>I=U!#>IFn!#>IP!tu48X!#>I=U!#>I`n!#>I$Y!#>I2Y!#>ICn!#>IP!#E#-!$:-%8U!#5{L!wX$Z!{B&Z!#5{Fo!#5{Co!#5{I!tJ$!%:z%8[!#5{Fo!#5{Co!#5{Co!#5{Co!#5{Co!#5{I!uX$\!uX&\!#5{Io!#5{/\!#5{_o!#5{@!#3;$!$Eq%8]!#5aD!sV$^!yE&^Q8VO!#5Y58!%C6%8T!#LG4W!#50O30!#LGB30O4S8_O!#LG;U!#5#T!tD$!#5#G30!#LG'`!#4|=_!#4|Fo!#4|O!tr58`!#4|=_!#4|`o!#4|$a!#4|2a!#4|Co!#4|L!#LEe33O!#LEB_!sgA0O4O1S8!&+gS30!#LE$cQ8cp+02np+02mp+02lp!#m^&!#GJ+Op!#LJ&K!s:+op!#IJ/!#HtTJ!#LE~!#LE9N!#LEA31!#4/$!vD'1!#LE5!uo$!vN2!#LY7!#LE&b!#LE$!#s/Fp!#LYl!#LE%O!$j-3C!un:S8d!#5^%d!#<~K32O4S8e!#6_%e!#<~E32!#<~B!sH,1!#<~?!tJ%!%M;%8f!#<~E!tJ1V!sHDW!sHDX!sHDY!uXJZ!uX<g!uX&g!#<~H32!#<~/g!#<~^!tw7!#K{C!u+%hO3S8i!u1&i!#=@D!sV$j!y_&j!#<1?!t-$k!#7'&!#L=>!s{$l!tS&l!#L=H!v^$!#>3O3O4S8mO3S8n!u-@!sN$oO2S8p!#><:k!#><U3!#><K!tO$q!#>?%r!#>?=o!#>?E!vF$!#>?M!tu48r!#>?=o!#>?_!zv$3S8s!#>?2s!#>?B32!#>?N!#5uC!w8$t!{<&t!#5uF3!#5uC3!#5uI!tJ$u!{c&u!#5uF3!#5uC3!#5uC3!#5uC3!#5uC3!#5uI!uX$!%Nv%8v!#5uI3!#5u/v!#5u_3!#5u@!~s%!&4G%8w!#5[D!sV$!%PW%8xQ8pO!#5958n!sw&n!#Ku4q!#4hP4!#KuC4O4S8yO!#Ku;o!#4_U4!#4_K4!#Ku'z!#4\=y!#4\F3!#4\P!tr48z!#4\=y!#4\`3!#4\${!#4\2{!#4\C3!#4\J!#Ksf7O!#KsBc!sgA4O4O1S8|!#KsS4!#Ks$}Q8}p+032p+031p+030p!#lD&!#Fx+Sp!#Kx&O!s:'33p!#Hx/!#HJTN!#Ks~!#Ks9R!#KsB5!#4,$!vD'5!#Ks4!uo$!vN3!#L/7!#Ks&!&;E%!#qmFp!#L/l!#Ks%S!$f=0!#<D:5O4S8~!#5}%~!#<DF6!#<DC6!#<DI6O4S9!%Z?%90!#<DF6!#<DC6!#<DC6!#<DC6!#<DC6!#<DI!uX$!&=Z%91!#<DI6!#<D-91!#<D_6!#<D@!#:i8!u+$2O3S9!&4s%93!#<^C!sV%4!y_%94!#;O?!t-$5!#6K&!#K;=!s{%!%MA%96!#K;I6!#K;R7O4S97O3S98!u-@!sN$9O2S9:!#=Z995!#=ZU7!#=ZK!tO$;!#=]$9<!#=]<99!#=]F6!#=]P!tu49<!#=]<!tP3!#=]R6O4O3S9=!#=]19=!#=]C6!#=]L!#5;=7!#5;C7!#5;I!wz$>!{%&>!#5;F7!#5;C7!#5;C7!#5;C7!#5;C7!#5;I!uX$?!uX&?!#5;I7!#5;/?!#5;_7!#5;@!~9%!%_'%9@!#4yD!sV$!$C8%9AQ9:O!#4W598!sw&8!#4E3!}Y%!#4-L8!#JYC8O4S9BO!#JY:99!#3}U8!#3}K8!#JY&9C!#3z=B!#3zF7!#3zP!tr49C!#3z=B!#3z`7!#3z$D!#3z2D!#3zC7!#3zH!#JWf;O!#JWBg!sgA8O4O1S9E!#JWS8O2O6S9FQ9Fp+036p+035p+034p!#jV&!#E\+Wp!#J\&S!s:'37p!#G\/!#G-TR!#JW~!#JW9V!#JWB9!#4'$!vD'9!#JW57!vN5!#Jk8!#JW%9E!#JW$!#p#Fp!#Jkl!#JW%W!$<k,Q!uh>!#;b=:!#;bI:O4S9G!#6F%G!#;bF:!#;bC:!#;bC:!#;bC:!#;bC:!#;bI!uX$H!uX&H!#;bI:!#;b/H!#;b_:!#;b@!#:/8!u+$IO3S9J!u1&J!#;|D!sV$K!#;|%K!#:m?!t-$!%VyF!s{%!$AC%9M!#IwI:!#IwR;O4S9NO3S9O!u-@!sN$PO2S9Q!#<x:!%W8U3;!#<xK!tO$R!#<{%S!#<{=P!#<{F:!#<{P!tu49S!#<{=P!#<{`:!#<{$T!#<{2T!#<{C:!#<{J!#4o=;!#4oI!wV$!$<%%9U!#4oF;!#4oC;!#4oC;!#4oC;!#4oC;!#4oI!uX$!%Y'%9V!#4oI;!#4o/V!#4o_;!#4o@!}m%W!to&W!#4UD!sV$X!#4U%XQ9QO!#IS6!%g:%9O!#IS4R!#3bP<!#ISC<O4S9YO!#IS;P!#3YU<!#3YK<!#IS'Z!#3V=Y!#3VF;!#3VP!tr49Z!#3V=Y!#3V`;!#3V$[!#3V2[!#3VC;!#3VF!#IQf?O!#IQB!'+y@!vo$1S9\!#IQS<!#IQ$]Q9]p+03:p+039p+038p!#h4&!#DV+[p!#IV&W!s:'3;p!#FV-!#F$UV!#IQ~!#IQ9Z!#IQB=!#4%$!vD'=!#IQ5;!vN5!#Ie8!#IQ&\O2p!#m]Ip!#Iel!#IQ%[!#IQ,R!uh>!#;>C>O4S9!%f3%9^!#;>F>!#;>C>!#;>C>!#;>C>!#;>C>!#;>I!uX$!%ft%9_!#;>I>!#;>/_!#;>_>!#;>@!#9c8!u+$`O3S9!&dW%9a!#;XD!sV$b!#;X%b!#:I?!t-$c!#5I&!#I/>!s{$!$@S%9d!#I/I>!#I/R?O4S9eO3S9f!u-@!sN$gO2S9h!#<T:c!#<TU?!#<TK!tO$i!#<W%j!#<W=g!#<WF>!#<WP!tu49j!#<W=g!#<W`>!#<W$k!#<W2k!#<WC>!#<WH!#4KC!w2$!$?P%9l!#4KF?!#4KC?!#4KC?!#4KC?!#4KC?!#4KI!uX$!%\H%9m!#4KI?!#4K/m!#4K_?!#4K@!}I%!$5r%9n!#41D!sV$o!#41%oQ9hO!#Hc6!$J~%9!&q;4!|i%!#3>L@!#HcC@O4S9pO!#Hc;g!#35U@!#35K@!#Hc'q!#32=p!#32F?!#32P!tr49q!#32=p!#32`?!#32$!&pA29r!#32C?!#32D!#HafCO!#HaB!,r=@!vm$1S9!,l<S3@!#Ha$tQ9tp+03>p+03=p+03<p!#f>&!#Cf+_p!#Hf&[!s:'3?p!#Ef-!#E8UZ!#Ha~!#Ha9!,s,B3AO!#Ha/A!#Ha5?!vN5!#Hu8!#Ha&s!#Ha$!#kgFp!#Hul!#Ha%_!$[Z3S!un:S9!$J_%9!$J_GB!#:rCB!#:rCB!#:rCB!#:rCB!#:rIBO4S9!$J_%9!$J_JB!#:r/!$J_`BO!#H?U!u+$wO3S9!%gm%9x!#;4D!sV$y!#;4%y!#9}?!t-$zO!#A1/!#H?8!s{$!'NH%9{!#H?IB!#H?RCO4S9|O3S9}!u-@!sN$~O2S:0!#<0:z!#<0UC!#<0KCO4S:1!#<3$:2!#<3=~!#<3FB!#<3P!tu4:2!#<3=~!#<3`BO4O3S:3!#<31:3!#<3CB!#<3F!#3i=C!#3iCC!#3iCC!#3iCC!#3iCC!#3iI!y&$!%[]%:4!#3iIC!#3i-:4!#3i_C!#3i@!|g$:!%Zt%:5!#3OD!sV$6!#3O$:6Q:0O!#G]6}!~s&}!~s4!|/%!~\MD!#G]CDO4S:7O!#G];~!~SVD!~SLD!#G]&:8!~P=:!&w?F!xe$!~PN!tr4:8!~P=:!&w?`!y]$3S:9!~P39!~PDC!~PC!#G[fGO!#G[A33!sgADO4O1S::!#G[SDO2O6S:;Q:;p+03Bp+03Ap+03@p!#dH&!#B`+cp!#G`&_!s:'3Cp!#D`/!#D2T^!#G[~!#G[9!-5XB3EO!#G[/E!#G[5C!vN5!#Go8!#G[%::!#G[$!#iqFp!#Gol!#G[%c!#i>,U!uh>!#:8=F!#:8CF!#:8CF!#:8CF!#:8IFO4S:!%aR%:<!#:8IF!#:8/<!#:8_FO!#F{U!u+$=O3S:!$Kf%:>!#:RC!sV%!'%D%:?!#9C?!t-$@!#4G&!#F{=!s{%!&~C%:A!#F{IF!#F{RGO4S:BO3S:C!u-@!sN$DO2S:E!#;N9:@!#;NUG!#;NK!tO$F!#;Q%!%^5=:!&{|F!vF$!#;QM!tu4:!%^5=:!&{|`!zv$3S:!%^52:!%^5C!{X%O!#;Q?!#3E=G!#3ECG!#3ECG!#3ECG!#3EI!x^$I!{e&I!#3EIG!#3E/I!#3E_G!#3E@!|C%!$>J%:!$>JD!sV%!$>J%:KQ:!'Yb6Q:!%k}%:C!#FW4F!~8QH!#FWCHO4S:LO!#FW::D!~/VH!~/LH!#FW'M!~+>L!~+GG!~+Q!tr4:M!~+>L!~+aG!~+%N!~+3N!~+DG!~+A!#FUfK!#FUC7!sgAH!#FU$O!#FUSH!#FU$PQ:Pp+03Fp+03Ep+03Dp!#b<&!#AZ+gp!#FZ&c!s:'3Gp!#CZ/!#C+Tb!#FU~!#FU9!-NkB3I!#FU0I!#FU5!uo$!vN1!#Fi8!#FU&O!#FU$!#geFp!#Fil!#FU%g!#FU,V!uh>!#9l=J!#9lCJ!#9lCJ!#9lIJO4S:!'#$%:Q!#9lIJ!#9l/Q!#9l_J!#F3V!u+$RO3S:!'#x%:S!#:-D!sV$!+Wt%:!%co?!t-%U!#3}&!#F3>!s{$!$GA%:V!#F3IJ!#F3RKO4S:WO3S:X!u-@!sN$YO2S:Z!#;&:!%WvVK!#;&K!tO$[!#;,%\!#;,=!$DzGJ!#;,P!tu4:\!#;,=!$DzaJ!#;,$]!#;,2]!#;,CJ!#;,B!~y>K!~yDK!~yDK!~yJ!x:$!$=v%:!&}'I3K!~y0!&}'_!tw7!#Eg/!{w$!$=5%:!&}'D!sV%!&}'%:`Q:ZO!#Eg6X!sw&X!#Eg4[!}lQL!#EgCLO4S:!&}'<:Y!}cVL!}cLL!#Eg'!&}'=:!&}'F!xe$!}`N!tr4:!&}'=:!&}'`!y]$3S:!&}'2:!&}'C!#D\'!}^:!#EedO!#EeC;!sgAL!#Ee$!&|oS3L!#Ee$eQ:ep+03Jp+03Ip+03Hp!#`F&!#@j+kp!#Ej&g!s:'3Kp!#Bj/!#B<S2f!#Ee~!#Ee9!-g&B3M!#Ee0M!#Ee5!uo$!vN1!#Ey8!#Ee&!&|o$!#eoGp!#Eyl!#Ee%k!#Ee,W!uh>!#9H=N!#9HCN!#9HINO4S:!$=W%:f!#9HIN!#9H/f!#9H_N!#ECV!u+$gO3S:!&~W%:h!#9bD!sV$!&~O%:i!#8S?!t-$j!#3[&!#EC>!s{$!&{N%:k!#ECIN!#ECROO4S:lO3S:m!u-@!sN$nO2S:o!#:^:j!#:^UO!#:^K!tO$p!#:a%!$AZ=:n!#:aFN!#:aP!tu4:!$AZ=!tP3!#:aRN!#:a$!$AZ2:!$AZDN!#:a@!~U>O!~UDO!~UJ!wn$s!zu&s!~UJO!~U0s!~U`O!#DwA!{S$t!to&t!~;E!sV$u!~;&uQ:oO!#Dw6!$NZ%:m!#Dw4p!}HQP!#DwCPO4S:vO!#Dw;n!}?VP!}?LP!#Dw'w!}<>v!}<GO!}<Q!tr4:w!}<>v!}<aO!}<%x!}<3x!}<DO!}<=!#DufS!#DuC?!sgA!+p3$:!-}aS3P!#Du$zQ:zp+03Np+03Mp+03Lp!#^f&!#?z+o!#Dz'k!s:'3Op!#Az/!#ALS2j!#Du~!#Du9!-~?B3Q!#Du0Q!#Du5!uo$!vN1!#E18!#Du&!-~?$!#d7Gp!#E1l!#Du%o!#Du,X!uh>!#8|=R!#8|IRO4S:!$FB%:{!#8|IR!#8|/{!#8|_R!#DSV!u+$|O3S:!$<X%:}!#9>D!sV$!%^v%:~!#8/?RO4S;0!#39&!#DS>|O3S;!%[u%;1!#DSIR!#DSRSO4S;2O3S;!#:7@!sN$4O2S;5!#::9;0!#::US!#::K!tO$6!#:=$;7!#:=<;4!#:=FR!#:=P!tu4;7!#:=<!tP3!#:=RRO4O3S;8!#:=1;8!#:=CR!#:=>!~1>S!~1J!wJ$!&w%%;9!~1JS!~1/;9!~1`S!~1A!{/%:!to&:!}oD!sV%;!}o%;;Q;5!}M7;!%d#%;3!};4!zO%!||MT!#D/CTO4S;<O!#D/:;4!|sVT!|sLT!#D/&;=!|p>!&yHF!xe$!|pN!tr4;=!|p>!&yH`!y]$3S;>!|p3>!|pDS!|p;!#D,fW!#D,CC!sgA!+z/$;?!#D,STO2O6S;@Q;@p+03Rp+03Qp+03Pp!#]-%!#?2,3!#D2'o!s:+!tM$!#A2+!#@\S2n!#D,~!#D,832!#D,BU!#D,0U!#D,5!sN$!vN2!#DA7!#D,%;?!#D,$!#bWFp!#DAl!#D,$33!#D,,Y!uh>!#8XCVO4S;!$C&%;!+BGI3V!#8X/!+BG_3V!#CcV!u+$BO3S;!$9d%;C!#8rD!sV$D!#8r%D!#7c?!t-$E!~o'!#Cc=!s{%F!tS&F!#CcIV!#CcRWO4S;GO3S;H!u-@!sN$IO2S;J!#9n:E!#9nUW!#9nK!tO$K!#9q%L!#9q=I!#9qFV!#9qP!tu4;L!#9q=I!#9q`V!#9q$M!#9q2M!#9qCV!#9q<!}eD!v~$!&ps%;!&psI3W!}e0N!}e`W!#C?A!zc$!%M~%;O!}KE!sV$P!}K&PQ;J!}%7;!%_R%;H!#C?4!+3mP3X!#C?CXO4S;QO!#C?;I!|OVX!|OLX!#C?'R!|L>Q!|LGW!|LQ!tr4;R!|L>Q!|LaW!|L%S!|L3S!|LDW!|L9!#C=f[!#C=CG!sgAX!#C=$T!#C=SX!#C=$UQ;Up+03Vp+03!s0$Tp!#[N&!#>B+7p!#[]&3!s:+Wp!#@B/!#?lT2!#C=~!#C=96!#C=BY!#C=0Y!#C=5!uo$!vN2!sb$!#CQ2!#C=&T!#C=$!#`wFp!#CQl!#C=%7!%,-3Z!un:S;!$?j%;!%`,JZ!#84-6!sI<!#8K^Z!#C2VZO4S;WO3S;!$7/%;X!#8eD!sV$Y!#8e%Y!#7V?!t-$ZO!#C2E!s{$[!tS&[!#C2IZ!#C2R[O4S;\O3S;]!u-@!sN$^O2S;_!#9a:Z!#9aU[!#9aK!tO$`!#9d%a!#9d=^!#9dFZ!#9dP!tu4;a!#9d=^!#9d`Z!#9d$b!#9d2b!#9dCZ!#9d:!}BA[!}BE[!}Bb[!#BgA!z@$c!{S&c!}$E!sV$!,;O%;dQ;_!|^7;!&~X%;]!#Bg4`!|5Q!,;3C3\O4S;eO!#Bg;^!|+V!,:|K3!,:|';f!|%>e!|%G[!|%Q!tr4;f!|%>e!|%a!,:>$;g!|%3g!|%D!,:97!#Bef!,9qC3!,9q@!v_$1S;h!#BeS!,9q$;iQ;i!~[$p+03Yp+03Xp!#Z-&!#=j+;p!#Bj&7!s:+[p!#?j/!#?<T!,9q~!,9q93!,9qB3!,9q03!,9q5!uo%!vN2!#By7!#Be&h!#Be$!#_WFp!#Byl!#Be%!,9q'!#7i=]!#7iD]!#7ia!,2$V3^O4S;jO3S;!$>v%;k!#8'D!sV$l!#8'%l!#6t?!t-$mO!#B,E!s{$!%[U%;n!#B,I^!#B,R_O4S;oO3S;p!u-@!sN$qO2S;r!#9#:m!#9#U!,2aK!tO%s!#9&%t!#9&=q!#9&F!,2aP!tu5;t!#9&=q!#9&`!,2a$;u!#9&2u!#9&C!,2a7!|2@!,&fA!y0%!%Po%;v!{pE!sV$!+9O%;wQ;r!{N7;p!sw&p!#@u4s!z}Q!,&fC3`O4S;xO!#@u;q!ztV!,&fK3!,&f';y!zq>x!zqG!,&fP!tr5;y!zq>x!zqa!,&f$;z!zq3z!zqD!,&f5!#@sf!,&FC3!,&F@!v]$1S;!05mS3!,&F$;|Q;|!}I$p+03]p+03\p!#Wd&!#;x+!#;u$!s'+!s:$_p!#=x/!#=JT!,&F~!,&F93!,&FB3!,&F03!,&F5!uo%!vN2!#A/7!#@s&!06?$!#]5Gp!#A/l!#@s%?!#xq,]!uh>!#?ePbO4S;}O3S;!,OL%;~!#6sD}O3S<0!#6s$<0!#5d?bO4S<1O!#?eE!s{$2!tS%<2!#?eIb!#?eRcO4S<3O3S<!&n|@!sN$5O2S<6!#7o9<1!#7oU!+z5K!tO%7!#7r$<!%S/=<5!#7rF!+z5P!tu5<!%S/=!tP3!#7rR!+z5$<!%S/2<!%S/D!+z55!{f=!xd%!$9:%<!$9:D!sV%!$9:%<;Q<6!{&7<!%]@%<!,R{4!x+%!zYM!+rAC3dO4S<!$9:<<!&tFV!+rAK3!+rA'<!$9:=<!$9:G!+rAP!tr5<!$9:=<!$9:a!+rA$<!$9:2<!$9:D!+rA3!#??f!+qyC3S!sgA!+qy$<!$92T!+qy$<@Q<@!|{$p+03ap+03`p!#T>&!#:D+Cp!#?D&?!s:+cp!#<D/!t\$!#;nO!+qy~!+qy93!+qyB3!+qy03!+qy5!uo%!vN2!#?S7!#??%<!$92%!#YgFp!#?Sl!#??%C!#ts3!#>uDe!|3%!$8w%<A!#6LC!sm9fO4S<BO3S<!,Ri%<!%Tb@!sV$DO!#?4D!s{%E!tm&E!#?4If!#?4RgO4S<FO3S<G!u-@!sN$HO2S<I!#7b:!%KaV!+jaK!tO%J!#7e%K!#7e=H!#7eF!+jaP!tu5<K!#7e=H!#7e`!+ja$<L!#7e2L!#7eC!+ja3!{4=!xb%!,H?%<MQ<I!zP7<!&o[%<G!#>Z4J!z#Q!+c#C3hO4S<NO!#>Z;H!yvV!+c#K3!+c#'<O!ys>N!ysG!+c#P!tr5<O!ys>N!ysa!+c#$<P!ys3P!ysD!+c#1!#>Xf!+b_C3!+b_@!vY$1S<Q!#>XS!+b_$<RQ<R!|G$p+03ep+03dp!#Q{&!#9]+Gp!#>]&C!s:+gp!#;]/!#;/T!+b_~!+b_93!+b_B3!+b_03!+b_5!uo%!vN2!#>l7!#>X&Q!#>X$!#WLFp!#>ll!#>X%G!#>X3!#=iDi!|1%S!#5r%S!#4c?i!}s%!#=cA!t79!+UT$<!+#1%<T!#=zI!+[?R!|u$3S<!,Q<?3kO4S<V!#6|;!s[9jO!$a'V!+[PK!tc%!+5c%<!+5c=<!,QPF3!+[PP!tu5<!+5c=<!,QP`!xz'!+5c2<!+5cC3!+[P1!#=Y3!&xE%<!,HP4<!+-$Q!+SIC3lO4S<Z!y[<<!,HPU3!+SIK3!+SI'<[!yA>Z!yAG!+SIP!tr5<[!yA>Z!yAa!~,&\!yA3\!yAD!+SI/!#=Wf!+S%C3!+S%@!vW$1S<!/wvS3!+S%$<^Q<^!{k$p+03ip+03hp!#P;&!#8\+Kp!#=\&G!s:+kp!#:\/!#:-T!+S%~!+S%93!+S%B3!+S%03!+S%5!uo%!vN2!#=k7!#=W&!/wv$!#UdGp!#=kl!#=W%K!#=W,!#<IMm!|2%!%Yp%<_!#<IIm!#<IRn!#5iCnO4S<`!#5i<`!#5iU!+JlK3o!#5i'!$G5=!u/9oO4S<b!#6'F!+K'P!u45<!$GO=!tP3!#6'R!+K'$<!%YP2<!%YPD!+K'/!wz1b!wzU4!+AgK4!+Ag'<d!wzR40O4S<!$CHG!+B%P!u45<d!wz>!$CHa!+B%$<f!wz3f!wzD!+B%,!#:}e4!+AaC3!+Aa@!vU$1S<g!#:}R4!+Aa$<hQ<h!zJ$p+03mp+03lp!#L`&!#6&+Op!#;&&K!s:+op!#8&/!#7TT!+Aa~!+Aa93!+AaB4!+Aa041!#:}5!uo$!vN2!#;97!#:}&g!#:}$!#R1Fp!#;9l!#:}%!+Aa'!#M~?41!#M~V42!#3yK!+9v%2!#3vR!t0%!#3sB4!+7]P4!+9TK43!u-'!#4:;!u-93!u-3!#4QQ!uo$3S<i!#4Q2i!#4QB4!+8;,!vO=!+,PP4!+/DK44!vOZ4!vOc!+--$<j!vO3j!vOD!+--'!#7xf!+,fC3!+,f@!v#$1S<k!#7xS4!#7x$lQ<l!xu$p+041p+040p!#G%&!~},Sp!#7}&O!s:'43p!#4}/!#4OT!+,f~!+,f93!+,fB4!+,f04!+,f5!uo$!vN3!#847!#7x&k!#7x$!#LRFp!#84l!#7x%!+,f&!~795!~7Q6!~7L6!~7Z6!~7c!'z`$<m!~73m!~7D!'z`'!tEW!'o'$<n!tE3n!tED!~a&!#3Tf!'ncC3!'nc@4!'nc$<o!#3TS!'nc$<pQ<p!vi$!yr$p+044p!#?X&!zY,!zh$S!s'+U!u|$!|Y1!|'U!'nc~!'nc93!'ncB4!'nc04!'nc5!uo%!vN1!#3h8!#3T&o!#3T$!#E%Fp!#3hl!#3T%!'nc&!|,S9O4O!&vh2!saJ:!sa$!|TC!'b\%!t/W;!t/H!'^N%!}[e?!|r%qO2S<r!}a>!'Vs@4!'Vs$<!'58S4!'Vs$<tQ<t!vW$!we$p+048p!#9A&!xf,!xu$W!s'+Y!v$$p!zf/!z8V!'Vs~!'Vs93!'VsB4!'Vs04!'Vs5!uo%!vN1!}u9!}a'!'58$!#>jGp!}um!}a&!'Vs&!{uS=!{uH!'S,%!2ZF:!tO%!#:$$120Q1V!tD$bO1S<uf1!zsTAO2S<vO6S<wO3!t<'!3$|0!xF:B!|6%xQ5xO4!tm/]O2O3S<y!#?Q$p+03BQ1VQ<uQ29!tx&z!tvT?!|k%{O3!sr&!sjV@O2S<|O6S<}O3g00YES<~!sr&<u!vf%p-0f0Q4^g01j6S=0i2X1ln10112X!#B@$2!#BJ$0i2Y1e!wL$Yg02okS=1Q<wf0O6Q=0g01hLS=2Q<yf0O2i2Z2H!/n{$Zi2[1H!s^$[f0O!/rh$[Q1bQ<u!wF;!3,?,1!#Ur$g!s814S=3!wI/`O2O3!y[Ab!y[,f1!vt+4dQ1bf3f!se$!v}RGO2S=4!2aF$!ss-4f3!ssV!&\Q$=5O3g04N`S=6!wo$u!wo+Q<uf0f5f0i2\1p!wh212\12X!wc%!tU&5f4!tUVIO2S=7O6!xE$!uL$f4g04O=S=8!spG!sj%6O3Q!u7%!xU%!u7%1bf0f7f1!u2E6f5!u2VJO2O6f1!u/%1bf6Q1e!yM+!~3:JO4!~-$!x2%1bf7!s[FKO4S=9!s^&!$z:%bf8!s`FLO4S=:!s`&g00XgS=;!v:$!saDMO4S=<!#4'%b!wb&9Q!w]MNO6O3S==!|+&!|O1jO2S=>!|RClO2S=?!|U'S=@f;!#6CQ!%zI$!u;$!so%112Z!s+$!0J6%!t%$\!uU&8!uUNMO6!wS$==Q=;Q<u!saNOO6!#4;G!wlFP!yf&S=A!#4g2Q!s9$!#90/k!#4eDmO2S=B!#4h0!w6NR!w6-B!w63012X!ulhOO4S=C!uo&D!uo5D!uo$!yv-=@!weNP!xH$1i2]2H!0C'$]i2^2H!#9A$^f:f0!0'O%]!s8$Zf9!s8+Z!#9o-2!s00!sd&0f2!0Ps%12^!sf%!sZ%!v>%i2_1x!s1$_f3f2f1f0O4n2002!#4q$0002014112_!s7+!yc$!{#$0Q<}!wxR!0}_$=E!#?M3\!#Wu+!x%&<{O1f0Q3pQ<uQ<}O2!uQ'!t?2Q<q!st4ZO2O3g01QQS=FQ1Up+03_O1p+03RO2g01RkS=G!s?,O1Q=!#H2~!#H2/^p+03`Q=EQ<vOBS=Hp!%Oy$Q=GQ=H!tY&!3Hb[p!#F_&!#Fs+a!#9cSBO!1Z3$4@p+04>!u+$O@S=Ip!#F/$!ty$I!ty&R!tF+!uP$bO3S=Jp!%Uc$!sO$JO1g04PUQ4d!x#0!12#,4BO2S=KQ5LO2Q=KO4Q29Q1dO1S=LO3S=Mp+03cO2g04R0S=NQ!s8&!s=%3g04SFQ1Lp!$a4$g04TaS=O!s8'!s=%3g04V7!s:&e!ty$!tN,DO2S=PQ!0XB&!s%slO1S=Q!/an'=R!s1,S!s1,TO!/b?2=U!s95Vp!0sC$1G_S=W!0u/$3bQ1OQ=PQ3hQ=VO1S=XO2S=!%Q/$!sF/5=O2S=ZO2Q3n!wM&1NQ1Gf!},%_!s4%!/Y_$WQQ1N!~r$2O1i2`1y!sJ$`!sP%S=[p!#M|&b!0F'$!xm%2Q=YQ=ZQ3q!t/'!s%/O!t;0!s19O!y7'p!tW&oS=\!te+XRS=]!0QV$0O2O4O2i2a1m!sc$ai2b1!3M^$bQ=P!v0$pQ1GQ=PO2Q=XQ5=g04Y6S=^!0Hc0hQ3h!t];l!0ni&hf0O1O2!uv'_Q=VQ5=!0Hw&!vx$`O<S=aOBO<!0LS93aO2O2S=b!0LS83dO1O2S=c!0H4X4F!#H8$dO2S=eO2S=!-Vp%3hQ=bO1S=g!0LS%=cO1S=!um$=eO1S=iO2S=jO2S=k!0LS8=bQ=g!vm'gO2Q=fQ=j!0LSJ=cQ=h!sd'hO2Q=eQ=i!s7'iO!0LS&3@O4Q=k!0LSZ3h!v}%lO1!$9,%3hQ=lO!0LS~!0LS+4UO2S=mO6O2S=n!tQ0nO!0LV;44!xb%o!sW0oO!0LV,XQ3SQ5yO2S=pQ!0hS'5!-Fy%1!,Uy$!#<,$S=q!s/'r!0gn%!0h>$5y!0h>+!{%$5S=s!0h8/!sk,!0h8%=t!tI'!{C$u!tI-=!tI+6b!tI,v!s/'w!tI1=!tI5x!tI0!sk,!tI'y!tI&6>O2S=z!tI,6>!tI,?!tI,{!s/'|!tI06>!tI5}!tI1?!tI3~!0Pg4f4Q4bO1S>0Q={f7!s3&1Q=vf:!s3&2Q=!#5H&!0Pw%Q!0Pr1vf1!0Oe+S>3!0OfA!0OJG:Q!0cR'!0Mr$!1E$%2S>4O!0K[$S>5!0L;I:!sn$9Q1GQ>4Q5>!0fZ'!0LDH!~^'NQ3=f0!0ab$!tX$6Q1Nf1Q1Of!#^o$!w70!0Kl%f!10a+4cO2S>7p+04Ap+02]O!0K/$<i2c!0K@$4!#Yu$ci2d!0KQ%!0`Z$di2e!s7&!tt%e!s+$!0Kb$!0Kn%i2f!sI&!0`a$!0e-$ei2g!s=&!uP%g!sw'h!s=&!0as$!0bh$c!s+$!0L[~!0L[,O4!3SZ$!1K@&!#@K&=YO4Q3ZQ4r!1IE$>8Q>8g00R2S>!sQ'fQ1O!vv,EO2Q=XO2S>:Q4dQ2:g02XdS>;Q=Vf0O!%pJ'O3S><O4i2i4junk!xL$i!#xB&!tU+fp+03cQ>:!tU%!tM$Q!tH+g!tH0F!tH&Q><O4!sv'!#m>P=9!#w\@4!';#@4!';#$>=Q=5Q=5!tc$!v2$p+04Dp!#DV&!#gp+gp!#E8'!s:'4Gp!#G;&?p!#tDNp!#iB&!':I~!':I93!':IB4!2eE$>>Q=7!#l<+g00H5S>?g00IIS>@!uu+!vT14Cp+04Bp!}b&!v;&!#lI%>=!#lI$>p+04=p+04!#m8Pp!#m,NOOp+03i!tI&2?O2S>Ap+03hQ3XQ1;O1S>B!xG$g00LGS>CQ1LO1O7!#ln$!zv'h!x[$!z{0G!z{&!{N8j!sQ0I!{N8!s\5k!s\0J!s\5!|&RC!|&B!&}D'=:O1S>D!#@hS!&},$>EQ>!xi$J!uc$p+04H!vS+!#qO+!wW$g!s'+ip+04Kp!yH0!xrT3!&},~!&},93!&},,=<!#uO-!&|n0>?Q!|/%!u[$!v:1!|C9!|/'D!|/%!|N3p!|Cw!|/%mQ!{|%lQ!{t%kQ!{o1!zd/m!zd0L!zd/!#LM/=>O2S>F!#LA9m!#?u$G!#GzYOO!0mO$>HO2S>I!#L>'>FO1S>J!#L>%>GO1S>K!s1$HO1S>LO2S>MO2S>N!#L>8>FQ>J!#KG%>JO2Q>IQ>M!#L>J>GQ>K!sd'KO2Q>HQ>L!s7'L!#L>+IO4Q>N!#L>Z41O2O2S>O!#J:->O!#L>~!#L>-^!wB'P!tN0PO1S>Q!#L>;=!x_%R!sZ0R!#L>,=pQ=rQ=sQ=tQ=uQ=wQ=xQ=yQ=zQ=|Q=}Q!#HQ6Q>0Q={Q>1Q=vQ!#H<'!#H93u!#vE$2S>S!#H-+!#GoH1!s/$!yO$TO3S>Ug01hkS>V!0m=&:!#G:-!#G8@!yO$V!yR$=f0!s|&WQ1Of0!#G%$!#h}$9!#Fu-lO2S>X!#cn%<!s+$!#E?$d!s+$!#FJ5!s+$f!sD-g!sV-!#F%~!#F%9!ui+!uK,!}9$Y!#`h$1OQ>Y!uu&Q=!1,V$!#3g,NO2S>Z!#Pj$1G!#45'40f0!#F,$Q!#F$$3!#F$-O4i2j1z!w<$jf1Q3=Q>Z!w6&[f0O6!#4}+oQ>[!so02!so1!ta6OO2S>\!ta+!#>d&41p+03nf0!#=E%jf7!tG$\!tG&]f1O6!sT,0!#6w%]O4g04Y!1UF%41!vG0PO2!sd&!'wM+=Vf4!s3+4dQ1lQ=R!s/?29Q1l!uD$!s$$S>_f1Q3p!sD$VO2O:!vt,1Q>^g04[;S>`Q!/a&,!s4$g04[XQ>_f4!vA0!vC';g01k4S>ap+04Qg01lQS>bQ12!0x#$>cg01U^S>dQ>cQ1!0GA322!#cW,>eO1S>fg01VAS>gQ>cQ>fO2O3S>!+M?%!#A'&0!#;|%!vT/RO2S>i!vW&jO2S>k!#oV%!1ND$;!sZ6Q!w0&O2S>lO!1/B$;Q>lQ>lO3eg01n]S>mg01oES>n!uY'bFS>o!uF$:Q>hO3S>pO3S>qg0201S>r!sN$!u4$hO3!#}>%;Q>qQ>lQ1;eO3g01T?S>s!$:zc!&_=C4!&_=@4!&_=$>!0:2S4!&_=$>uQ>u!wC$!uj$!z{$!{M'!#?a,3!#?a'o!s:+!#~g$p!#Aa&!#J[7p!#A3=3!&_=~!&_=94!&_=B4!0e{$>vQ=m!#DD+S>w!#DD%!#zK$p!vJ0Op+04Np+04Mp!v1+!#DD&tO2S>xp!#DzIp!#DobO!t[$5!#DG$44!#DG$43!#DG&Q>dQ1@!}}$<!1+P<!0RX7!s>->e!~R/y!#o>3>z!s95{Q>gQ1@Q>{!~n%|g021PS>}Q>n!td$>Q3S!sJ$>Q1tQ!si$2O3!sA7y!sA'hO4S>~!uD$5O1S?0Q>?g01XRS?1Q1;Q!s+@g01Y?!#PZ$?2!{}$!vt$6O2Q?2O4!s8,FO2S?3!s;2MO2S?4!sv'!sf->!sf&S?5!sV/QO2S?6!tT1!s\-B!tD4JO2S?7!sQ6:!sQ&O4S?8!sX/SO2S?9!ue7!sd-D!tm+:!s;,KO2S?!sT7<!sT+<!t8/OO2S?=!t2<@!uC4HO2!sN68!u@->O4O4Q>B!wz=!s_-E!t/4LO2S??!sQ6=!t2+!s:,PO2S?@!t+<A!t+4IO2S?A!sQ69!t++O4S?B!s?%Q>k!ue,!t2:C!vw+C!s['x!vB8;!sO+D!t`/NO2S?E!t,<?!s\+F!s;,GO2S?G!sT67!sT+H!uA%O4S?Ip+045!#4t%!#>541<Q2>O1S?JO1S?KO1S?L!~M+2S?Mp!#4,6O7Q3pQ1BQ1AO1S?N!tR$AQ>|O2S?O!#=U$?Ng01ZYS?PQ1LQ>!wT$OO3dQ3p!1M<$[[S?!|]$RQ!1MO&\;S?SQ>|O1Q?Q!sR&1BQ1ag01];S?TQ1!ut$UO1S?VQ1JQ?UQ1eQ!s?$Q>~Q?0O4O2S?W!tR&Vg01]gS?X!s{&WO3dg022<S?YQ1!#Al%`4S?Zg006gS?[Q>?!zz=!s+%HQ?G!yp%?EQ?F!x>/RO2S?\!sO'CQ?;Q?D!zt1TO2S?]Q?BO4S?^!|9B!#4^&?4Q?5O4Q?6Q?8O4S?_!sw%f0O2S?`!s]1!~p&!#:X&vO2O2Q!~X$?=Q?>O4S?aO4O4p+046Q!xQ%5!xQ&4!#Vy,2i2k1tpB012kQ>mQ!#BV$RQ>pO3Q>kf0O5Q!#Aq$>wQ!z#'!yH:!#:O9!#:F4!sD%!4I2;O1S?b!#9y%?bO2O3S?cg04]2S?dg04]^S?e!#9c51u!#9~/!$v\&!sF,4!sF,!#GF$5aO1S?fQ!#F}$?!#F}$?gO4S?hQ?0!y>$!|k:<Q!|S1i!v1'g04^JS?j!v9%3WQ3=Q>jQ3hQ=!{9$kO2S?lO1g04_NS?mp+04SO1O3S?n!w_,S?oQ3pQ!},+?cO2S?p!},'Q!}$%?MO2Q?pO3dQ!|p'Q?SQ?c!|k/!|S5!uS$!|S%q!|S'Q?X!s^&q!|N$4``S?r!xg$!tb%!uF$g01aaS?s!z3$kQ!#Hg'?gO3S?tO3S?uQ=Rg04bDS?vQ=R!#Iu+SO2S?wO2Q?nQ1FQ?Z!~R$2I:S?xQ1FO2S?y!tr$xQ1Fg02IcS?z!{V'!|S/_!{b03=Q?w!#KO$?{!{m%!{`/!ty$?!0tw&?!|Z$|O3!{v'O5f!v$$!{h$_Q?ZQ?[Q?oO2S?}g04cAS?~!#Nw%3Q>j!#Q},Rg01KbS@0Q1DQ=Rf6O3O2!sF/Q!sA'g01LAS@1!sO,S@2!sT<Q!sO'Q@2O3S@3!sPG!#Q-$2S@4!#PD/3O3S@5Q=UQ@4Q?u!wL$!#QO%B!#ID%JQ2:Q@!$o_$!#Qg%RO2S@6g04deS@7Q?u!{%$iQ5K!0qW$@8O2S@9Q?lg04fFS@:!w]$u!wW,>j!|[$S@;O2S@!2,C&@9O2Q!sS5!y7$!#<w%f!tV$@<g02C?S@=!y{$c!yu$g01m9S@>!t''O6Q=6Q1G!xx+O1S@?Q@;!t|&3=Q5L!sx&S@@g04fdS@AQ1GQ@@Q@;g02A<S@B!uP$!sO$3O4O6O6g04g@S@CQ>iQ@8Q5LQ=!1U{&@8O2O5O5O<g02K<S@DQ?}O1O;g04hZS@EQ4r!vv%@5O2!s3+=`g04j1S@F!s9+?{f0Q3hg04kFf0O1O1S@GQ5=O5g04la!z1&5!#SF/T!#WP&@Hf1f3!sQ$n?S@IQ!%BK'@H!#e~%=Q@H!#g\$3!+#]$1!%YN-!s|/U!s|+!1ah+@J!sb/S@KeQ@Kg04oSS@L!tj&7!#52%!sr/V!sr+MQ?kO2O1S@Ng00UAS@Op+04WO1p+02\Q=1g0517S@P!su+@Mf3Q=U!{K=!s/3f:!{K'O2S@Qg02iXS@RQ!t9+O1f5!{S6Q!{S-@RQ@!4f}$:O7Q38Q1LQ!#7b$7Q@Ng02O:S@S!sy/O3O2g052XS@T!u2&8!u{0W!u{+Uf4!uGQ;!uG/V!tD&XO1f6!u=6!-]A$@6Q=1O;!#\N$!u1&8!wa&@U!wL&Q!u9+X!u9%Q@Ug0546S@W!tr%!sD,3O4Q!{//Wf5!sG,Y!uv%!{@-Q!{;-!u|/Y!u|&f0Q!{?&!xb%5OS@X!sP0Z!sP&Q5=!}<$S@YeQ@YQ=W!zl,!sV/[!v~+Z!uU$S@[O2S@!{B-@Z!#4,%]!$Ag?=[Q1!s%$!~;%1!sm$^Q@[Q@]!$A=83=!$A=D!sJ$Q!$A=&Q!$A8&Q=]Q3=!$A3+!sT$!1y1$bS@_Q@ZQ@Z!#3m&ZO2S@`Q?kQ?fQ!$A&M=_Q=UQ?f!sn&?fO2O<S@!$@g+!#3-'!t0$b!~M'Z!$,u$@c!~P$S@d!$,I$!sG/!$90$!~n&eg056cS@fQ@bQ@d!sO0!t]-5=O1S@gO2S@h!sb$g057LS@i!s]$bQ3pp-0Q@bO2Q1V!s1%Q@bO3eO3!w}A@cQ@h!wi`!w8+@`Q=XQ@gQ=aOBQ3U!s%$!$Df$!v%$j!#jz&UQ3UO3eS@kO<O6f5O4Q@e!$D\949!vF%l!#wA84<O1O2S@mQ>PO2S@n!#v['@lO1S@o!{Y$hQ@mO1S@pQ>QO2S@qO2S@r!#vS8@lQ@o!yT'oO2Q@nQ@q!#vSJ@mQ@p!sd'pO2Q>PQ>Q!s7&>Q!#vS+XO4Q@r!#vS[@!v4%s!#tO-@sO1S@t!#vV~!#vV+!4Jd%S@u!tQ0uO!$Ck<L!wq%v!sW0vO1S@w!#vVC!#vJ-!#vb/cQ={Q>0Q4[!#vV-!1b$%!#vY2!#vO-!$?W8!1h:W2Q53Q>U!#vT'!1f+83O6S@xO7S@y!$?sI!s~$!#x'$>U!#x'%!#74$zO3S@{!$@%N!1e3'!#4f&>W!$@&%@|!#8k-f1!#8`%}!t9&~!$@95!1ds&!#9D/5;O2SA!#xw%A1!#5=+QA0fO!$@O&!s+$!#xb~!#xbui2l3HB!#zs$lO4Q@\Q=;!#t]%1l!v$,!#<I-]O2SA!#<L%A3!#<L$A4!$SH'!24B%!$TT$W!si9\!#=4&A5!sf&6Q3hQ=RO1SA7O2SA8!#6X$A9!sg,A5!w~%A:Q6MO2SA;!wJ%!#8S?A8QA;!#8SbA6QA:!skd5QA!#E?$GQA5O2SA<!#=R%@aOBQA7Q6M!#=]RRQ6M!sy&6MO2O<SA=!#:?'@j!#=f%!{i$A!+}C%1[QA:O2SA>!#A'F@^QA6!wC&!sI-?fO1SA?O2!v3i!v$%A?!v$$O<f0O4QA>!#?r/A3O2SA@!x|&A3!#?r$AA!y=&B!#?r$!sG/!#?r-ACQ@fQA@QAB!sJ0@gO2SAD!y^%@i!sH$@!#?X%A@!#?X'!s=$!#?XEAAQAD!v1d3QA!2K'&A3!$]p$!#?`0!#?C%7O4QAC!#?C:;!uo%E!#?C9>O1O2SAF!#;jY`!#;j%AGO2SA!#P^&hQAEO1SAI!}h$hQAFO1SAJ!s1$GO1SAKO2SA!~V$M!#@18AEQAI!us'IO2QAHQAL!#@1JAFQA!$8D&AJO2QAGQA!$7o&AK!#@1+ZO4QAM!#@1[B!vz%N!#>,-AN!$7^~!$7^-o!wB'!$9-/AO!#@-=!tj$SA!$87/APO1SAQ!#@-~!#@-f@x!$W~Bg01>fSARg01OESASQ!2%U'3SO2SATQ1:O3SA!#@T&SAVO7SAW!#@9I<Q1GQ@{!sy&!#9p$X!$Z4$!sy+!#@6Qf1!1B\$!#4L&Y!#4@%@~!t-$!2IL2!#@$/1!2z4+5=O2SAZO2QAZp+031!#?p~!#?p~212P!s+$li2m4dHa!$[H$mO4QA9!2cM$DQ!#i{$]O1O2g0582SA[!s7'6!#7x&6Q3h!sU&!#Ws']!#kC$!#@%'SA\eQA\Q!#`t$3=QA2Q!#a=%kO2O2QA4Q@BQA2!s9&3O4Q@I!#OG%A4!sX&@8O2O3O1Q3X!$tz$A]Q1B!s1&^g059KSA_Q!#A-1_O2SA`!#Wo$!#A-$a!u$6`O1O1SAbO2O1SAcQA`g05:iSAd!~c$!#b@$SAe!s4&1[O2!tU$G!t]&GO1QA]O5SAff3f2g01M]SAg!u9'a!u9$`!sl&hO3Q1\!$=r+AaQAcO2SAi!sM&1[O2O3SAjQ1\Q4^!s+&4^O2SA!u9$lO2f1QAgQAjQAlQ@:!sp,!{4%=QAh!|G&m!s{&3=Q@8!#@B$2SAn!#e{&!#;q%f0!sA$!|D$kSAo!tc$hf1O6!w|&AnQAm!wl$`!sn&3O4O6QAgQ4^QAkQ=1!s2&4^Q=1Q=1O4O4SAp!2Nj$5<>SAqQA`!t#$iQAfO4eO7g05=RSAr!uz%!sE$f!$L{%!#FC6`O2SAs!#FF%t!x>&u!x>6a!x>%v!x>%wO2SAx!#?Y$!#FZ+tQ?fO2QAw!zd+y!#?RAx!sa,A?O2SAz!sK/AwO1SA{!#C$euQAz!skdtQAt!#<v&t!{c$!#Cu&QAwQA{!sB'{!$=H%G!s=%O3e!#A+/f3O4QAy!#FT+!wY2aO2SA|!wY&}!wY&~!#Fw'3=QA}!#l\&B0!#G#J~!s_&!#Fog}QA}!ud'}!v$0O<f5O4QB0!#Fw/!uU/b!#MM&B1O2SB!yV'B1!#G4$B3!yQ%B!2~u%!sG/!#G4-B5Q@fQB2QB4!sJ0@gO2SB6!#G4'B2QB2!#G4%B2!#G4'!s=$!#G4EB3QB6!vNcB1QB!#t:$GQB1!#G4=<O4QB!2k$%Q@s!#Fu9CO!vX$7!#BYYe!#BY%B8O2SB9!yo%@t!zE$hQB7O1SB:!s1$8O1SB;O2SB<O2SB=!#_x9s!sd$!#_:$tO2QB9QB<!#FmJB7QB:!v:':O2QB8QB!2k,&B;!#Fm+_O4QB=!#Fm[G!yL%>!#Dl-B>!#FmLA!#5g15!$J@$2SB?!sy0?!sy%!#GD_55!wi'@!t&0@!#GD=T!t[%A!sW0AO1!#GA~!#GA7g05>jSBB!#`Nk>U!#`N0!#FhE>UQ5>!2Fm1O7Q@x!$XcB!s+$!#Fb&5m!#4p%>WQ>W!#;0'>WQ5=O2f0O!2F6%!#F^1=!$Y#+5CO2SBCO!2X|$!#FQki2n!2[D$!#^2$n!s+$!#Fa~!#Fa3!s+$mi2o4dHl!#Fg$o!vN,At!#;g$!#FO%t!#7_$A!0Ib$=0O2SBDeQBDeg05?N!%;|2AtQAsO4Q=LO3SBE!sf&3eg05@eQ!s7,SBFeQBFg05B8SBG!sm4}QA|!sm+Hp!$KJ&BQA~!#@e+bO1O1SBIQA|QAff1fNg05CTSBJQBHQA}!#wQ$Q6Mf0Q5GO7O:Q=NQ!su&!#y{%BQ3WQA~O1QBIO3O3g05DmSBK!#{z%C!s'$!#zG%B1!#~m&BL!tT,c!tT%MfNO6Q!%=m&4C!t-&CQBLQBM!t%&FISBN!sH&Dp+04A!zS$7!#<C%O!t4$O!#>u$BP!t2,d!t2%QQ>7QAff3fCO:!$[G$!t5&DQ3WQBPO1QBQ!$2U$AQBOO4!sE&E!$%<5d!#zo&!#|k2!$Ma$3Q1FQ!$VMej!$VMCV!sgAgO4O1SBR!#;rS!5M]$BSQB!sn$e!uk$p+04cp!xH'!$RF+Fp!yz+!s:+fp+04_p+04^!tv%+04Up+04Tp!$S~HA!$VM~!$VM9E!$VMB!&hn$BT!vG,!5NY0!$DaA!$CV'A!$KY1YO2SBU!s;2`O2SBV!s\-6!$IN$BW!sL/dO2SBX!t03!sE+UO!$Lm2]O2SBY!s}-4!$Nu&BZ!sN/fO2SB[!u79!sK+W!$K3&B\!s;,^O2SB]!t0-=!sJ&^!t-/bO2SB_!v949!t}2[O2SB`!sG-;!t}+a!$PtNX!tx+b!s;,_O2SBc!t'-@!t'&!sI,cO2SBd!tu4]!tu2\O2SBe!sG-?!sp&O4SBf!sN%!$cw5eO2SBg!#4q%hO2SBiO!$P|BV!u@+j!s~0BRO2!sc,2Q?E!sM&k!tw/aO2SBl!uF4\!sR&m!sP,ZO2SBn!sJ-7!sJ&o!$Pf'Bpp+04HQ!$FZ$GQ>Bf0!$IbS!5cU4<Q19!#7\$qO1!s$ASBr!$I~%BrO2O3SBsQ?dQ!$It7!st$!$It+6M!sA&6M!s`%t!$Im%3?!$Ie%3?!s?%uO4SBv!$Ie%!uj'!$SR5<Q?KO1SBw!tn+2SBx!v9'Q?jf0!#;U&!%Hn$TO1SByO2SBzO1!#^c%_O1O3SB{!$I`,B|Q!$I`-BsO2SB}O!$I`1iO2QB}!$I`2Bs!$I`@!uN$O4O2SB~O!$I`,!s^$B~!su$!$I[-f0!$GX%Bi!$IS+BuO3O3SC0Q=RQ!$IK$A`O2QB{!$I>%!$I-,Q!$I%+!s+:BoQBn!|n%BlQBm!z}/eO2SC1!sO'jQB]QBk!}h1gO2SC2QBf!~{D!#6q%SC3QBVQBWO4QBXQ!#5]+!}g6f!#Tt&C4!||/!t]%\!}F1T!sH$B^O4QB_Q!#4]$!$K<$I!$K<&iQ!$K1&H!$K1:B|O2SC5Q?~Q1Lf0QBhf<Q=T!$>rCfI!$>g'C6QC0!yr$f!%R3$!$>e/C!'D5$@6Q@7QC0!z]$gQ5K!44Y$C7O2SC8QBz!$Hg%C!$rK,Bh!|2$SC9O2SC!2yv&C8!$I<'C!$rx2QBiO!3f8$O2QC:Q@=!y_$c!yY$Q@>!sy'!$I2-@?QC9!te&!#fk$!sf%SC;!#b1%C;QC9Q@B!u/$!sE$!$Hx%Q@CQBgQC7Q5LQ=T!#Se%C7!$Hs&Q@DQC5O1O;f@!#ZU+Bh!#I;'Bh!$Ff/C<eQC<Q@LQ1Lf1!~'&C4QByO2O1SC=!#g++f?Q=1Q@P!sP%C4f=!w|HJ!w|,>Q!$F%'`O1O1f>!x'6>O!$F%/C>O!$F%2f1QC=QAbO3O2Q@TQ1Lf2!{:0g!{:+?f>!tsHK!ts,@!#dV+f?!tn6@O!$EZ6f2!vZ'?!vZ&QAvO3QC?Q@W!tS%!#eU+!$EF4?!sG,b!$EFKi!$EF6Q!$EA1j!$EA,3?O3SCAeQCA!$EA;k!vZ+B!u?$SCCO2SCD!sT,CB!|2&EO2!#c;ICCQCE!#_cbCB!tI$!{W%BO2SCFQByQ3?!$,~RTQ3!xG%G!}-%<SCG!$D]3!t0%H!|D&CB!#c[$CI!#c[$C!4Aa%!sG/!#c[-CKQ@fQCHQCJ!sJ0@gO2SCL!#c['CHQCH!#c[%CH!#c['!s=$!#c[ECIQCL!vviCF!#cS;5O4QCK!$'a:I!ug%MQ1qQ@v!#cQY!5ai%SCNO2SCO!$'H'CMO1SCP!tx$w!s7$NO1SCQO2SCRO2SCS!#cQ8CMQC!%e#&CPO2QCOQCR!$DKKv!t<$!#d7$wO2QCNQC!$DK&C!$DK,hO4QCS!#cQ[P!vY%!3Ih/CTO!$'@~!$'@+5=!w:'!3J_/CUO1SCV!#b};\O1O2SCW!sZ0W!#b}~!#b}9!$'@:!$C<_!#5/$XO3SCY!$&+V!$C&-@}!su&Z!$BxKKO2SC[!#6~%\!#3X+SC]QC[!$B{~!$B{~!$B{$!s+$lO4QCD!$BtDmO2SC^!v#&_!#:#%`!$BtF>X!s\&a!s\&bQA7O2SC!$U?%Cd!sU,Ca!wh&e!#~O$Cf!#7?$!#6r@cQCf!#6rcbQCe!skda!u8$!#4D$aO2SCg!#;W%CG!$Bb'!$Ay;Cb!#z$'CeO2SCh!#=cJb!vZ&!t_/?O1SCi!#z0d!uJ%!u?%Ci!u?$!$Ay%Ch!#=60_O2SCj!x;&C_!#=6%k!xT&l!#=6%!sG-!#=6/mQ@fQCjQCl!sJ0!#=6$n!#=6+jQCj!#=6&j!#=6+jQCj!#=6FkQCn!v1d!s%$!xU&_!$AyACm!#=>:K!uo%oQ1qQAP!#9&Y0!#9&&pO2SCq!#=>+oO1SCrQ3=QAQ!s7$pO1SCsO2SCtO2SCu!#=>9oQCr!uR'rO2QCqQCt!$AXKP!t<$!$$M$QO2QCpQCs!su's!#=>+jO4QCu!#=>[R!vY%!$X_/Cv!#=>~!#=>-?!w:'w!tN0wO1SCx!#=>;^!#=>$y!sZ0y!#=>~!#=>Q!$@APCYQ!$@6`!$?}'CZ!$?}PMO2SCzO2QCzp+03A!#<r~!#<r~!#<r+!s+$mO4QCd!$?u0f!y5$!$?p$f!$?p,CbQ!$8V4f!#aF$!#<}'SC{eQC{!$?p+C^Q!#X'$By!#Xk$`Q@BQC^!s9&!$?p/C`!sX&C7!$?p%A]QA^Q!$?[4oO2SC!$5k$!#=w%}!tk6i!tk'SC~QC|Q!$?S'C7O2SD0QAe!$?K8D1f3f2Q!$?F'C}!tg$|!s_&2!$?F1C}QC~O2SD3!sM&!$B$$SD4Q!$?0+!s3$!$?0+C}!$?0'D2!#?_$D5!se&3=QC7!$?0&D!#[y'GQAoQC}QD2!$>u,D6QD5!vq$|!s[&!$>u%pO4O4QAq!s?$}QD3QD1O4eO7QAr!u$%QC|!s:$Q!#|\4!#Ee-0O2SD!#z-%D8QD7!#|t&D9p+04Qf;!u;$8!wO%D:!wF,!3ja$D;QD7QD1f0f>QBJQD9QD8!#W/$Q6Mf?!#|w,!sx&Q?jf;Q3WQD:O1QD;O3O3Q!#|o'Rf<!#zZ451!#X0&!#]J%D<!tV,k!tV%=f>!#|~-RQ?jf<QD<QD=!t0%NQ1Lf=p+04P!t&0!wM$>!ux&?!ud$!#Z~$SD@!t4,l!t4%AQD>QD1f2f>!#}$,f=!uF$@O1QDA!#dI$PQD?O4Q?jf>!uF63!uF1!t5,m!{;$!#|zi59!#|zCe!sgA6O4O1SD!4pNS56O2O6SDCQDCp+054!uk$!w4$p!#|4&!#|C+Up!#|C&Q!s:'55p+04n!v1$p!#}c4bp+04ap+04`p!#}J/]p+04\p!wG$!#|z~!#|z8T!#|zA57!vn%D!vG,7!#|zM!#xT-hO2SDE!#ww1oO2SDF!#mB,V!#mB$DG!sL-53O2SDH!#mn3X!ss2lO2SDI!sG-e!#zc&DJ!su/5O2SDK!#nk9[!tO&L!s~,mO2SDM!sJ-!#z5$SDN!s|/1O2SDO!sv4_!ts2jO2SDP!sG-n!ts+Q!#|XEC!#z4%DR!sy,nO2SDS!sy-c!sy&!tk,2O2SDT!tk4d!tk2kO2SDU!sG-`!sp&O4SDV!sN%!#qe454O2SDW!#4?%XO2SDY!#|N:C1!u6&Z!st0DB!#rF-2QBY!sM&[!u</0O2SD\!u<4l!sR&]!u?,iO2SD^QC3!#|3'D!}%$WQ!#xx$V!#|3X<!#|6,!sG5<!%Xa$D`O1SD!$QH$D!$7h$D!3`3CSDd!#|P%Dd!#=C$e!#|P;!st$!%GF/!tA%f!sI&D!%F~$Dg!#|X%!#|q$!s/$!s?%hO4SDi!#|X%!v7'!#|X2<Q!#|P/Dj!vV'!#|P-DX!#Wo$Dk!#|H'mO1O3SDl!#|H,DmQ!#|H-DeO2SDn!#|H1BxO2QDn!#|H2De!#|H@!u>$O!z@$o!#|H-!s^$Do!#|H<DY!#|H+DhO3O3SDp!#|H+C^O2QDl!#|HVC3QD^!|h%D\QD]!{%/!tw$q!sO&DZQDMQD[!}b16O2SDrQDV!~kD!#6M%SDsQDFQDGO4QDHQ!#5C+!}a65!#pX&DtO!#|H2!#5J&!}J'D!sH$DNO4QDOQ!#4M$!#|H$X!$$+&x!#|H'W!#|H:DmO2SDu!#|H'DXf;Q=R!#uU:fX!#uJ%DvQDp!yg$f<!#uH4DvO!#|=+Dp!zJ$WQ5K!%Oq$DwO2SDxQDk!#{h%Dp!v&,DX!#F^%yO2SDz!ud'x!#|='!sS/!#|=$DYO!#G;$O2QDzQ@=!yT$c!yN$Q@>!sy'!#|=1Dy!te&!#K8$!tC%{O2SD|!#GT&|QDyQ@B!u2$L!#GT'!#|@$DWQDwQ5LQ=R!#V<%Dw!#|@-DuO1O;fO!#\m+DX!#|@'DX!#|@/D}eQD}!#|@1Dt!}s$O1SD~!#CT%nO1f>!#|@-Dtf<!wt?Y!wt&E0!#|5+nO1O1!$%:6E0!#|50E0!#|56D!$G#,!sq$!#|A:56!{3'E1f=!tt?Z!tt'2!s~&o!#}~8E2!#|6@E1!vP&!tp,o!tp%QE1Q@W!tT%!s?,!#|B4>!sG+50!#|BJ58!#|BE59!#|B,6MO3SE3eQE3!#|B:5:!v[+4!#7j$E5O2SE6!sT,E4!zr%E7!#|BKE5QE7!#b:bE4QE!4Hw&E4O2SE8!#g^,!#{Y1!sG%!%-B&E4!#eI$E:!#UU$E;!#eI$!sG/!#eI-E<Q@fQE9QE;!sJ0@gO2SE=!#eI'E9QE9!#eI%E9!#eI'!s=$!#eIEE:QE=!v5iE8!#{Y?E!&^7:4X!ug%>!$`E9[O1O2SE?QC!vV$@!#dt'E>O1SEA!yU$hQE?O1SEBQCVO2SECO2SED!#dt8E>QEA!x4'AO2QE@QEC!#dtJE?QE!$&6&EBO2QCUQC!4'+&CV!#dt'47O4QED!#dt[_!v4%E!#bp-EE!#dt~!#dt-L!#dt%EF!tN0FO1SEG!#dt;k!wq%H!sZ0H!#{4~!#{4~!#{4+AXO3SEI!#{%e!#4e$J!#{%KZO2SE!&oe$SEL!%>{,EK!#z~~!#z~~!#z~1E6!#z~C5<O2SEM!u|&N!#8c%O!#z~CA!#;[$SEP!s-&Q!#6z%R!sJ0!wZ%S!s-&T!#zsEEQQET!#64cPQES!$sYc1QA!$p1&A!}3$U!#zh-!#zsAEP!#zs'ESO2SEV!#<<JP!vZ&!sI-6MO1SEW!#zsd!uJ%!u?%EW!#<I%f0O4QEV!#<P0NO2SEX!x;&EN!#<P%Y!xT&Z!#<P%!sG-!#<P/[Q@fQEXQEZ!sJ0!#<P$\!#<P+XQEX!#<P&X!#<P+XQEX!#<PFYQE\!yBdNQEN!#9k&N!#zsAE[!#<X:Z!uo%]!#<X9]!#7e$^QCwO2SE_!#<X+]O1SE`Q!#<X%^O1SEaQCxO2SEbO2SEc!#<X9]QE`!u,'`O2QE_QEb!#<XK^QE!$'7&EaO2QCwQCx!#<X&x!#<X+9O4QEc!#<X[!&vw$Ed!#:T/d!#<X~!#<X-N!#<X&e!tN0eO1SEf!#<X;!&SA$Eg!sZ0gO!#zN~!#zN~EI!#zNjEJQ!#zNO\O2SEhO2QEhp+03P!#zN~!#zN~!#zN5ER!#zN/5!'Z@$A[!s2'!#zN&EPQ!#xa3!sG$!#zN/EieQEi!#zN+EMQ!#V<$A7O2O2QEOQ@BQEM!s9&!#zN/EO!sX&Dw!#zN@5>O2SEj!#P=$!#=J$k!tk67!tk'SElQEj!#zN+DwO2SEmQD0!#zN8En!#zN0Ek!tg$j!s_&o!#zN1EkQElO2SEp!sM&!#|^$SEq!#zN,!s3$!#zN+Ek!z?&=QEo!#?:%r!se&3=QDw!#ZM%SEs!#zN/EkQEo!#zN,EsQEr!vq$j!s[&!#zN2Ej!s[$pQEn!#zN'!u$$!s@$n!#zNC?O2SEt!#B4%uQEt!#zN&Evp+04`!#zN$Eu!wO&w!wF,8O1O1SExQEtQEn!#zN&EvQEu!#U;$Q6MfN!#zN,!sx&!#zN'EwO1QEx!#zN0a!#zN7@!#V<&!#[X%Ey!tV,!$fd$Ez!#zN0a!#zN$EyQEz!#zN2_!t&0AO2SE{!ux&|!ud$|!ud&}!t4,:!t4%~QE{QEn!#zN7E}O1QE~!#bO$_QE|!#zN<B!uF1!t5,;!t5$F0!#zQk!555C5!555@5!555$F!'[uS5!555$F2QF2p+05C!un$!w7$p!#yc&!#yr+dp!#yr&`!s:'5Dp+05=p+05<p!#{:351p+05!%R,$p!#zy/lp+04k!wJ%!#zQ~!#zQ8!555B5F!vn%3!vG,F!#zQM!#vW,57O2SF4!#uz05>O2SF5!#kK,F!#kK$F6!sL/BO2SF7!#kw3H!ss2;O2SF8!sG-U!#x\&F9!sN/DO2SF:!#lt9K!tO&;!sV,<O2SF<!sJ-M!sJ&=!s|/@O2SF>!sv4O!ts29O2SF!&Hw,!#oC%O4SF@!#zQEDr!sv2=O2SF!&Hi,DS!sv&!sI,AO2SFB!sp4T!sp2:O2SFC!sG-P!sp&O4SF!$$B$!#ok,BC!#42$FEO2SFF!#zA:Dq!vJ&G!sg0F1!#zA0DI!sM&H!t`/?O2SFI!sy4!$w_%FJ!sP,8O2SFKQDs!#zA'FLp+04fQ!#vi$e!$wN[!#zA6!#z#$O1SFMO1!s$ASFN!#z%%FNO2O3SFO!#z%;!st$!#z%0aO1SFP!sI&FPO!&BG,[!#y~%!%Qf%FQO4SFR!#y~%!ut'!#y~2!u;'?JO1SFSO1SF!'H7+2SFU!vK'!#z6-FEQ3h!4z\&FV!#z;&54O1O3SFW!#z;,FX!#z;/FOO2SFY!#z;1DjO2QFY!#z;2FO!#z;@!uS$O4O2SFZ!#z;-!s^$FZ!#z;<FF!#z;+FQO3SF[O3SF\!#z>+DWO2QFW!#z>VDsQF!#3:$QFIQF!$/B/CO2SF!%+D&FGQF<QFH!}R1!|L$^QFD!~XD!#6:%SF_QF5QF6O4QF7Q!#50+!#z>5D!#nT&F`!#z>3!#57&!}G'!5nQ$F=O4QF>Q!#4:$!#z>$g!#}z&j!#z>'f!#z>:FXO2SFa!#z>'FEf;Q4j!#sR1fgO3O2SFbQF\!y_$!#z36Fb!#z3,F\QFEQFV!#yK%F!69q'!z\$1[O2SFcO2SFdQFF!sK6!#yp$FFO2!|>%2QFdQ@=!y1$c!y'$Q@>!sq'!#yp1Fc!#5F%!#JZ$!sf%SFe!#Fs%FeQFcQ@B!#5h$!+Ez$!$w/+!s:$5LQ4!5BG&5L!#ym-FaO1O;f^!#[g+FE!#ym'FE!#ym/FfeQFf!#ym1F`!}R,O1SFg!#Bx%5!#yr2F`f<!wP6h!wP%h!#yg'55O!#yg9F!&o$$!#yg'FhO!#yg5Fg!#DM+!sq$!#yg;E!z\+if=!ti6i!ti%j!ss&6!#y\8FjO!#y\?Fi!v?/!tj,6!tj%QFi!#ya$4!t6-!#ya7!sG+7!#yaKG!#yaFH!#ya,1[O3SFkeQFk!#ya;I!vU+l!#7=-mO2SFn!sY,Fl!{}&o!#yfKFmQFo!#a,bFlQF!'U{&FlO2SFp!tu'Q1[!$w/Q4j!ti%O<SFq!#zL3!t,%r!|<'l!#dz$Fs!#US$Ft!#dz$!sG/!#dz-FuQ@fQFrQFt!sJ0@gO2SFv!#dz'FrQFr!#dz%Fr!#dz'!s=$!#dzEFsQFv!vsiFp!#zL?Fu!#dr:g!ug%w!#dr9!yX&xQEFO2SFy!#dr'FwO1SFz!z@$hQFxO1SF{QEGO2SF|O2SF}!#dr8FwQF!5L<&FzO2QFyQF|!#drJFxQF!%dO&F{O2QEFQE!&D$&EG!#dr+FO4QF}!#dr[n!v4%~!#bn-F~!#dr~!#dr-[O2O6SG0O2SG1!tQ/G1!tQ%!#dr65:!wq$G2!sW0!#^0$!$vZ~!$vZ~!$vZ$2O3SG3!#zLe1[O2SG4!#zLKiO2SG5!#6P$G6!#zL,G5!#zL~!#zL~!#zL1Fn!#zL8C\!#96,G7!&:/N5J!#9{&G8!sk/9!#\x$G!$2O%G;!sd,G8!wa&<!#b?$G=!#zSEG:QG!$1acG9QG<!skd8QG!5V#&G8O2SG>!#:u-Fq!#zXDG9!#zX'G<O2SG?!#=-IG9!v_'!sI-[O1SG@!#zXd!uO%!uD-G@!uD$!#z]%G?!$vR0\O2SGA!xE&C\!#<a$GB!x^&C!#<a$GAQC]O2SGDQ@fQGAQGCQ!s[/@gO2SGE!#<Q'GAQGA!#<Q%GA!#<Q'!s=$!#<QEGBQG!%8Jd\!{w$!#wO$\!#zMAGD!#<Y:iO2O2SG!'Iu94l!|6%GQEeO2SG!&8W+GFO1SG!&8W&GGO1SGJQEfO2SGKO2SGL!#<Y8GFQG!&8O&GIO2QGHQGK!#<YJGGQG!&8O&GJO2QEeQE!&X7&Ef!#<Y+HO4QGL!#<YZ50!v4%M!#:U/M!#<Y~!#<Y-!zI$NO6SGOO2SG!&7|/GPO1SG!'I5;5!&VS$G!'I5/GRO!#zS~!#zS~G3!#zSjG4!#zSPkO2SGSO2QGS!%wI$!#zS~!#zS~!#zS4G;!#zS0;O!#zS+;!#zS,G9Q!#xf'F0!#zG-GTeQGT!$uo,[Q!%Nt%!#Qq'2QG7Q@BQC[!s>/!#zQ/G7QC\!#zI6Cz!#=C%U!#=C-VQ!#zD4!8@W$2O1SGWQCz!#zD+5LO2QEm!#zA8GX!#zA0GVQGU!#z61GVQGWO2SGY!t`&!#|F$SGZ!#z6,!s3$!#z6+GV!#z6'GU!#>u%[!se'{O2SG\!#z-/!tF$!#z-,G\QG[!vS$z!$U$-!$uV-z!s[$YQGX!#z-'!tx$!s@$X!#z-CNO2SG]!v|&^QG]!#z-&G_p+04o!#z-$G^!w>/`!w5,?O1O1SGaQG]QGX!#z3&G_QG^!#Ue$Q6Mf]!#z3,!s}&!#z3'G`O1QGa!#z3/50!#z37O!#Vf&!#[v-Gb!t[,@!t[%c!#z8/50!#z8$GbQGc!#z82n!t/0PO2SGd!v&&e!un$e!un/f!t9,!5\+$GgQGdQGX!#z=7GfO1QGg!#bN$nQGe!#z=<Q!uP6!t:,B!#[/%1F!'Nl$Q>a!#z$F!'J5$GhO2SGiQ>b!#a^%2SGjO!'NE4!srA!'G9$GkO2SGl!'NP&SGm!t_&!#c+'GhQG!#]e$!sB&GQGh!z4$V!sN+f0O2SGnQ!so+!#b7$;QGi!#j3$!s1$QGiO3!wJ%hQ1[O2g01L_SGoQGh!#4@$!#dH0!sc$!tJ&@>!tW+6!'4+$QGiQF[O3SGpQ>rQGi!#dc&!'O@'GpQGi!'O@$!#~Ef!-jR$Gq!#~H?DQG!+yzS5U!#S}$rQGrp+05!t<$R!y[$p!#}<&!#}K+4p!#}K%!s'%!s:$Tp+05Mp+05!|,$Dp!#~k35@p+05?p+05>p!#~R/;!}s%!#}}~!#}}753!#}}B!5'n$G!vG-VO2SGt!#~$KF_!#o:+GO2SGu!#yT1NO2SGv!#o5,!#x@%Gw!sL/RO2SGx!#oa3!$x2%Gy!sP,KO2SGz!sJ-8!#|6&G{!sx/TO2SG|!#pa9!#|j$SG}!sV,LO2SG~!sJ-!%yo$SH0!s|/PO2SH1!sv4B!sR&!%t%+5IO2SH3!sJ-!%u<$SH4O4SH5!u$$H6!%w9I5F!%tw&H7!s;,MO2SH!$%-,F5!sJ&!$%+/QO2SH:!u%4!%tP%H!$$~,JO2SH!$$~,FC!vy'H=O4SH>!sQ%!#sw5S!#70%O2O2SH?!w<::!tA&@!sn&GlO2SH!$$R,F<!sH&B!u7/OO2SHC!st4>!sR&D!sP,HO2SHE!sJ-!$'[%HF!u<%G!#u1%56QFUp+055Q>Bf1!'U:M!s8755O1SHHO1O1SHI!#~A,HJO!#~R/O1SHK!#~T%HKO2O3SHLQ!'Tw-!%vf'1tQ!sd$!#~T/!t7%!sI'H!$y>$HNQFQO4SHO!'AZ&!ut$!yq;H7QHAQ!y8$H:QH=O4QH?Q!v8/!#~y2<Q!#~i/HP!vW5!'Kd$!#~<'HLO2SHQ!#~<1FUO2QHQ!#~<2HL!#~<@!uN$O4O2SHR!#~<-!s^$HR!su$!'Jx%!#z&%!'JnCHFQH!%/&%HCQH!'P--5SO2SH!%'M&H@QG~QHBO4SHT!sL/UO2SHUQH>O4SHV!}{B!#5i%SHWQ?`QGwO4QGxQ!#4\+!|^6!'9S'H!$gW$HY!s{0!#4f&!s`&Gs!sK%ZQH0O4QH1QH5O4SH[!xC'7Q!w|%6Q>Bf2!'K7-pB!'K2+QGlQF[O3QGlf0O5!#Al'g01a<SH\!#AC%!'iF-24O1SH]O1SH^!$,m%H^!zU%_O2SH`!#Ai5Q5K!yn$!$HD%SHa!#AP'Hb!#AP21[QH!$$R$H!+M6$;QHa!#@~'HaQHaO3e!#@d2!{%&[O2SHcO2SHd!sl'@>!sy+!#@r&H\!$+T+H_O3O3SHeQ>r!s?$c!s9%!#@}&HeQHa!#@}l!5BEC5EQG!+|eKGtO6SHfQHfp!#@>&!#@u+!#@f+3p!%;-%!#A+$!#A1+Up+05Np!#@u&Ep!#@uR!5Ap~!5Ap95!5ApB5!5Ap$Hg!|@$0!s8%2SHh!#@p3!}~;HWQHZ!}m0SHiQHYQ!|nC!#9EE<!#9E5!s%2H]!#95-j!#9H4k!s95l!#9[&l!}B%m!#9[/H!#9[-k!#9[0[!sA-!#Mh$3QH_O4SHn!#9U0!vK-!v+%!#4N7HaO2SHo!#4F/!vS,!#9`2!#9c$SO1SHp!uC,qO2SHr!v}5!#9k2mO2SHs!#9k1HPO2QHs!#9k3m!#9kAn!#9k't!#9k/mO1QHt!#9kW4QH!'\J%H1QH2O4Q!#Eu'G}QH8!vC$!#9[-VO2SHu!zJ3Gv!zJ0!$8MC!#;0%SHv!#9&/Hg!#6T$DO4QHSQ!#:}+!#:+5UO2SH!'U+%HxO!$8`2H7Q?`!#?9/!xQ'8Q!x#%7Q>Bf3!#9n5HeQHaf0O5g05Gc!#g]$!6%[%!#4G$5f2QHXp+01!&}W:51!#;C$y!#k@8!$[P$SHz!#gj%HfO2SH{O2SH|!#kK'HyO1SH}Q!#kK$HzO1SH~!s1${O1SI0O2SI1O2SI2!#kS8HyQH!&c3&H}O2QH|QI1!#kSJHzQH!6NH&H~O2QH{QI0!s7&I0!#kS+PO4QI2!#kS[8!vG$I3!#iI-I3O1SI4!#kV~!#kV+eO2SI5O6O2SI6!tT06O!$%1<D!x/$I7!sW07O!#kPD!+5_U!s%+!6$j4v!6$4+!6@J2!s6&4!6@Z/4O2f4!6$7-O4O4SI8!+WVf!6?f'<!6?f$I9O1SI:O2SI;!+Wq2!6#^%2SI<!&}n&I=Q!5~,e:Q>4O3SI>Q53QI!6=ZP!s[%!uD%I<Q>TO3SI?!#nV'!5~>Pp4__x!+3I$p!x301NQ3=f3!+Y:$2!~L%5Jf!2PP%5kQ3=f4!#5,$I@!#o4,!#o:0!5~9-pf!{/$Q!#5r'!5_j$<!5~K,5P!,Fs$mp+041!5~>&!s+$!#oT~!#oTuQ1;Q1Yg05I=!#3M-!vg$n!s50Hx!v/%!'SU%1f7!#lE$1Y!$#$%!#9D-VO2SIA!w=&B!s_&!z_$!/_e%ICQIA!#4Z$DO1SIEQ4^QIDf1g05JV!sx6WO2SIF!#g1$!su%!sc$!-Gg%IG!6;8&5mg05K0QIGO1!s3%LO!uP/4O2SIHQ!s_$!sE$Mh!u`/!sE$I!sE$g05OCQ!s3&!s$%!#:=/IHO2SIJ!#:197!}F%K!#6EY!7yS$I!v^$MO2SIN!#:g'IJO1SIO!#:g%IKO1SIP!s1$MO1SIQO2SIRO2SI!&4K9IJQIO!#9p&OO2QINQI!&4KKIKQI!&51&IPO2QIMQI!%vD&I!&4K+4SO4SITQI!&4N[5;O2SIUO2SIVO1SIW!#8i,V!v|%X!#:p~!#:p&!-FJ$IYO2SIZO1SI[!tW-Z!tW%\!#:v9G!sE%]O1SI^!s]-!%$$$I_!#:|z!#:y9w!6;QC!&ph^4!#9r'`!sVB4QAR!&p`/!#:I_!+K]&C!$%3%!#;K'!s}+!uK:!tvI!su+!#:TR!wU,!&r]&f1O2Q3Q!'br%!$Ty%f1Q3?!69l&!#5N%f!$P&%3!sV%3f4O2!#:[Bf0Q3@!#5r%QO!7A$+66O2SIafOp+03lO!+l:$!#:K~!#:K{O3O1i2q4Hin'!w%$qQIEeQ=1O4g05Pe!#}c2IBQIA!#}K&IbQICO2e!#K^%5!s+$4f4O:!,0h,51f2O3g05R=Q1L!sv3HxQHw!sv+cQ!69o2!#3`IHhO6O3SIdp+056f3f6f5g05S]!t;$dQ!6;h$5n!#:-%Q1NQIAQ!6;D$!u+$UQ1dg05T=SIeQIbQ5oQ1OQ5n!sJ%3!sJ+!9SZ'!sy05!sy&F!sy&QIe!$%<>XO2SIf!#<g$If!ut&!6=/+1O3SI!+o%$g!s9,QI!1y5,f0!tT0!sN'!t=+!,;T$SIhO3p!%SJ%1NQEK!t3+QIhO!$ba$Ag!sk&!|1%JO!$[|0[O2SI!+LR%I!39p%Iif!#=R$4^!#=U%I3!#=J9;!#7<$kQGPO2SI!/A5%I4!#<Y&kO1SImQGQO2SInO2SIo!#<Q93!s\$!#;Z$4O2QIlQIn!#<QKkQIm!sd'mO2QGPQG!#<Q&G!#<Q,WO4QIo!#<N[?O2SIpO2SIq!#N6/qO!$<j~!$<j,!-E;$IrO2SI!'hq/Is!#P:=K!wl%t!sW0tO!$<ds!wi,!6RA/!6k=$!6kZ'nQ4oO3O3!6RW1!#<m'!#OsD!'-a9!#:8B!#NO/!#NG@<!'-?/SIu!#<`D!#PM,!tnW!+aa+!,%Z':!vD$53Q!#Oj'QIu!#<AR!#Og5!~n$f1!6Ns%f2!#<I/4!6dv+!#3>,1Of3!~s&I!%Y5$f4!s6%!#P,LX!#<N+:O2SIvfPfQfOp+044!#Ow~!#Ow~212PQ=1O4!#8a5IjQIi!#8L2!#7i+2f1O4SIwO3SIx!#8\-QIwO3QIxO2O3ei2r3Hx!,@l$r!s+$!,@r%!#AH$n200112\01012112j12j!#==$QIdp+03=O6g05U[QIcQIdO2eO8g05W9Q1LQ!#<='O4g05!9#N'!#nUz,4H!si$4Hzrip!#p|&!s'$7f4QGq!y;$p!8&k%4of0OH!#p>~!#p>-5!tO$!#6f+XO2OBg05Z!#p%$p!#rf&!t|%!vU$p+058p+054QILf5!u-$f8f7fBf2f6Q!#O/LIWQ!#NUOI[QI\QI^Q!#L{y!$MK3!,8[C!,7kK!#5:'!'=y%!#Lo'!,7kO>!$Ix%f!'Jv$f!,7Z:Iap!#x@%40!$M6~!$M6~212Pp!8-A%3@OBg00PNSIy!zUIQILp!#{#&6f5O<f0Q!sb%Xp+05V!sX1!sg$9!sv$!#@#SZ!#@#$zQIz!t_,f6O<Q!9v?&!t'+8f7QG!+k655!+6M&SI!/IK$!uW%7O7!sj$!93C%!sl+!s'+:f!u/$Yg05[YSI|!,:0%8Q1Lf7!#P0%!#Ku+6f7!$Ma$39!sG$!t1$QI{O!6:d$!,aI=57!#JI'0QG!/bW%!9F~1!tm$O1!s\/6O2SI}!sT,!9>//!sV+n!sV1!4_U%!#^x+}O2!#HQ99O1O2QG!$R3$!$P1$4rQ1mO1SJ0QI~Q!ss+!$PJ$;!t80J1QJ1!sF$g05]9SJ2!#N_0I}QI}QG!ug$6Q1Uf7O1!#`j&!s$1!-&8e5!/nUC5!/nU@5!/nU$J!,o&S5!/nU$J4QJ!|;$Z!yh$p!|7'!y~%p!z:';p!|<'!|A,[p!$,4/Kp+05Jp+05Ip+05Hp+05Gp+05Fp!$+s9!/nU~!/nU95!/nUB5!/nU$GN!,3W0!#}iA9QGv!#}i%UQH7!#}S-YO2SJ5!#|{3!$@/%J6QGxQH;!#~/0[O2SJ7!#}]8G~!s`&8QHSQH@!s^/WO2SJ!+hN&HvQH1QHD!#sw$!#~[B!$F{$SJ!+\p0J!#SX$G}!t4/XO2SJ!sh5!$$b$SJ<QH:QH!%D0,!sr&E!9R=$!uK9z!sc&=QHoQGyO4Q!$%#'HWQHCQGw!#v9&p+05=!$#6%<Q>Bf8!$#6,!9v/'p!zs':f9QG!06f&Ij!#6e$!{N$9!#6e3!$Mz'!s'%=f!{g$\Q!#6`0:!#6`39f:!#6`-!s\$:Q3=QEh!$FL$!#6hD:O2SJ>!#6k'!~'S^!~'%?!#7I;<!#7I09O2SJ@!#7I=<!#7I0!sV$A!#7I1J@!#7I$GR!#U2%J?!#5o&\Q1VQJ0QJAQ!s]+!#732!sz$BQJ!9xW%!#7-2J@!s%$?QJ?!#7-$:!#7-<!x40!$9>+!s'$>f!x;$]!x42;!x44:f;!x4/!xv%!#=E/]!$Kd&!x>:IU!x/\_!x/%C!x/<=O1QJ>!wx>=!wx1!yg$D!wx3>!#<C;=O1O!9SR&JC!x64DQ!ss+!x63!t8$EQJE!x6:>!s%$CQJC!x6%;!x69!#<<f!/ivC5!/iv@5!/iv$J!8<_S5!/iv$JGQJGp+05^!yE$p+05\p!zG+p!z['?p!#3n0p+05_p!#<i&W!tv%!$Az/Lp!#<PC!/iv~!/iv95!/ivB5!/iv05!/iv0!#<FD;QGx!#<F$J5QJ!%Z1/]O2SJ!&U\3!#<u%SJIQHuQH7!#<F0_O2SJJ!#;H9!&QA%JKQJ9QHvO4Q!#<q'J8QG|QH@!#<9H!$WD%J!&Gf0JF!{K$J!+}]-5\O2SJ!&VJ&J:QHUQG}!#<$3!#41-^!$Xo,!tN:!$Yc$SJNQHoQH!'Vw-5ZO2SJ!&W<&J=QHSQGy!#<G-A!#<G%@Q>Bf<!#<G2!#6b+!$I++!s'$@f!{&%!#6b1>!#6b3=f>!#6b-!sh%!uW0`!#6bA!#:c,>O2SJP!#6q[b!}i%Q!#6q;@!#;z0=O2SJR!#7$=@!#7$0!sV$S!#7$2R!#7$;!:Bj-JQ!#7$3SQ!ss+!#7$2!t8$TQJT!#7$9R!s%$QQJQ!#7$$>!#7$:!x#'?!x#4>f?!x#/!xn$?!x#0a!#;cBp!wp\!:?3$JU!wp<AO1QJP!wa>A!wa1!yP$V!wa3P!wa<A!wa/U!wa4VQ!ss+!wa3!t8$WQJW!wa:P!s%$UQJU!wa%?!wa7!#;af!/f@C5S!sgA!/f@$JX!x+T!/f@$JYQJYp+05b!yC$p+05`p!$U[&!$Uj+Cp!#3d&?!s:+cp!#<6&[p!$q%4Pp!#;uC!/f@~!/f@95!/f@B5!/f@$I5!#;WO7QH!$o~%JHQJI!#8&-aO2SJZ!#8\2!#<-%SJ[QJOQJ6!#;W0cO2SJ\!#9>8G|!s`&]QJ7QJ8O4Q!#<&'JKQJ;QHv!#;WH!'ZP%J^!#;W0X!{A$J:!t_/`O2SJ!'h/&JLQJ5QJ<!#;W?b!#;WD!%nO$SJ`QHoQJ!%pB/^O2SJa!t>'NQJ9QHW!#;W-E!#;W%DQ>Bf@!#;W0!#6'%A!#6'3AfB!#6'-!{D$B!u+0d!#;+LBO2SJb!#6:[!:E-$Jc!#6:;D!#;+0AO2SJd!#6I=D!#6I0!sV$e!#6I2d!#6I$I!+1n&Jc!#633eQ!s]+!#632!sz$fQJf!#639d!s%$cQJc!#63$B!#638!wZ0BfC!wZ/Cp+05C!wZ0e!wZMC!#dF,!wWS!'wM$Jg!wW<EO1QJb!wH>E!wH1!y7$h!wH3b!#:k;E!#:k-g!w^4hQJh!w^:!t8$iQJi!w^:b!s%$gQJg!w^%C!w^5!#:if!/bQC5!/bQ@5!'xa$JjQIYQIYp+05f!xo$p+05dp!#c/&!#c>+Gp!#:8&C!s:+gp!#:`&_p!#Ns&Vp!#n]&!vM$!#:G@!/as~!/as95!/asB5!/as05i!#NnPJ6QJ!&#U%JZQJ!&wT/eO2SJk!#7B3!$u%%JlQJaQJI!#:=0gO2SJm!#7|8J;!s`&nQJJQJKO4Q!#:h'J]QJMQJ8!#:=GJ!%${%Jo!#:=0!%4:$JL!t_/dO2SJp!t4'^QJHQJ:!#:=?f!#:=CJ!'|+$SJqQHoQJ!'#+/bO2SJr!t>'`QJ7QJ=!#:=-I!#:=%HQ>BfD!#:=1!#5T,DfE!#5T-!{A$F!tw0h!#5TLFO2SJs!#5W[!:M7$Jt!#5W;H!#:00EO2SJu!#5f=H!#5f0!sV$v!#5f2u!#5f;!:MX-Jt!#5f3vQ!ss+!#5f2!t8$wQJw!#5f9u!s%$tQJt!#5f$F!#5f6!wZ'Gp+05GQG6!wHFG!#9v]!:M}$Jx!wE<IO1QJs!w6>I!w61!x}$y!w63s!w6<I!w6/x!w64yQ!ss+!w63!t8$zQJz!w6:s!s%$xQJx!w6%G!w63!#9tf!/^nC5!/^n@5!/^n$J{QIrQI!}t$jp+05ip+05hp!#`g&!#`v+Kp!#9y&G!s:+kp!#:I&cp!#M-&!#wh1!#:0@!/^8~!/^895!/^8B5!/^805m!#9tQIQJa!#9t%kQJl!#6G-iO2SJ|!#6y3!#:K$SJ}QJrQJ!'&X1kO2SJ~!#7[9!&<0%K0QJ\QJ]O4Q!#:G'JnQJ_QJK!#9tH!&>B$SK1!#9t0!,Kz$J!+6<-5hO2SK!#9<&JoQJZQJL!#9t?j!#9tD!%<m%K3QHoQJ`!t>/fO2SK!,dP&JqQJJQJN!#9t-M!#9t%LQ>BfH!#M329Q1Lf!zl$IQ3=QGS!#9VJJO2SK5!#57[nO2O6SK6!#57;L!#9V0IO2SK7!#5F=L!#5F0!sV$8!#5F1K7!#5F;L!#5F,K6!#5F2K8Q!ss+!#5F2!t8$9QK9!#5F8K7!s%$6QK6!#5F$J!#5F4!w1BK!#9?]!982$K:!w-<MO1QK5!vw>M!vw1!xf$;!vw35!vw<M!vw/:!vw4;Q!ss+!vw3!t8$<QK<!vw:5!s%$:QK:!vw%K!vw1!#9=e6!/]-C5!/]-@6!/]-$K=!w~S6!/]-$K>QK>!|=$p+05mp+05lp!#^y&!#_0+Op!#9x&K!s:+op!#:H&gp!#Ln&!#uG1!#:/@!/]-~!/]-95!/]-B6!/]-061O2SK?!#9vO[QJ!&LK%J|QJ!$/Z/mO2SK!,no3!#:M%SKAQK4QJl!#9v0oO2SKB!#7]9!'J#$SKCQJmQJnO4Q!#:I'K0QJpQJ]!#9vHZ!so&!&M60K!5T9$Jo!t_/lO2SK!%LD&K1QJkQJ^!#9v?n!#9vDJ!tN&FQHoQJq!t>/jO2SK!,oU&K3QJ\QJ`!#9v-Q!#9v%PQ>BfL!#Ll2!#5N>MO2SKH!#5QRK?O!#9L<PO1QKH!#5D=P!#5D0!tQ$I!#5D2H!#5D;!:^kZp+062!~Q%J!#5z3IQ!tQ+!#5z2!tn$KQKK!#5z9H!s%$JQKJ!#5z$N!#5z2!vD8Q!#<j0NO2SKL!vS>Q!vS1!sV$M!vS3L!vS<Q!vS^!9A:$KN!vS4MQ!tQ+!vS3!tn$OQKO!vS:L!s%$NQKN!vS%O!vS/!#9Mf!/^[C5!/^[@64!#9M$P!vMT!/^[$KQQKQ!z1$p+061p+060p!#^;&!#^J+Sp!#9R&O!s:'63p!#9z&kp!#LG&!#s31!#9a@!/^[~!/^[95!/^[B6!/^[065!#LBQlQK!&bQ%K@QKA!#5u,!#:@$R!#6O3!#9y$SKSQKGQJ}!#9J/63O2SKT!#719p!s`&UQJ~QK0O4Q!#9u'KCQK2QJn!#9JHk!so&!'[&0K!4eF$K1!t_/0O2SKW!t4'DQJ|QJo!#9J>62!#9JD!&_F%KXQHoQK3!#9J-nO2SK!%JC&KFQJmQJq!#9J-U!#9J%TQ>BfP!#9J2!#5#4S!#5#0!&]x$!#4|:T!#4|0QO2SKZ!#4|1!ss-!sF$[!#53;T!#53]!'ho$K\!#533ZQ!t`+!#532!t]$]QK]!#539[!s%$\QK\!#53$R!#530!v2:U!v21RO2SK^!v2=!sF$_!v2<U!v2^!9HM$K`!v24^Q!t`+!v23!t]$aQKa!v2:_!s%$`QK`!v2%S!v2,!#8=f!/cDC5!/cD@6!/cD$K!vKU!/cD$KcQKc!yf$p+065p+06!|T$!v:$!#\k+Wp!#8B&S!s:'67p!#8j&op!#Ji&!#q=1!#8Q@!/cD~!/cD95!/cDB6!/cD069!#8=Q}QK!-3#%KRQKS!#6$-5O2SK!+hc3!#8l%SKeQKYQKA!#8=07O2SKf!#5|8K!%r#%KgQKBQKCO4Q!#8h'KUQKEQK0!#8=H!$+W%Kh!#8=0!&d,$K!%iL-64O2SKi!t4'VQK@QK1!#8=6Ia!#83Bm!tD&jQHoQK!-6J-62O2SK!#sr&KXQJ~QK3!#83-Y!#83%XQ>BfT!#835!#4T3W!#4T0T!#85'!#4Q5UO2SKl!#4Q;X!#4Q]:!}+%m!#4Q2!ti-!tL$nQKn!#4`9!sF$oQKo!#4`9l!s%$mQKm!#4`$V!#4`-!ug9VO2SKp!ug<Y!ug^!9O9$Kq!ug>!tL$rQKr!ug:!sF$sQKs!ug:p!s%$qQKq!ug%W!ug'!#7Gf!4@wC5!/i&@6!/i&$K!-U4S6!/i&$KuQKu!yP$p+069p+068p!#Z0&!#Z?+[p!#7L&W!s:'6!}g%p!#Hh&kp!#nh4!#7[@!/i&~!/i&95!/i&B6!/i&06=O2SKv!#7JNKAQK!'yF$QKdQKe!#4#-9O2SKw!#4Y2!#7y%SKxQKkQKS!#7J0;O2SKy!#5;8K!%db%KzQKTQKUO4Q!#7u'KgQKWQKC!#7JGK!+{'$SK{!#7J0!'qm$KV!t_/8O2SK!#p:&KhQKRQKD!#7J7v!#7JB!$h:%K}QHoQKX!t4/6O2SK!#]I'jQKBQKF!#7J-]!#7J%\Q>BfX!#7J2!#445!$>N$!#418[!#41TKvO6!#3|=YO2SL0QL0!#3|9!sF$1QL1!#3|8!u--!sP$2QL!:?iS6>!~A$L3QL3!#4i$Z!#4i+!u%6ZO2SL4QL4!u%:!sF$5QL5!u%D!sP$6QL!:27S6!/l[$L7QL7!u%%!w`$!#6jh!4/$C5!4/$@6!4/$$L8!uLT!4/$$L9QL9!w^$p+06=p+06<p!#WM&!#W\+_p!#6o&[!s:'6?p!#7?%67p!#G8&!#k_1!#6~@!4/$~!4/$95!4/$B6!4/$06A!#G3PKSQK!#VH$QKwQKx!#3D-=O2SL!&8Z3!#7>%SL;QK~QKe!#6g0?O2SL<!#5v9W!s`&=QKfQKgO4Q!#7:'KzQKiQKU!#6gHR!so&!&9Z0L!7]p$Kh!t_/<O2SL!u|'K{QKdQKVO!#XJ>>!#XJCK!&=X%L@QHoQKj!t>/:O2SL!&:D&K}QKTQKX!#6q-a!#6q%`Q>Bf\!#6q2!#3U2\O2SLBQLB!#3U9]O2SLCQLC!#3UC!sP$DQL!/47S6B!}/%EQLE!#3U$^!#3U&!t_6^O2SLFQLF!t_D!sP$GQL!7ZNS6C!t_%HQLH!t_%_!#9p$!#54d!3tYC6!3tY@6!3tY$L!6?1S6!3tY$LJQLJ!w:$!~&$p+06@p!#TD&!#TS+cp!#59&_!s:'6Cp!#5a%!#E&$3p!#gF4!#5H@!3tY~!3tY95!3tYB6!3tY06E!#54QeQK!#AU$QL:QL;!}_/AO2SLK!~94!#e,%LLQLAQKx!#540CO2SLM!~s:i!s`&NQKyQKzO4Q!#5_'L=QK|QKg!#54H!+C%$SLO!#540!18G$K!&K~-6@O2SL!+E1&L>QKwQKh!#54?B!#54D!'I%$SLQQHoQK!#|Q-6>O2SL!#j,&L@QKfQKj!#54-e!#54%dQ>Bf`!#544!#330`O2SLSQLS!#33CaO2SLTQL!2@oS6!/`-$LUQL!$f<%b!#33$!t=@bO2SLVQLV!t=TG!t=%WQLW!t=%cO!0<Lf6!3bLC6!/NK@6!/NK$L!$gAS6!0+y$LYQLY!vn$!}>$p+06Dp!#QE&!#QT+gp!#4M&c!s:'6Gp!#4u%!#B`$7p!#cQ3!#4\A!/O%~!/O%95!/O%B6!3bL06IO2SLZ!#4KOxQL!,P~%LKQL!$Qz-6EO2SL[!}P4!#OQ%L\QLRQL!%9G06GO2SL]!~2:!#au%L^QL<QL=O4Q!#4v'LNQL?QKz!#4KHw!so&!-fH0L!#O~$L>!t_/DO2SL!,P0&LOQL:QK{!#4K?F!#4KDf!tN&aQHoQL!%;`-6BO2SLb!t>'QQKyQK}!#4K-i!#4K%hQ>Bfd!#4K1!~l>dO2SLcQLc!|JKLZO6SLdQLd!~b%fO1g05^Z!sx%!&:R&ffgfdO5g05`<f!7Dd$g05a[SLeQ1Lfhg05c3SLf!-gh%@!%;#%g05d[SLgO2O1!|#'O3SLhO4Q1\Q!sc&QLg!s^5fJ!s[3i!s[0g05g]SLj!s`5i=SLk!sc3lO4!t=,kQ!/]v&PQSLm!xL&!-qr+!s`0n!0Yf%!#5oeP!#5oC!8}$@6!8}$$L!0UrS!+Iu$SLpQLpp+06Kp+06J!~j$p!#PO&!#B<+lp!#P^&h!s:'6Lp!#6I-!#CC,!#a~0!#60;5!8}2~!8}295k!#5oB!;:Z06N!#C9PL@QL!%G^$!~7,FO2SLqQLa!s;/JO2SLr!~~4y!~~&sQLMQLQ!#5y0LO2SLt!#3`8L!%21%LuQL`QLO!s^/HO2SL!&he&L_QLKQL>!#6-GL!#Qa&w!#6-0!%vo$L\!t4/IO2SL!&iM3!#8r%SLyQLbQL!$PZ?6K!#6?CL!&h$%LzQHoQLNO4Q!#9''L^QLPQL!$cC/n!#62%mQ>Bfi!#621!~[%jQLfQ!#4,0kQLgQ!#3c0kQLjQ!#39,kQLkQ!~g,!sM'l!s`5l!s`2l!s`,!#3Gf!;?cC6!;?c@6!9%Q$L!2&-S6!;?c$L|QL|p+06O!|=$p+06Mp!#Nb&!#A;'!#AJ$l!s'+!s:$Pp!#3t%6Hp!#BB/!#^[0!#3[;5k!#3G~!#3G9o!#3GB!;@A06R!#3GQQQL!$[?$QLrQLs!|p/NO2SL}!{y4!%TV%L~QL]QLa!#3:0PO2SM0!|[:!&mI%M1QLvQL_O4Q!#3e'LuQL[QLO!#3,Hb!so&2!#3,0!$\P$Ly!t_/MO2SM!&s2&LwQLqQL\!~t@O!~tE!'q<$SM4!~t$!$]h-6KO2SM!%X'&LzQL`QL!$\P-62!#3%$61Q>Bfm!#3%7n!~45o!~42o!~4/!sK'p!sK2p!sK'!~Wg!&~~$M6!~Z@!;DQ@6!'';$M!9$IS6!'#I$M8QM!}D$!{_%p+06Qp!#Lt&!#M'+!w,$0!s'+!s:$Tp!#3/%!#?,$Dp!#[J&!#\%0!~n<5!'#I~!'#I96!'#IB6!;D{06V!~ZRaQL!,r_%L}QL~!{,/RO2SM9!{_4!$gJ%M:QM5QLs!~Z1TO2SM!}i;!+y,%M<QLtQLuO4Q!#3,'M1QLx!~n$!~ZG!'z[%M=!}w0M!+8L$L!'%0-6QO2SM!'~=&M2QLr!~{$!~Z>S!~ZE!+x@$SM?!~Z$z!t>/OO2SM!$Xa&M4QLv!~{$!~Z,6!~Z&5Q>Bfq!~Z8r!}z2s!}z'g05jl!#M%/63ftQM6Q5xfqp+02I!<&Y%5lISMAQ1L!sE'O4g00[JSMB!s;0!#3A$!sP%u!z#A!;H<$M!0P4$Q!sn%uQ!s6'!#3de!8ga$MD!#3d?I!sjAZ!sj%!5j:S6!%tf$MFQM!vu$Xp+06W!|_$p!#Ji&!#Jx+9p!#Jx&5!s:+Yp!#4>/!#?J+Gp!#[J3!#3}74!#3d~!#3d98!#3dB[!vn%G!vG,[!#3gQzQLt!#Kd1SO2SMHQM?!s;/WO2SM!+,'3L!%W`%MJQM0QM4!#3t0YO2SM!,,{9L!$P@%MLQM>QM!tO0UO2SM!#Zl&M=QL}QLw!#4%GM!%/}%MN!#4%0!4M5$M!%C<-6VO2SM!,-k3!#6m%SMPQM@QL~!#4:?X!#4:D!%FH%MQQHoQM1O4Q!#6~'M<QM3QLu!#4,-;!#4,%:Q>Bfv!#4,1!~f%wQMG!~C/x!y9A\O4!0]8%g05m]!#4M08fyQMDQ5xfvp+02NO8Q1\!0@h%M!:{A/!sL$O2SMRQ!:qj/68O!:qj$O!&9?&MRQ5BO!&bC$N!sl$O!$,4'!9CGD6^!{9%S!tK0S!tK&T!tK29!tK4T!tK0SO!$<Bk!8Kg$MU!#5U?N!sjA_!sj%!#kKT!%k/$MWQMWp+06]!xG$p+06[p!#L|&!#AC+>p!#M3&:!s:+^p!#6//!#NS'!#BJ$!#[00!#5n79!#5U~!#5U9=!#5UB!%io$MX!vG,`!#5UPM1QM>!#5U1XO2SMYQMQ!s;/\O2SM!%Q^3M!%y5%M[QMMQM<!#5U0^O2SM!%Q^9M!$;a%M]QMOQMP!s^/ZO2SM^!tp'NQMHQM:!#5UH0!s|&!#iC0M!/B=$M!+5|-6[O2SM!/Z$12!#8[&SMaQM;QM?!#5U?]!#5UD}!su&bQHoQM=O4Q!#8_'MLQM9QM2!#5U-@!#5U%?Q>Bf{!%'b2!#4E$X!~x-!y5A!8W[$Mc!#3C%d!#3C1<!#3C3d!#3C/!%Od-!#45$U!sp&e!sp2=!sp4e!sp0U!#43jf!uH%f!#43?R!sjAc!sj%!1[aS6!%cW$MhQMh!v|$p+06`p+06_p!#NU&!#Ae+Bp!#48&>!s:+bp!#4`&Zp!#Bl/Pp!#[t3!#4G7=!#43~!#439A!#43B!%bA$Mi!vG,d!#43Q<QM!#[#%MZQM!%KG-6`O2SMj!~F4!#4b%MKQM!#g81bO2SMk!~}:!%7]%MlQM^QMNO4Q!#4N'M]QMIQMP!#3nH;!so&m!#3n0!'/|$M!#iM/_O2SM!-B{&M_QMYQMJ!#3]?a!#3]CM!%KD%MoQHoQM!#y`/]O2SM!%L\&MbQMOQM!#g#-6D!#3j%C!/fr$1!%^^2!~J&i!~J$!~G2?!~G3!#41B!8;{$Mq!ss%!~r/qO!=3t$aFSMr!'1Y$Mf!'7u/20!'7m'Ms!tb$f!/9Q$Mtf9!'2-96!&y1$Mu!$KY86!'+}$M!-+=Y6fO!+nA$MwO2SM!6f;%3hQMuO1SMyQ!&aE$MvO1SMz!s1$wO1SM{O2SM|O2SM!+4i9MuQM!:ZB&MyO2QMxQM!+4iKMvQM!+5O&MzO2QMwQM!+4z&M{!&aM'5`O4SM~QM!+4l[6H!v}$N0O1SN!&_L,!s7%!sA$3!&aV~!&aV%75O2SN4!wQ$N5O1SN6!tZ-5!xR$N7!&a\86!-hV$N8O1SN9!s]-!:4Y$N:!0AW~!0AW$!0AMK:!'/N+5:Q@zO3SN!&`h'!0A2DNf0!-}}$!-w2$!&PE$!#7uA7!+cQ$N<!0A:~!0A:~212Pg01=aSN=QMtQ6MQ!{YMN1Q!{#PN6QN7QN9Q!yMt!0G{3!'8Y$!yOJ2QARQAX!yAB!0l1&MO2f!-jA$<SN!:HN$!x_lSN!&xQ~!&xQ/!#F#%1[Q3A!xh%O2SN!6S]%N@!+sT%!#9/:!/>l$NA!#9/9E!~|%B!#9/Yg!#9/%NCO2SND!#9/'NAO1SNE!#9/%NBO1SNF!s1$CO1SNGO2SNHO2SNI!#9/8NAQNE!#88%NEO2QNDQNH!#9/JNBQNF!sd'FO2QNCQN!+Fr&N!+Fr+5aO4SNJQNI!#9/[!-B+$NKO1SNL!#6t,!&qj$NM!#9+~!#9+&6!wK'NO1SNO!tT-!/BX$NP!#9%9U!sE%QO1SNR!s]-Q!s>%S!~ZYg01?mSNT!#A{B7!16q$NU!#A4$N!+$m%!tU%NV!s1+!{V%!'4{'A!s~DC!s~%X!/5'$!|,%!&oN-f2!0vV$NYQ4[f5!s3&ZQ={f8!s3&[Q=vf;!s3&\!+3X+!&e6W!/^:]4!#5A'!/^:84O6SN]O7SN^!&fBO9!{p$;Q>4O3!:H\,}O1SN_O2SN`O3QAR!&fq,!sJ$MsO2O3SNa!&fvO!s+$!:Ds-!#4~%f!y|$bf!|P$cQ!9}K$1O!&gA$!y&%df2O2QN_O2!s<%MsO2SNe!&gX6!s+$Q!#VN$!y;FG!y;%f!y;,SNg!z@%NgQNffPO!:E'$<i2s!0xi%!#>y$s!s+$!#8\$!#8n$!#9$$!#9:R!sn%!+6c~!+6c2[!#>q~!#>q{!+=_W!#?-E!&~^+Nh!+SmN!#F%'SNi!{gCSNjQ1GQ6o!#5,&d!zy1SNkf0QN<p!-td$!sa$!'9`~!'9`|8g01CKSNlQ1L!']0%=g01DbSNmQMt!'fo&4O1O1SNnO2Q25O2Q4dQ!<Th%!8+<$SNoQ29Q1DO1O3SNpO4g01EBSNq!s~&DQ3=QNm!#TPC!8R^$!~;$!t<+SNrQNpQ4jQ4!:r^$f0Q=WQ1o!s6'!s-'O2SNs!wy$!0<O%!$IU'SNt!#@@8!sh'!sX'!#?S$!s^-u!sI4NuO<SNvQ!#?hLNLQ!#?9ONOQNPQNRQ!#=bZ!#I>y1!v:2w!|f$w!#INBNt!#IF+x!s/$!|4~!|4x4Q1oQ1q!zA-O!%#0$DQNp!#Dy$yeO8Q1VQ1BQ>8O1SNzg01HjSN{!{h,W!{k$rQ!+=9-!sv'4Q1JQ>8!+rX%!z2'!,mF$4jQNp!,mG%N|O3Q<~Q1GQ!+>@$!|cFh!|c8!+a]$!xA$VQNzQ!tx+FQ3Wf0!tj0N|!%]~%jf0QN}QGoQN}!+<2$!sb1EQ3W!sA$!sc2!+=`$g01M@SN~!u$Di!u$+SO0!:$J%NnO2!=6+%!#?s,0O2!5:w$f0!:4<+!#`C%~O1O1SO3O1SO4O2SO5O!'E1&jS!/UP$!#8-%~QO!/V=$SO!8H9%O7QO5O2g01N8SO8!sF%!#Nl:D!xr$O9!#Nl9!'R|$O:!#NlYi!#JG%O;O2SO<!#Nl'O9O1SO!+bu$hQO:O1SO>!s1$;O1SO?O2SO@O2SOA!#5R8O9QO!1K3&O=O2QO<QO@!#NlJO:QO!;4v&O>O2QO;QO!-l_&O?!#Nl+cO4SOBQOA!#Nl[!-SZ$OCO1SO!-p0'hQO!/NW$OE!#Nl~!#Nl&!%Kr$OFO2SOGO1SOH!tW-!xO&I!#No9W!sE%JO1SOK!s]-J!s>%L!#83qNjQN!$XUB7!$k6$OMp!,XW$pB!'=_~!'=_~Q!yrMODQ!yCPOHQOIQOKQOLQ!#\#~!#\#-SONO4g01NYSOO!#3|%O5QON!u^~!u^/!zI%!1M@$!#63$P!1M@+O!3Hr%1[QO!4ck'SOQ!s/'R!1M@/O4!1M@3OS!1M@/!sk,pB1!sF$T!{lkf=!#U]$OUQOQQ!#KStNaQARQ!/s?$ATQ12!:Bq$3SOV!#K-&O!+btIN;Q!/t7$h!ss$X!s|0O3O1O3O3SOX!#TlIQ1G!#TC$f0QMsO!:JC$SOYQ3QQNdQ6B!yi%O2SO!-pA1!#3:BK!#3:$[p!/@-$!tC$<i2t!#Sn%!s7%!;2S$!#3Kjs!sz-!#Ct~!#Ct-5O4QNmQO0!#?Y%\g01PhSO]!s9%!}?~!}?5!#l/~!#l/N5!#\^&N!<<<$!#Ig?!#B3%n!#l7,O^!s/$!#Io~!#Iov3O6!#l6+O!82}%O\!|M$O2Q!#~i$!1tQ@6j!|D%_Q!#~u$O_!+8403!#`N$O`O1SO!-H2$ObO1SOcO2SOdf=!#EK:E!#AL$e!#EK9H!#?C$f!#EKYj!#EK&gO2SOh!#EK+eO1SO!;_r&OfO1SOj!s1$gO1SOkO2SOlO2SOm!#EK9eQO!1e|&OiO2QOhQOl!#EKKfQO!,D3&OjO2QOgQO!;_T&O!;_T+5dO4SOnQOm!#EK[L!v}%oO1SOp!#C;,o!vv%q!#EK~!#EK&9O2SOr!wN%sO1SOt!tW-s!tW%u!#EK9X!sE%vO1SOw!s]-v!s>%x!#3g%OPQORQOSQ!#<ilQ!#<bG!$#QM!#4$$OcO2O3SOy!$#YU!sb$!$#YI!5P7$Oz!$#Y/!#:t~!#:t~!#:t'QN=QOdQ6MQ!{}MOpQ!{NPOtQOuQOwQ!yt~!yt'!#~X%!w^~SO{!s/$!#~j~!#~j6!wl$O2SO|!#9e%|!#~jAF!#4X$}!#8W9I!~O%~!#8WYk!#8W%P0O2SP1!#8W+}O1SP2!#8W&~O1SP3Q3hQP0O1SP4O2SP5O2SP6!#8W9}QP!,Rg$GQP2O2QP1QP5!#8WK~QP!0F/&P3O2QP0QP!'t9&P4!#8W+eO4SP7QP6!#8W[!,w\$P8O1SP!$6`,P!$6`$P:!#8W~!#8W&:!wK';O1SP<!tT-!'wr$P=!#8T9Y!sE%>O1SP?!s]-!0HY$P@!}^fNTQ3=QNfQOcO2SPA!#~N-PAO2Q!#~CN!1g`$PB!ss$!#~C5QNYQ4[QNZQ={QN[Q=vQN\Q=qf>Q4bO1QOQ!#~1^!#|}VOy!#|}$!#|j&!#|Ta!#|@3!vt%C!#|@+!#|6g!;90$PD!w-,SPE!x$%PEQPDfS!#|6+u!#OF%!'ec$u!s+$!#|<pt!t$-!#|H~!#|H4!#;S~!#;S~!#;S0!#X,W!#|,P!#BU'SPF!#|,CP!{1$!#|,'PC!#|,1PHf0QOzp!/e/$!sa$!#BE~!#BE~!#BE1O8Q!#|:'G!#qU%Od!#q,+QNpO4Q!#{]'H!#qxI!9%+$!}b$!#qx+PI!#{]6NsQNtQNvQ!#;<LP9Q!#:eOP<QP=QP?Q!#96g!#CnA!#y$$!y/~!y/~!y//4Q!#xr'!#v/-H!#xe%PIQ!#xe8!#x?Vl!yE8J!#x?:J!#x?APJQGoQPJ!#x?6IQ3W!sA$!#x?7Q!#x:Em!t{+SPK!&S3$!#wB1PK!#:@%L!#G8$PLQO5O2QO8!sA%!#G?%N0!#G$9!$Bt$PM!#G$Y!0wB&PNO2SP!/^4%N!#Fx&PMO1SPP!s1$NO1SPQO2SPRO2SP!+Pg9N0!sd$!$Em$2O2QPOQP!+PgKPMQP!+Pg&PPO2QPNQP!+;<&P!+;<+5gO4SPTQP!+Pg[6O!#Fx$UO1SPV!#Dk,!$Do$PW!#Fx~!#Fx&!&3I$PXO2SPYO1SPZ!tW-!#F\%[!#F{9!-g$$P\O1SP]!s]-!/^[$P^!#4k~UQOQQPGQPH!#VnBO!#Bi$_p!/2q$pB!#Vs~!#Vs~!#Vs5!z>MPVQ!ygPPZQP[QP]QP^Q!#TW~!#TW-SP`O4QOO!#3|%O5QP`!uY~!uY/!#Dp~!#Dp[!#u7JOyQARQ!#toO!#t]$PCQ!#tR4Q!|9%g!#Dg~!#Dg~!#Dg9!#s|%PK!#s|$PaQO]!s4%!yy~!yy~!yy4!#ra%!wp~!wp~!wp/!#rs/P!7UP%Pa!#rs&!2f7~!2f7/6Kp+01!+0&@6!96:%!#@Z&nO2OBSPbp!>'a$Q=GQPbO1Q1\!;__~!;__%!=`&@6o!ty1o!;jy,!;`1,70O2SPc!;`1S71!#<V$!7Xs%3=QPdQ!;^|/!#3m,!;j-f7!'&=C6!'&=@7!'&=$Pe!#AkJPcO6SPfQPf!xY$p+06mp+06lp!%&`&!%&o+O!yW'!s'%!s:$op+06hp+06gp!%+7&^p!%9X4Zp!%Gi&!%HH1!'&3~!'&396Nf0QPd!y5,1O2SPg!%'8OoQMk!%8E1iO2SPh!%$2,!,RD%Pi!sL/mO2SP!%'V4!&lj%Pk!sP,fO2SPl!sJ-!'=M%Pm!%'w0oO2SPn!%%^9j!sZ&o!sV,gO2SPp!sJ-!&?e%P!'$T-6kO2SP!%mc3M!'&V%Ps!sP,dO2SPtQMm!%+hG!s]+aO!&`X%Pu!s;%!%+7%PeO!%'},2QM!%b0%Pv!tm/lO2SP!&Qi3M!&rj%Px!sP,eO2SPy!sJ-!%08$!%,W?!'+/DM!/Q$$SPzQHo!s=-!,YT%P!&3Z/jO2SP!'Be3M!%Vd%P!,XT+6cO2SP~QMl!%---!'+^%6P!%--%M!%---!#[|$!#7/~!#7/$NQPdQPgO!0>z$V!2{lB72O4O1SQ0QQ0O3g05o<SQ1!ts~!ts$OQQ!~/$!#8T84O2SQ2!#8TT5!uA%3!#8T'Q3!#8T~07!'%DC6!'%D@74!u$%!;p;KQ2O6SQ5QQ5!v\$p+071p+070p!%<J&!%<Y+Sp!#8Y&O!s:'73p!#9%&k!tl%!%=B&!%=y1!#8h;!'%:~!'%:96Rf0QQ3QN4!#8GNPmQP!/Xy$QPjQP!0Vn-71O2SQ!2/Q3!#8v%SQ7QP|QPi!#7c/73O2SQ8!#3j8P!%Gq%Q9QPrQPsO4Q!#86'!#7w-hO2SQ:QPq!#7#GP!%~N%Q!-VG0Q!%yl$P!&Qf-70O2SQ!&BQ&PuQPhQPv!#68>72!#68CP!&6q%Q=QHoQP!&AC/nO2SQ!%fK&PzQPpQP{!#5a-!'$u%6T!#5a%Q!#5a/!$wZ$!&AL&Q4QQ4O3Q!#3}~!#3}$RQQ3!#3/$!#3}67O!#3zU!&{#$Q?!#3z+?!#3z=3Z!#a2&!s/~!s/?!2aP$!s/>1\!2I''1fQPBg060RSQ@!;P7;7IO4SQAO1fAQ6HQQAO1!3gf87IO4!9az87IO!-s|+!3;5&!3R0?7IO4O3O1!3h@8!t8%N!s@:f@f?!8Me8!sD$8f>f7f6!6[-8!t$%X!sb;5f=!5@g8!s^%]!s@:g02fhSQB!{b;!sL$5g02Z;SQ!ug9f3O5f2OHO4!x023=!x3%1iSQDO2SQEg063DSQFf<!4hRE!w/%f:f;f4f9f1f0O8!t2$g064[SQG!u&?!?Xp$f>f=f<f;f8f7f6f5f4OA!sg%64SQH!~R?!}|9f!t',<O<!sq%7JSQI!sq8!#3>O!vQ$QE!t/%:f9O?!t,%8cSQJg06:?SQK!t}Q7IO7SQLO!3YP$!+sW$!%eO&5!:U~%5n!#35%pB012USQMQQL!,'u$!s$'i2v2p!sF%vO2i2w2!<HY%wO2i2x4pad!s6%xO2i2y4pad!#?p$yO2i2z2ao!s4$zO2i2{3rs!25T${O2i2|4pa!s6&|O2i2}3eof!s5$}O2i2~3how!s5$~O2i302t!sq$30O2i312ti!s4$1O2i322n!sB%2O2i332n!sB%3O2i344skip!s6$4O2i355star!tE$35O2i364out!sG%6O2i373in!s5%7O2i383nx!sT%8!#CAf!'4HC6gQQ?QOFQOFp+076p+075p+074p!&$Q&Vp+06Up!#S,&S!s'+Up+077p!#Bw&op!#S}&fp+06ep+06dp!#B^C!'3G~!'3G96!'3GB7!'3G$Or!#BjOiQP!&ND$QQ6QQ!+av-75O2SQN!#?b3!/u<%QOQQ>QP!0jl077O2SQP!#@D8Q!&@Z%QQQPnQPoO4Q!#C='Q9QPwQPs!#B]Hh!so&R!#B]0!0gM$Pu!t_/4O2SQ!,uc&Q;QPjQPx!#B]?6!#B]D!#S%%QTQHoQP!&$j-72O2SQ!/zX&Q=QPrQP!&OU-6!'3G%6X!#B]%U!%XH/1Q!#?h~!#?hnhQO[Q!#?c>KO4SQV!#?c'V!#?c;K!#?c;K!#?cSK!#?c?K!#?c;K!#?c?K!#?cCK!#?c;K!#?c?K!#?c;KO4Q!#?^?KO5Q!#?Y8K!#?Y9hQ3=!w|$DO2SQWQ!#?OJK!#?O9Q!#?J?K!#?J?Q!#?EVh!s~,!#?E$Q!#?@ihQQW!t&%!#?@&QQJQ!#?6SKO7SQX!#?6'QMQQX!#>j0p!#>d%p!#>^%p!#>V%p!#>N%p!#>H%p!#>A%p!#>9%p!#>2%p!#>'%p!#=}%p!#=w%p!#=q%p!#=k%p!#=c%p!#=Z%p!#=R%p!#=K%Q!#3j~!#3jkiQOz!#3j?LO4SQYO1fBQ6HQQY!#3j;L!#3j;L!#3jSL!#3j?L!#3j;L!#3j?L!#3jCL!#3j;L!#3j?L!#3j;L!#3jBL!#3j;L!#3j9iQ3=!w|$DO2SQZ!#3jKL!#3jWL!~j$B!#3jni!s~,!#3jpiQQZ!t&%!#3j_LO7SQ[!#3j/[!#3j~!#3jZ!#J$f!'G%C6!'G%@7!'G%$Q\QPXQPXp+07:p+079p+078p!#vH&!#vW+[p!#JP&W!s:'7!#Du$p!#ey&kp+06jp+06ip!#w^/!#J_;!'FK~!'FK96!'FKB7!'FK07=!%{tPPkQQ!%{E%QNQQ!&bu-79O2SQ]!#GZ3!&rJ%Q^QQUQQ!+p,07;O2SQ_!#H<9!&r;%Q`QQ8QQ9O4Q!#K$'QQQQ<QPo!#JUH!#wo%Qa!#JU0\O2O2QQ!'&f-78O2SQ!&ql&QRQQ6QPu!#JU?:!#JUD!&Ad%QcQHoQQ!+[T-76O2SQ!'ZA&QTQPnQPz!#JU-!'FR%6\!#JU%Y!%{w2!#=`~!#=`dkQPD!#=`?NO4SQeO1fDQ6HQQe!#=`;N!#=`;N!#=`SN!#=`?N!#=`;N!#=`?N!#=`CN!#=`;N!#=`?N!#=`;N!#=`BN!#=`;N!#=`9kQ3=!w|$DO2SQf!#=`KN!#=`WNf@f?fD!#=`nk!s~,!#=`pkQQf!t&%!#=`_NO7SQg!#=`/g!#=`~!#=`T!#3Y~!#3YclQP_!#3Y?OO4SQhO1fEQ6HQQh!#3Y;O!#3Y;O!#3YSO!#3Y?O!#3Y;OO4fA!#3Y;O!#3YCO!#3Y;O!#3Y?O!#3Y;O!#3YBO!#3Y;O!#3Y9lQ3=!w|$DO2SQi!#3YKO!#3YWOfAf?fE!#3Ynl!s~,!#3YplQQi!t&%!#3Y_OO7SQj!#3Y/j!#3Y~!#3YR!#J3HQNX!#Ik?!'Z&@7!'Z&$Q!-p/S7!'Z&$QlQQ!xV$>p+07=p+07<p!$0=&!$0L+_p!#JN&[!s:'7?p!#Jv%77p!#ms&!$CV1!#J]@!'Z&~!'Z&96^f0QNU!u|,!'YbQQ7QQ!1gr%Q]QQ!&wK-7=O2SQ!+jd12!#JX&SQnQQdQQO!#J%0?O2SQo!#Gh8Q!&{Z%QpQQPQQQO4Q!#JT'Q`QQSQQ9!#J%GQ!1iS%Qq!#J%0!2=+$QR!t_/<O2SQ!$Bd&QaQQNQQ;!#J%?!'YbDP!$@I%QsQHoQQ!-e/-7:O2SQ!&}F&QcQQ8QQ!&Fz/!'Yb%6`!#J%%]!#J%~!#J%>!#=EOn!}kA!'-,$Qu!#=h?QO4SQvO1fGQ6HQQv!#=h;Q!#=h;Q!#=hSQ!#=h?Q!#=h;QO4fC!#=h;Q!#=hCQ!#=h;Q!#=h?Q!#=h;Q!#=hBQ!#=h;Q!#=h9nQ3=QQu!#=h%w!#=hKQ!#=hWQfCf?fG!#=hnn!s~,!#=hpnQQw!t&%!#=h_QO7SQx!#=h/x!#=h~!#=hL!#3k~!#3kZ!#>XA!=9w$Qy!#3k?RO4SQzO1fHQ6HQQz!#3k;R!#3k;R!#3kSR!#3k?R!#3k;RO4fDf@!#3k9R!#3kCR!#3k;R!#3k?R!#3k;R!#3kBR!#3k;R!#3k9oQ3=QQy!#3k%{!#3kKR!#3kWRfDf@fH!#3kno!s~,!#3kpoQQ{!t&%!#3k_RO7SQ|!#3k/|!#3k~!#3kJ!#JMJ!&ji?7!'oC@7!'oC$Q!?QXS7!'oC$Q~QQ~p+07Bp+07Ap+07@p!$8@&!$8O+cp!#JR&_!s:'7Cp!#Jz%!#mz$3p!$UO4!#Ja@!'oC~!'oC96bf0QN<!u|,!'n{QQOQQ!10|%QmQQn!#Fx-AO2SR0!#Hz3!,HS%R1QQtQQ^!#JM0CO2SR!#H49Q!,Ge%R3QQ_QQ`O4Q!#Jx'QpQQbQQQ!#JMHN!so&!#Ij0Q}!#JM$!&jI-7@O2SR!'E/&QqQQ]QQR!#JM?!'n{DQ!,u:%R6QHoQQc!t>/>O2SR!,`}&QsQQPQQT!#JM-!'n{%6d!#JM%a!#JM~!#JM5!#=WN21!}bA!/Jx$R8!#=W?TO4SR9O1fJQ6HQR9!#=W;T!#=W;T!#=WST!#=W?T!#=W;TO4fFfB!#=W9T!#=WCT!#=W;T!#=W?T!#=W;T!#=WBT!#=W;T!#=W821Q3=QR8!#=W$R:!#=WKT!#=WWTfFfBfJ!#=Wm21!s~,!#=Wo21QR!~b$T!#=W`TO7SR;!#=W-R;!#=W~!#=WD!#3Z~!#3ZQ2!#3Z@!'RK$R<!#3Z?UO4SR=O1fKQ6HQR=!#3Z;U!#3Z;U!#3ZSU!#3Z?U!#3Z;UO4fGfC!#3Z9UO4f8f?!#3Z=U!#3Z;U!#3Z?U!#3Z;U!#3ZBU!#3Z;U!#3Z92Q3=QR<!#3Z%>!#3ZKU!#3ZWUfGfCfKf?!#3Zl2!s~,!#3Zp2QR>!t&%!#3Z_UO7SR?!#3Z/?!#3Z~!#3ZB!#J'IO[!#J'?7QOM!#I`S!++[$R@QR@p+07Fp+07Ep+07Dp!$7U&!$7d+gp!#Ie&c!s:'7Gp!#J5%!#m9$7p!$\e3!#ItA!++[~!++[96ff0QPB!u|,I!#I`Q^QQ!'Pd%R0QR!+vz-7EO2SRA!#Fe3!+82%RBQR7QQn!#I`0GO2SRC!#GG9!'h8%RDQQoQQpO4Q!#J3'R3QQrQQ`!#I`H!'O`%RE!#H}/O!%w0$Q!%0m-7DO2SR!1ZR&R!#L>$a!#I`?!++8DQ!'i%%RGQHoQQ!'lV-7BO2SR!-+f&R6QQ_QQc!#I`-!++8%6h!#I`%e!#I`~!#I`+!#<{O!0gj@7!/K1$RI!#<{?WO4SRJO1fMQ6HQRJ!#<{;W!#<{;W!#<{SW!#<{?W!#<{;WO4fIfE!#<{9WO4f8fA!#<{=W!#<{;W!#<{?W!#<{;W!#<{BW!#<{;W!#<{94Q3=QRI!#<{%K!#<{KW!#<{WWfIfEfMfA!#<{l4!s~,!#<{p4QRK!t&%!#<{_WO7SRL!#<{/L!#<{~!#<{<!#3I~!#3IH5!#3I@!'uW$RM!#3I?XO4SRNO1fNQ6HQRN!#3I;X!#3I;X!#3ISX!#3I?X!#3I;XO4fJfF!#3I9XO4f8fB!#3I=X!#3I;XO4f5f>!#3I9X!#3I;X!#3IBX!#3I;X!#3I95Q3=QRM!#3I%O!#3IKX!#3IWXfJfFfNfBf>!#3Ij5!s~,!#3Ip5QRO!t&%!#3I_XO7SRP!#3I/P!#3I~!#3I:!#I>IP_!#I>?;QO!5YbS7L!#I>$QQRQp+07Jp+07Ip+07Hp!$6J&!$6Y+k!#IC'g!s:'7Kp!#Ik%!#l&$!$0~$p!$[X-!#IR@6!4mS~!4mS96!8kZB7!8kZ07M!#I^QnQR!,ea$QRAQR!/yn-7IO2SR!,Co3!#J5%SRSQRHQR1!#I^0KO2SR!,Co9Q!$XQ%RUQR2QR3O4Q!#J1'RDQR5QQp!#I^H!,1:%R!,Co0O!7lH$R!t_0HO2SR!,Co&REQR0QQq!#I^?J!#I^D!,XT%RXQHoQR!-OF-7FO2SR!,Co&RGQQ!#J#$!#I^+m!#I^%!4pI%1i!#I^~!#=2P!+Ye@7!'~9$RZ!#=2?ZO4SR[O1fPQ6HQR[!#=2;Z!#=2;Z!#=2SZ!#=2?Z!#=2;ZO4fLfH!#=29ZO4f8fD!#=2=Z!#=2;ZO4f5f@!#=29Z!#=2;Z!#=2BZ!#=2;Z!#=297Q3=QRZ!#=2%\!#=2KZ!#=2WZfLfHfP!$%e$!#=2h7!s~,!#=2p7QR\!t&%!#=2_ZO7SR]!#=2/]!#=2~!#=24!#38~!#38?8!#38@!+-[$R^!#38?[O4SR_O1fQQ6HQR_!#38;[!#38;[!#38S[!#38?[!#38;[O4fMfI!#389[O4f8fE!#38=[!#38;[O4f5fA!#389[!#38;[!#38B[!#38;[!#3898Q3=QR^!#38%`QQFf=!#38F[!#38W[fMfIfQfEfAf=!#38h8!s~,=!#38o8QR`!t&%!#38_[O7SRa!#38/a!#38~!#382!$}5f!8pdC7!8pd@7!8pd$R!&8mT!8pd$RcQRcp+07Np+07Mp+07Lp!$5|&!$63+o!#J+'k!s:'7Op!#JT%!#lI$?p!$[63!#J;@6!8pd~!8pd96nf0QQu!u|,Q!#I_PR1QR!1I-%RRQR!,U9-7MO2SR!,U93!#J6%SReQRYQRB!#I_0OO2SR!,U99R!+<r%RgQRCQRDO4Q!#J2'RUQRFQR3!#I_GR!+/4%R!,U90R!,U9$RE!t_/LO2SR!,U9&RVQRAQR4!#I_?N!#I_Do!tN&jQHoQR!2H]-7JO2SR!'}=&RXQR2QR6!#I_,71!#I_$70!#I_%m!#I_v!#=DO!~0B!+IU$Rl!#=D?]O4SRmO1fSQ6HQRm!#=D;]!#=D;]!#=DS]!#=D?]!#=D;]O4fOfK!#=D9]O4f8fG!#=D=]!#=D;]O4f5fC!#=D9]!#=D;]!#=DB]!#=D;]!#=D9!{;$Rl!#=D%nQQFf?!#=DF]!#=DW]fOfKfSfGfCf?!#=Dh:!s~,?!#=Do:QRn!t&%!#=D_]O7SRo!#=D/o!#=D~!#=D+!#3#~!#3#6!9L}@7!+Hg$Rp!#3#?^O4SRqO1fTQ6HQRq!#3#;^!#3#;^!#3#S^!#3#?^!#3#;^O4fPfL!#3#9^O4f8fH!#3#=^!#3#;^O4f5fD!#3#9^!#3#;^!#3#B^!#3#;^!#3#9;Q3=QRp!#3#%rQQFf@!#3#F^!#3#%<!#3#O^fPfLfTfH!#UY%!#3#e;!s~,@!#3#o;QR!u&&!#3#_^O7SRs!#3#/s!#3#~!#3#&!#kSIRI!#Hu?CQR!,VxS7!5<r$RtQRtp+07Rp+07Qp+07Pp!$4n%!$4},3!#HW'o!s:+!yx$Lp!#k]&Cp!$Y;3!#Hf@6!5<r~!5<r972f0QR!$XM,U!#HRQBQR!,fA%RdQR!,fA-7QO2SRu!#G#3!+C6%RvQRkQR!,fA07SO2SRw!#Ga9!1l?%RxQRTQRUO4Q!#H}'RgQRWQR!/M9HR!,'3%Ry!#HR0!,VX$R!,fA-7PO2SR!0mr&RhQRRQRE!#HR?R!#HRCR!&?L%R{QHoQR!,fK-7NO2SR!&=-&RjQRCQRG!#HR-5!#HR%4!#HR$21!#HRm!#<HO!&}1A!+Wm$R}!#<H?`O4SR~O1fVQ6HQR~!#<H;`!#<H;`!#<HS`!#<H?`!#<H;`O4fRfN!#<H9`O4f8fJ!#<H=`!#<H;`O4f5fF!#<H9`!#<H;`!#<HB`!#<H;`!#<H9=Q3=QR}!#<H$S0QQFfB!#<HF`!#<H%>!#<HO`fRfNfVfJfFfBf>!#<Hf=!s~,B!#<Ho=QS0!t&%!#<H_`O7SS1!#<H-S1!#<H~!#HA^!~nP>!~nA!+]N$S2!~n@aO4SS3O1fWQ6HQS3!~n<a!~n<a!~nTa!~n@a!~n<aO4fSfO!~n:a!~n$K!~n>a!~n<a!~n$!8PH9!s^%]!s@;!~n@a!~n<a!~n:>Q3=QS2!~n&4QQFfC!~nG!vs$f;f?!~nPafSfOfWfK!#T;%!~nf>!s~,C!~np>QS4!t&%;!~n_aO7SS5!~n05!~n~0!#H0J^!#H0?GQR!$VuT!8y|$S6QS!sj$Vp+07Up+07Tp!$3`&!$3o+7p!$3o&3!s:+Wp!#H]&Op!#ia&!$Wc0!#HDA!8y|~!8y|97!8y|B7!8y|07Y!#HPQSQR!&a,%RuQR!&]$-7UO2SS!24[3!#I#%SS8QR|QR!,x&07WO2SS!5W`9R!,x&%S:QRfQRgO4Q!#H{'RxQRiQR!,x&HR!,MG%S!&OW0R!$W=$R!,x&-7TO2SS!&OW&RyQRdQR!,x&?7V!#HPD!/YP%S=QHoQR!,x&-7RO2SS!&OW&R{QRTQR!,x&-79!#HP%8!#HP%5!#HPd!#<WO!,Ko@7!+oq$S?!#<W?cO4SS@O1fYQ6HQS@!#<W;c!#<W;c!#<WSc!#<W?c!#<W;cO4fUfQ!#<W9cO4f8fM!#<W=c!#<W;cO4f5fI!#<W9c!#<W;c!#<WBc!#<W;c!#<W9@Q3=QS?!#<W%AQQFfE!#<WF!vs$f=fA!#<WOcfUfQfYfMfIfEfA!#<Wf@!s~,E!#<Wo@QSA!t&%=!#<W^cO7SSB!#<W/B!#<Wx!~]~!?VSC7!+w`$SC!~]@dO4SSDO1fZ!~]$D!~]<d!~]<d!~]Td!~]@d!~]<dO4fVfR!~]:d!~]$N!~]>d!~]<d!~]$J!~]:d!~]<d!~]Cd!~]<d!~]:A!~]$C!~]&EQQFfF!~]G!vs$f>fBf4f:!~]LdfVfRfZfN!#T$%!~]fA!s~,F!~]pAQSE!t&%>f:!~]]dO7SSF!~]0F!~]w!$3Of!08YC7!'/U@7!08Y$S!-63S7!08Y$SHQSHp+07Zp+07Yp+07Xp!$2R&!$2a+;p!#Hv&7!s:+[p!#IF&!tW$Kp!$W>3!#I,A!08Y~!08Y97:f0QRl!u|,]!#HQQeQR!&UK%S7QS8!#D|-YO2SS!,JA3!#I$%SSJQS>QRv!#HQ0[O2SS!,JA9R!-3G%SLQRwQRxO4Q!#H|'S:QRzQR!-3GHR!$z;%SM!#Gn/S!>@N$R!,bk-7XO2SS!&W`&S;QRuQR!-3G?7Z!#HQD!-3G%SOQHoQR!'$'-7VO2SS!&4B&S=QRfQR!-3G-7!08D%7<!#HQ%9!#HQ[!#<iO!61u@7!,:#$SQ!#<i?fO4SSRO1f\Q6HQSR!#<i;f!#<i;f!#<iSf!#<i?f!#<i;fO4fXfT!#<i9fO4f8fP!#<i=f!#<i;fO4f5fL!#<i9f!#<i;f!#<iBf!#<i;f!#<i9CQ3=QSQ!#<i%SQQFfH!#<iF!vs$f@fDf4f<!#<iKffXfTf\fPfLfHfD!#<ifC!s~,H!#<ioCQS!vX&@f<!#<i\fO7SST!#<i/T!#<ip!~Lx!,m'@7!4et$SU!~L@gO4SSVO1f]!~L$!&`C<g!~L<g!~LTg!~L@g!~L<gO4fYfU!~L:gO4f9fQ!~L>g!~L<g!~L$M!~L:g!~L<g!~LCg!~L<g!~L:D!~L$U!~L&WQQFfI!~LG!vs$fAfEf4f=!~LLgfYfUf]fQ!#Sp%9!~LeD!s~,I!~LpDQSW!t&%Af=!~L]gO7SS!&`C/S!&`Co!#i7IS?!#Gg?OQR!%chT!0Ca$SYQSYp+07^p+07]p+07\p!$1D&!$1S+?p!#GI&;!s:+_p!#Gq&!w0$Op!$T[3!#GXA!0Ca~!0Ca97>f0QS2!u|,!0CAQRvQS!&R:%SIQS!,Yf-7]O2SS!,\03!#Gs%SS[QSPQS8!#GD0_O2SS!,\09R!0V<%S]QS9QS:O4Q!#Go'SLQS<QRx!#GDH!/t|%S!0-h0R!%ch$S!&R:/\O2SS!&0E&SMQS7QR!,wU?7!0CADR!-F@%S`QHoQS!&R:/ZO2SS!0-h&SOQRwQR!'9H-7!0CA%7@!#GD%=!#GDR!#;mOF!#;m@!Ayo$Sb!#;m?iO4SScO1f_Q6HQSc!#;m;i!#;m;i!#;mSi!#;m?i!#;m;iO4f[fW!#;m9iO4f;fS!#;m=i!#;m;iO4f5fO!#;m9i!#;m;i!#;mBi!#;m;i!#;m9FQ3=QSb!#;m%dQQFfK!#;mF!vs$fCfGf4f?!#;mKif[fWf_fSfOfKfGf;!#;mdF!s~,K!#;moFQSd!t&%Cf?!#;m\iO7SSe!#;m/e!#;mh!~;o!'RpA!+Z3$Sf!~;@jO4SSgO1f`!~;$g!~;<j!~;<j!~;Tj!~;@j!~;<jO4f\fX!~;:jO4f<fTf8!~;<j!~;<j!~;$P!~;:j!~;<j!~;Cj!~;<j!~;:G!~;$f!~;&hQQFfL!~;G!vs$fDfHf4f@!~;Ljf\fXf`fT!#RR%<f8!~;cG!s~,L!~;pGQSh!t&%Df@!~;]jO7SSi!~;0i!~;g!#FzJ!,}#?7SQSC!#FzS!0Nz$SjQSjp+07bp+07ap+07`p!$06&!$0E+Cp!#G#&?!s:+cp!#GO&[p!#gE&!$S'1!#G6@!0Nz~!0Nz97!0NzB7!96<07e!#GBPS8QS!%]x$QSZQS!,oL-7aO2SS!0;m3!#Gq%SSlQSaQSJ!#GB0cO2SS!0;m9S!&OS%SnQSKQSLO4Q!#Gm'S]QSNQS!,|?HS!$u\%S!0;m0SC!#GB$M!t_/`O2SS!'k_&S^QSIQS!&OS@!0O+DR!&to%SqQHoQS!&v'/^O2SS!&Pk&S`QS9QS!&OS-7!0O+%7D!#GB%A!#GBI!#;|O!-=G@7!02U$Ss!#;|?lO4SStO1fbQ6HQSt!#;|;l!#;|;l!#;|Sl!#;|?l!#;|;lO4f^fZ!#;|9lO4f>fVf:!#;|;l!#;|;lO4f5fR!#;|9l!#;|;l!#;|Bl!#;|;l!#;|9IQ3=QSs!#;|%uQQFfN!#;|F!vs$fFfJf4fB!#;|Klf^fZfbfVfRfNfJf>f:!#;|bI!s~,N!#;|oIQSu!t&%FfB!#;|\lO7SSv!#;|/v!#;|`!~&fJ!~&Am!~&%w!~&@mO4SSxO1fc!~&$x!~&<m!~&<m!~&Tm!~&@m!~&<mO4f_f[!~&:mO4f?fWf;f7!~&:m!~&<m!~&$S!~&:m!~&<m!~&Cm!~&<m!~&:J!~&$w!~&&yQQFfO!~&G!vs$fGfKf4fC!~&Lmf_f[fcfW!#R?%?f;f7!~&aJ!s~,O!~&pJQSy!t&%GfC!~&]mO7SSz!~&0z!~&_!$/}f!0[tC7!0[t@7!0[t$S!-l2S7!1w{$S|QS|p+07fp+07ep+07dp!$/$&!$/7+Gp!#Gh&C!s:+gp!#H8&_p!#gd&!$R^1!tp$!#Gw;!0\R~!0\R97Ff0QSb!u|,!0\2QSJQS!0I<%SkQS!0I<-7eO2SS!-kj3!#Gr%SS~QSrQS!0I<07gO2ST!-kj9S!&KX%T1QS\QS]O4Q!#Gn'SnQS_QSL!#GCH!+/T%T!-kj0S!-kj$S!&r,/dO2ST!-kj&SoQSZQSM!#GC?!0\2DS!-7l%T4QHoQS!0I<-7bO2ST!&Ma&SqQSKQSO!#GC-!0\2%7H!#GC%E!#GC@!#<6O!+@D@7o!|i$T6!#<6?oO4ST7O1feQ6HQT7!#<6;o!#<6;o!#<6So!#<6?o!#<6;oO4faf]!#<69oO4fAfYf=f9!#<69o!#<6;oO4f5fU!#<69o!#<6;o!#<6Bo!#<6;o!#<69LQ3=QT6!#<6$T8QQFfQ!#<6F!vs$fIfMf4fE!#<6Kofaf]fefYfUfQ!&%#%9!#<6`L!s~,Q!#<6oLQT8!t&%IfE!#<6\oO7ST9!#<6-T9!#<6X!}q]M!}q@8!+H-$T:!}q?80O4ST;O1ff!}q$;!}q;80!}q;80!}qS!th$!}q<!t8%N!s@:fbf^!}q9!sD$BfZf>f:!}q9!t$%X!sb;6fV!}q9!s^%]!s@;!}q?80!}q;80!}q:M!}q$:!}q&<QQFfR!}qF!vs%fJfNf4fF!}qK80fbf^fffZ!#R/%B!#R/%!}q^M!s~,R!}qpMQT<!t&%JfF!}q\80O7ST=!}q0=!}qW!#fsIT!/$1?7[QS!8ctS7!2%i$T>QT>p+07jp+07ip+07hp!$,r&!$-%+Kp!#F;&G!s:+kp!#Fc&cp!#fx&!$O{1!#FJ@!0hl~!0hl97Jf0QS!A=o+7!0hLQS[QS!0UT%S}QS!/#F-7iO2ST?!#C;3!0UT%T@QT5QS!0UT07kO2STA!#Cu9!%{~%TBQSmQSnO4Q!#Fa'T1QSpQS!0UTHS!+Q|%TC!#F60!6-<$S!0UT-7hO2STD!t4'2QSkQS!0UT?7!0hLDS!+R1%TEQHoQS!&J7/fO2ST!&J7&T4QS\QS!0UT-7!0hL%7L!#F6%I!#F67!#;:O!1U4@8!+O1$TG!#;:?!uF$HO1fhQ6HQTH!#;:;2!#;:;2!#;:S2!#;:?2!#;:;2O4fdf`!#;:92O4fDf\f@f<!#;:92!#;:;2O4f8fX!#;:92!#;:;2!#;:B2!#;:;2!#;:9OQ3=QTG!#;:%IQQFfT!#;:F!vs$fLfPf4fH!#;:K2fdf`fhf\fXfT!%}W'8!#;:^O!s~,T!#;:oOQTI!t&%LfH!#;:\2O7STJ!#;:/J!#;:P!}`T!CC\@83!}`%K!}`@3O4STLO1fi!}`$L!}`<3!}`<3!}`T3!}`@3!}`<3O4fefa!}`:3O4fEf]fAf=!}`:3!}`<3O4f9fY!}`:3!}`<3!}`C3!}`<3!}`:P!}`$K!}`&MQQFfU!}`G!vs$fMfQf5fI!}`L3fefafif]!#Pi%E!#Pi&!}`]P!s~,U!}`pPQTM!t&%MfI!}`]3O7STN!}`0N!}`O!#ElJK!#El?_QT!<p?S8!0te$TOQTOp+07np+07mp+07lp!$+d&!$+s+!sI$K!s'+!s:$op!#FA&gp!#e%&!$NK1!#F$@!+qX~!+qX97!0teB8!0te081!#F4QlQT!%y[$QT?QT!/ij-7mO2STP!#C93!&Dk%TQQTFQS~!#F40oO2STR!#Cs9!+BO%TSQT0QT1O4Q!#F_'TBQT3QS!0b>HS!$on%TT!#EQ/T!>4&$T2!t_/lO2ST!+CP&TCQS}QS!0b>?7!+oYDS!+tR%TVQHoQT!uw0jO2ST!&Fe&TEQSmQS!0b>-7!+o&%7!+o&%2M!#F41!#;IL!/$'@8!+ks$TX!#;I?5O4STYO1fkQ6HQT!+6y;85!#;I;5!#;IS5!#;I?5!#;I;5O4fgfc!#;I95O4fGf_!'UD$!u:=X!sb;;f[!#;I95!#;I;5!#;IB5!#;I;5!#;I9RQ3=QTX!#;I%ZQQFfW!#;IF!vs$fOfSf7fK!#;IK5fgfcfkf_f[fW!%z+,7!#;I\R!s~,W!#;IoRQTZ!t&%OfK!#;I\5O7ST!+6y/T!+6yI!}OKS!}OA!5Uk$T\!}O@6O4ST]O1fl!}O$]!}O<6!}O<6!}OT6!}O@6!}O<6O4fhfd!}O:6O4fHf`!'S$$!u:=X!sb;<f\!}O:6!}O<6!}OC6!}O<6f4!}O8S!}O$\!}O&^QQFfX!}OG!vs$fPfTf8fL!}OL6fhfdflf`!#PV%!%xT'!}O]S!s~,X!}OpSQT^!t&%PfL!}O]6O7ST_!}O0_!}OG!$+Se8!,#OC7!,#O@84!~3%!Bs\S8!1%m$TaQTap+082p+081p+080p!$'V&!$'e+Sp!#FZ&O!s:'83p!#G&&kp!#eH&!$M~1!#Fi@!,#Y~!,#Y97Rf0QT!/JK+8!1%MQS~QT!%w>$QTPQT!/J>-81O2STb!#C:2!#Fd%STcQTWQT@!#F5/83O2STd!#Ct8T!/Jx%TeQTAQTBO4Q!#F`'TSQTDQT1!#F5H!/HP%T!6Zy0T!3U#$TC!t_/0O2STg!t4'TQT?QT2!#F5>82!#F5D!&f+%ThQHoQT!&C;/nO2ST!&C;&TVQT0QT4!#F5-!,#V%7!,#V%2Q!#F5F!#6=-U!|NA!+}}$Tj!#;[?8O4STkO1fnQ6HQTk!#;[;8!#;[;8!#;[S8!#;[?8!#;[;8O4fjff!#;[98O4fJfb!'Q+$!u:=X!sb;>f^!#;[98!#;[;8!#;[B8!#;[;8f6!#;[7UQ3=QTj!#;[%lQQFfZ!#;[F!vs$fRfVf:fN!#;[K8fjfffnfbf^fZ!%wg,:!#;[\U!s~,Z!#;[oUQTl!t&%RfN!#;[\8O7STm!#;[/m!#;[@!}>B!6r\@89!}>%n!}>@9O4SToO1fo!}>$o!}><9!}><9!}>T9!}>@9!}><9O4fkfg!}>:9O4fKfc!'Nh$!u:=X!sb;?f_!}>:9!}><9!}>C9!}><9f7O5f3!}>4V!}>$n!}>&pQQFf!:o$F!vs%fSfWf;fO!}>L9fkfgfofc!#PF%!%v7&;!}>]V!s~,[!}>pVQTp!t&%SfO!}>]9O7STq!}>0q!}>?!#Ekf;!}B%r!#En?gQTj!#EKS!-j/$TsQT!#HH$p+085p+084p!$&k&!$&z+Wp!#EP&S!s:'87p!#Ex&op!#e#&!$Kf1!#E_@!,&Z~!,&Z97Vf0QTn!u|,!16[QT@QT!%t9$QTbQT!'ln-85O2ST!0CD12!#Ez&STuQTiQT!/[f087O2STv!#C28TD!s`&wQTRQTSO4Q!#Ev'TeQTUQTB!#EKGT!0B2%Tx!#EK0!2$+$T!+:R-84O2ST!,U7&TfQTPQTC!#EK?!,&DDT!&ap%TzQHoQT!&@4-82O2ST{!t>'hQTAQTE!#EK-!,&D%7!,&D%2U!#EK=!#5d-XQTr!#:_?;O4ST|O1fqQ6HQT|!#:_;;!#:_;;!#:_S;!#:_?;!#:_;;O4fmfi!#:_9;O4fMfe!'LL$!u:=X!sb;Afa!#:_9;!#:_;;!#:_B;!#:_;;f9O5f5!#:_3XQ3=!w|$DO2ST}QQFf]!#:_F!vs$fUfYf=fQ!#:_K;fmfifqfefaf]!%t?,=!#:_\X!s~,]!#:_oXQT}!t&%UfQ!#:_\;O7ST~!#:_/~!#:_8!|b9Y!#:J@!+qZ$U0!},@<O4SU1O1frQ6HQU1!},<<!},<<!},T<!},@<!},<<O4fnfj!},:<O4fNff!'J0$!u:=X!sb;Bfb!},:<!},<<!},C<!},<<f:O5f6!},4YQ3=QU0!},%U2QQFf^!},G!vs$fVfZf>fRf2!},J<fnfjfrff!#O$%!%rg&>!},]Y!s~,^!},pYQU2!t&%VfR!},]<O7SU3!},/U3!},7!#D^f!:-d$U4!#D^?kQU!1}AS8!-7o$U5QU5p+08:p+089p+088p!$%]&!$%l+[p!#Dc&W!s:'8!#?F$p!#c5&kp!$J64!#Dr@!+|m~!+|m97!+|mB8!+|m08!+|mQTQQT!%pf$QTtQT!,F/-89O2SU!,d03!#EU%SU7QT{QTc!#D~0;O2SU!,d09T!+6}%U9QTdQTeO4Q!#EQ'TwQTgQTS!#D~H!$jK%U!3'/0U!3KW$Tf!t_/8O2SU!ud+xQTbQTT!#D~?!+|mDT!&^D%U<QHoQT!&<b-86O2SU!8mk&TzQTRQTV!#D~-!+|m%7!+|m%2Y!#D~4!#5s-!,b8@8>!|}%>!#;9?>O4SU?O1ftQ6HQU?!#;9;>!#;9;>!#;9S>!#;9?>!#;9;>O4fpfl!#;99>O4fPfh!'H7$!u:=X!sb;Dfd!#;99>!#;9;>!#;9B>!#;9;>f<O5f8!#;93[Q3=QU>!#;9%@QQFf`!#;9F!vs$fXf\f@fTf4!#;9I>fpflftfhfdf`!%q7,@!#;9\[!s~,`!#;9o[QU@!t&%XfT!#;9\>O7SUA!#;9/A!#;90!wV0\QU4!|Q@?O4SUBO1fu!|Q$B!|Q<?!|Q<?!|QT?!|Q@?!|Q<?O4fqfm!|Q:?O4fQfi!'EP$!u:=X!sb;Efe!|Q:?!|Q<?!|QC?!|Q<?f=O5f9!|Q4\!|Q$4!|Q&CQQFfa!|QG!vs$fYf]fAfUf5f1!|QH?fqfmfufi!#Nm%!%o<&A!|Q]\!s~,a!|Qp\QUC!t&%YfU!|Q]?O7SUD!|Q0D!|Q/!#D\f!/q%$UE!#D\?!+_q@8!+wK$U!33uS8!+wK$UGQUGp+08>p+08=p+08<p!$$/&!$$>+_p!#E+&[!s:'8?p!#ET%87p!#bd&!$II1!#E;@!+wK~!+wK97!1ROB8!/v]$UH!vG,!+wnQTcQT{!#E&$U6QU!,fH-8=O2SU!&7{3!#EY%SUJQU=QTu!#E&0?O2SU!&7{9Tg!s`&LQTvQTwO4Q!#EU'U9QTyQTe!#E&H!+2V%U!&7{0U!33x$T!-&#-8<O2SU!&7{&U:QTtQTf!#E&?!+wnDT!&Zv%UOQHoQT!,fH-8:O2SU!$L3&U<QTdQTh!#E&-!+wn%7!+wn%2!+wn2!#63'^QUH!#;-?AO4SUQO1fwQ6HQUQ!#;-;A!#;-;A!#;-SA!#;-?A!#;-;AO4fsfo!#;-9AO4fSfk!'C:$!u:=X!sb;Gfg!#;-9A!#;-;A!#;-BA!#;-;Af?O5f;!#;-3_!-ivB8!>^G$!#;N$RQQFfd!#;NFBO4O3f\f`fDfXf8f4!#;NGBftfpfxfl!#D{%!%c`&D!#;N\_!s~,d!#;No_QUR!t&%\fX!#;N\BO7SUS!#;N/S!#;N0!wt-`Q3=QUE!wT&TQQFfe!wTGC!wT$]fafEfYf9f5!wTHCfufqfyfm!#?~%U!#?~&!wT]`!s~,e!wTp`QUT!t&%]fY!wT]CO7SUU!wT0U!wT,!#?zf!0'h$UV!#?z>8!+lx@8!+lx$UW!#?zS!+lx$UXQUX!z:$p+08Ap+08@p!#z^&!#zm+cp!#@#&_!s:'8Cp!#@O%!#^,$3p!$Bn4!#@6@!+lx~!+lx97!1]=B8!0Gl$UY!vG,!+mCQTuQU!7w4$QUIQU!&0Y-8AO2SU!&0Y3!#@Q%SU[QUPQU!,[m08CO2SU!&0Y9T!-B2%U]QU8QU9O4Q!#@M'ULQU;QT!0t,HT!+%T%U!&0Y0U!AyX$U!0t,-8@O2SU!&0Y&UMQU6QT!-#D?8!+mCDT!&RG%U`QHoQU!3N4-8>O2SU!&0Y&UOQTvQT!,[m-7!+mC%7!+mC%2a!#?z:bQ3=QUYQQDO2QQFfg!#6-FEO4O3f_fcfGf[f;f7!#6-GFfxftf|fp!#:^%X!#:^&!#6-\c!s~,h!#6-oc!#>6CF!#>6'!tR%`f\!#6V\FO7SUb!#6V/b!#6V-!vxBGfyfuf}fq!#:&%!%E~&I!vx]d!s~,i!vxpd!z/$V!vX+Gfaf]!vX]GO7SUc!vX0c!vX'!#:-f!/ik$Ud!#:-?!+0<@8!/vk$Ue!#:-S!+]F$UfQUf!y<$!}2$p+08Dp!#p-&!#p=+gp!#:3&c!s:'8Gp!#:[%!#S4$7p!$7Q3!#:BA!+]F~!+]F97!1b{B8!1b{08!+]fQU7QU!%{B%UZQU!%{B-8EO2SUg!#702!#:Z%SUhQUaQU!%{B08GO2SUi!#7j8U;!s`&jQUKQULO4Q!#:V'U]QUNQU!,KoHU!,Ko%Uk!#:'0!-ew$U!%{B-8DO2SU!-h{&U^QUIQU!381?8!+]fDT!12:%UmQHoQU!%{B-8BO2SU!-X[&U`QU8QU<!#:'-!+]f%7!+]f%2!+]f2!#52?If{!Cds$@fsfo!$Ce$!%iG&!#55\gp+08Jf|fxfl!#55og!#9/CJ!#9//Jfdf`!#5U\JO7SU!'iG/U!'iG'!v:[hp+08Kf}fyfm!v:phQ3=QUd!ur+Kfefa!ur]KO7SUp!ur0p!ur%!#8Gf!/7>$U!5MV?8!'k+@8!/gr$Ur!#8GSL!#8G$sQU!xT%!{o$p+08Hp!#cN&!#c]+k!#8L'g!s:'8Kp!#8t%!#KY$!#]_$p!$':-!#8[@7!+LO~!+LO97!+LOB8!+LO08!+LOQUJQU!%lF%UgQU!#~w/IO2SU!$HL3!#8v%SUuQUnQU!%lF08KO2SU!$HL9U!%lF%UwQU\QU]O4Q!#8r'UjQU_QU!%lFHU!%lF%U!$HL0U!<j~$U!%lF-8HO2SU!$HL&UkQUZQU!%lF?8!+LODU!,9i%UzQHoQU!%lF-8FO2SU!$HL&UmQUKQU!%lF/!+LO%7!+LO%2!+LO2!#4LVj!xh$!#8_${fo!#4Ook!#7cCN!#7c/Nfhfd!#4o\NO7SU!,H=/U!,H=%!uJnlQ3=QUq!u&+Ofife!u&]OO7SU}!u&0}O3!#6qh!+9>C8!+9>@8!+9>$U~!#6nS!+9>$V0QV!s5$N!yz'8Lp!#ZB&!#ZQ+o!#6s'k!s:'8Op!#7C%!#HA$?p!#u%3!#7&@7!+9>~!+9>97!>&|B8!,ec$V!#6q,!+9aQU[QU!8G:%UtQU!$:?/MO2SV2!#3v3!%]%%V3QU{QUh!#6q0OO2SV4!#4X9!%]%%V5QUiQUjO4Q!#7D'UwQUlQU!%]%HU!%]%%V6!#6q0~!#6q$!-y^-8LO2SV!'Px&UxQUgQU!%]%?8!+9aDU!%]%%V8QHoQU!8Jg-8JO2SV!'/^&UzQU\QU!%]%-8!+9a%8!+9a%2!+9a2!#3\inQ3=QV!#5`+Qfkfg!#3\\RO7SV:!#3\-V:!#3\$!svYSO7SV!,A>/V;O!E8if8!:;2C8!'0;@8!,L%$V<!#4RS!'}>$V=QV=!vQ$!w=$p+08Pp!#Tf%!#Tu,3!#4W'o!s:+!#Ei$p!#DL&Cp!#iY3!#4f@7!'}>~!'}>98!:;2B8!=sI08!'}^QUhQU!$%d%V2QV!3'/-8QO2SV!6gt3!#4~%SV?QV9QU!$%d1SO2SV@!~6:!-ih%VAQUvQUwO4Q!#4z'V5QUyQUj!#4OH!$&U%VB!#3l/V!1?r$U!$%d/PO2SV!+jy&V6QUtQUk!#4O?!'}^DU!%KD%VDQHoQU!$%d/NO2SV!3B@&V8QUiQUm!#4O-!'}^%84!#4O$3!'}^2!~MWUO7!~J/!sfTV!tJ$=!#W/@Wp!E`m&Fp!EV#&Bf}!#dQ$!$a>&!#W8$!;|6@8XO!;|6'3!$$q'3ptrQ!/<~%!$$R%O1g06;TSVF!sE&!;|O78Z!1m1$J!sB%f0O2SVGO!;GJ$Gp+01!&%~&f0O1O3SVH!$V1%\O!/-9%Q!;xQ:8XO4SVI!tuCQ!tp,n!tp=!tc1I!tc0!t`7V!60c&!$/&8YO!<;+$!w4-!$/~:ZO4SVJO!<~g&!t1'!tY'QQ!EL2$IQ6@QV!5mB%!0,M/!2Zj'!tY9!vD$!=oW$SVL!sT+p+01D!?h188YO!2iz-fk!@2A8!sM3g!?HP8!sM'!sJ$c!?%E8!sJ%SVM!~8%!uO-YQVLO1!t3,_!>$I8!t3&VM!sc0!sX$~!=HW88X!u4+!wi+!#scD!s[&!wp$g06<jSVNp-0g06>CSVO!sfDYO4SVP!v,+|!xK&Mf0O2O3Q4^i393offi3:5bytesn0112_0002101392013:139!u[+g06?YSVQ!t{:!u},w!t9&H!<Z>0V!,&}$!t_'!<D$1!sD$!DbV'!vE&VKQ1X!vY3C!{l;1[O3SVRO1Q!vH$Q!vCF!{x$SO3SVT!9+7&!tk$}!u9&N!vL&1\!Aj,$f0!<1cG8!=au%O!#b_'!s}'1[!{-/!>E`$SVU!y,M[!y,+SVV!t-&4^!x&AVR!tA&VNQVTg06A2SVWQ1[!64<$!tI5VS!z9'!wV&!s-,!s$/!#Dwf!FG8C8!FG8@!}E$1SV!2WYS8!5Lc$VYQVYp!#:v%8Vp+08Up!#aC&!#aR+8p!#aR&4!s:+Xp!#EQ/!#RU+!#tO0!#E8<3!#Dw~!#Dw97!#DwB!FGV08Z!#DwQzQU!4iw%!#AB'RO2SVZQV!396-8VO2SV!2Wc3U!$Gj%V\QV4QV!'8I08XO2SV!2Wc9U!$,}%V^QVCQV!,,X-8TO2SV!$,m&VBQV!#DL$!#E9EV!&NM%V`!#E90!2Wp$V!1~L-8UO2SVa!tf4!$18%VbQVEQV3!#EJ?W!#EJD!$1M%VcQHoQV5O4Q!#H6'VAQV7QU!4j>-8:!#E=%9!#E=%6!&0i2!#6U@Z!#C%KQ!#B|A\!#A25O!#Bo1d!#BoL[O4SVe!#Bob]!tc6L!#BoDe!vR&!#A<8\O4SVf!#A<%g!#BuE]O4SVh!#Bu;T!#:&%LQ6@QVh!#BuT!vJ$!@9b$SVjQ!#Bu-G!#Bu9\!#BN0n!#Bu9!sM2j!#Bu9\!#Bu,f!#Bu9!sJ$SV!AZ4%!#Bu0j!#Bu-b!#Bu9!t3%Vk!#Bu3p+01B!#Bx9[!#Bx,VV!#>xN!xT$l!yO/@!wn&P!#B@'!#B0BQ!#B'8[!#B'-z!s|&K!#B'1l!#B'/^!#B'1l!#B'6i!#B'J\!#B''m!v1O!{-$nO3SVo!#B'-p+01A!u<&Q!v:%SVpQ!#B1R^!#B17!t'%!#B4&!#B#N^O4SVq!#B&'rO!#B&I!uO'VNQVoQ!#A}@n!#A}I!#5<:!y{$s!#5<b^!#5<+!#RR8Vs!u4&!#3F8]!#PpL!vs$t!#4y;U!#KK&Q6@QVt!#4y8Vg!xL0H!#4Q9]!#4&0o!#4Q9]!#Po3U!sM>!sJ$g!#4Q9!sJ$SVu!#4Q6g!#4Q-c!#4Q9!t3%Vu!#4Q7C!#4Q9\!#PK@!#42$!#=9$!}`&oQVp!#4+\\!#4+-{!#9r+c!{?2!#4+,_!#4+1n!#4+6f!#4+J]!#4+'v!#4+8VqO3SVw!#3j2B!tz&R!#NrY_!#3g;B!#3gW_!#Nh,x!#3dJvQ!#3d+w!#3d,Vr!#3J>!#NGf`!#NGC!&lq@!{D$1SV!>}jS8!Fg;$VzQVzp+08[p+08Zp+08Yp!#xt&!#y'+<p!#NL&8!s:+\p!#Nt&Tp!#lJ/!$2O0!#N[<7!#NG~!#NG9;!#NGB^!#NG0^!#NGPV8QV!3sv%V[QV!2mZ-8ZO2SV{!#Jy3!$@&%V|QV@QV!:nq08\O2SV}!#M<9!+h_%V~QV_QVBO4Q!#Ne'V^QV>QV6!#N,H!3S+%W0!#N,0!8e&$Vb!t_/YO2SW!6XF&V`QVZQV!2<I?8[!#MtCV!'@i%W2QHoQV!3wK-8WO2SW!&x<&VcQVCQV5!#N%->!#N%%=!#N%%:!#N%1!#=y8^O4!#=vb`!#=v,!#MYM!=uf+!#>58`O4SW!#>8$SW5!#>;EaO4SW6!#>;;X!#GF&Q6@QW6!#L6T_O4SW!=bc$SW8!#7H/K!#>c9`!#><0r!#>c9`!#L]3U!sM>V!#LZ%V!sJ<SW9!#>c5W8!#>c-f!#>c9!t3%W9!#>c7F!#>c9_!#L6-x!#I'N!xT$:O!#L6,D!wn&T!#L6b_!#?0-~!s|&O!#?00W:!#?0/b!#?00!sD$!#?02W7!#?0J`!#?0&W;!v1O!{-$<O3SW=!#?J2E!u<&U!#L6%W>Q!#?MRb!#?M;E!#?MWbO4SW?!#?P&W@!#?PIW;Q!#?P'W=!#L6@W<O!#L6DQ!#3o;`!#3oAa!#J~L!uc$A!#3i;Y!#Pu&Q6@QWA!#3i8W5!w<0L!#3A9a!~r1s!#3A9a!#KM3U!sM>V!#KJ%V!sJ<SWB!#3A65!#3A-g!#3A9!t3%WB!#3A7G!#3A9`!#J~@!~z%!#J~-W=QW>!~t]`!~t-p!#Y,-!~w2<!~w0c!~w2<!~w74!~wKa!~w+C!~w9W?O3SWD!~]3F!tz&V!#K%Yc!~Z<F!~ZXc!#K%+WE!~WKCQ!~W,D!~W-W@!~==!#K#f!G'gC8!&g1A!+xQ$W!%;&T!G'g$WGQWGp+08_p+08^p+08]p!$7I&!$7X+@p!#K+&<!s:+`p!#KT&Xp!#rM&Op!$F`3!#K;<;!#K#~!#K#9?!#K#Bb!#K#0b!#K#QDQV!2_W$QV{QV|!#GR-^O2SW!5Gy3!#KV%SWIQW3QV\!#K#0`O2SW!5Gy9V!'c|%WKQV]QV^O4Q!#KR'V~QVaQV!%w'HV!$Ej%W!5Gy0W!%;#$V!$TE/]O2SW!2p@&W0QV[QVb!#K#?_!#K#D!+mO%WNQHoQV!%zX/[O2SW!2pJ&W2QV_QVA!#K#-B!#K#%A!#K#%>!#K#Gb!#<lAcO4SWP!#G|%Q!#<rEdO4SWR!#<r;[!#5z%SQ6@QWR!#<r9Q!#5T/O!#<r9d!#<K0v!#<r9d!#I\3U!sM>V!#IY%V!sJ<SWS!#<r6Q!#<r-j!#<r9!t3%WS!#<r7J!#<r9c!#<r,WE!#F&N!wS$TO!#I5,H!wF&X!#I5bc!#=?1C!xG,!#=?/T!#=?/f!#=?1T!#=?6P!#=?Jd!#=?'U!v4OeO4SWVO3SWW!#=Y2I!u<&Y!#I8&X!#=\Sf!#=\;I!#=\WfO4SWY!#=_'Z!#=_JU!#=_,W!#I8AVO!#I8B!u?+!#3-9!z$$!@,#$SW\!um0P!}u:e!}N1w!}u:e!#H83U!sM>V!#H5%V!sJ<SW]!}u7\!}u/k!}u:!t3%W]!}u8K!}u:d!#GiATO!#Gi2WQWX!}P]d!}P2!#T`'!}P2V!}P0g!}P2V!}P7[!}PKe!}P+^!#Gi9YO3SW_!}63J!tz&Z!#GiYg!}3<J!}3Xg!#Gi,`!}0K^!}0-_!#Gi-Z!|n;!#Ggfh!#GgC!GDl@!{C$1SW!<[?S8!GDl$WbQWbp+08cp+08!s0$ap!$:4&!$:C+Dp!#Gl&@!s:+dp!#H<&\p!#km&!ta$!$Yu1!#G{;?!#Gg~!#Gg9!GDoB8f!#Gg0f!#GgQ\QW!6|m%WHQW!5T1-8bO2SWc!#Dl3!3$o%WdQWOQV|!#Gg0dO2SWe!#EN9!$g5%WfQV}QV~O4Q!#H:'WKQW1QV^!#GgH!3Eg%Wg!#Gg0a!{K$W!7E0-8aO2SW!0r\&WLQV{QV`!#Gg?c!#GgD!$hl%WiQHoQW!$>f/_O2SW!0sN&WNQV]QV!-fO-8F!#Gg%E!#Gg%B!$:k2!#;E=!>;R&!#3y/R!#;?9g!#:p0y!#;?9!sM2u!#;?9g!#;?,q!#;?9!+`B$!#;<4!uI?gO4SWkQ!=iY&!tU'n!#;a9h!tU-r!tU:!sJ$!#<&7N!#<&9g!#Fy-`!#CkNhO4SW!$6@/L!#9R%\!#Fybg!#<O1G!t#&W!#<O1!$6C0j!#<O1!$6C6Wk!#<OJh!#<O'!$6COiO4SWnO3SW!$6C3M!u<&]!#Fy&!$6CTj!#<l;M!#<lWjO4SW!$6C'W!$6CJW!$6C,W!$6CAW!$6CB!|8F!z%$s!|84o!|8:i!|8-s!|8:i!|8<O!|8:h!#E<A!$2#3WoQW!$2#]h!{k2!#Pg'!{k2!$2&0k!{k2!$2&6Ws!{kKi!{k+t!#E<9qO3SWu!{Q3N!tz&^!#E<Yk!{N<N!{NXk!#E<,v!{KKt!{K-u!#E<-!$2&9!#E:fl!#E:C!G[/@!{>$1SW!H6&S8!G[/$WxQWxp+08gp+08fp+08ep!$1#&Gp!$16&Hp!#E?&D!s:+hp!#Eg&`p!#f$&!$Z31!#EN@!G[/~!G[/98G!#E:Bj!#E:0j!#E:Q|QW!5_-%WcQWd!#Ae-fO2SW!4\]12!#Ei&SWzQWjQW!5_-08hO2SW{!#By8W!6-v%W|QWJQWKO4Q!#Ee'WfQWMQV~!#E:H!$XA%W!7Uj0Ww!{K$W!39P-8eO2SW!4\'&WgQWHQW0!#E:?g!#E:D!/-3%X0QHoQW!5_--8cO2SX!$3<&WiQV}QW!3GT-8J!#E:%I!#E:%F!$Y#:!#9`8!>Bm-!#9]&q!#9]9k!#9],u!#9]9k!#9];R!#9]9k!#Bo-v!#?aNlO4SX!#8X'p+01P!#7,%`!#Bobk!#:&1K!t#&!>HQ1X2!#:&/n!#:&0!sD$!#:&2!wM9!t>$!#:AHl!#:A&X3!vKOmO4SX4O3SX5!#:[2!$vF&a!#C-%X6!#:^Sn!#:^;Q!#:^WnO4SX7!#:a&X8!#:aIX3!#:a+X5!#C-@X!#;h&!#:{:!u;-S!zz:l!#AY@!z[%!#AY-X5QX6!zU]l!zU2!#KG'!zU24!zU0o!zU24!zULl!zUMm!zU+9!zU9X7O3SX:!z;3R!u9&b!#ApYo!z8<R!z8Xo!#Ap+X;!z5K9!z5-:!z5-X8!ys7!#Ane9!+/'$X<!#Aq?\!#>%@!+Or$X!5T6S8mO2O6SX>QX>p+08kp+08jp+08ip!$#q&!$$$+Lp!#Av&H!s:+lp!#BF&dp!#`2&!$M]1!#B,@G!#Aq~!#Aq9K!#AqB!1Yk08n!#AqPWIQW!0V`$QWyQW!%6\/jO2SX!sg22!#BH&SX@QX1QWd!#Aq0lO2SX!'}]9W!3~_%XBQWeQWfO4Q!#BD'W|QWhQW!5g'HW!-:<%X!'}]0X!5T3$Wg!t_/iO2SX!'}]&W}QWcQW!4=O?8k!#AqD!'@h%XEQHoQW!1TU-8gO2SX!'}]&X0QWJQW!41Y-8N!#Aq%M!#Aq%J!#`,6p+01U!#8M9n!#8M,X!$C9N90O4SX!$q}/!$pD&d!#@Ibo!#8r1O!t#&_!#8r1G!#8r/r!#8r1G!#8rKo!#8rK!ul%!>oo$SXI!vNO1O4SXJO3SXK!#972!$ez&e!#97X92!#97;U!#97V!sv$!#??&!#94HI!#94,K!#@CAJ!#@C=!2&[%!zj8!wB%LQ!<iF,3!3tW@9!'lN$!&EN=!w\%MO1p+01hQ6HQXMO!&EQ991!&EQ:91!&EQR!th$!&EQ;!t8%N!t8;!GF`'!&EW8!sJ'Dp!GR^&@f{!&E`8!t7%X!s@:fwf0!&E`8!s^%]!s@;!&E`>91!&E`:91foO5fkOHO4!%FN?92p!GPS&ap!FRL&]f!x2$Up!Gut&Ep+01Af|fxftOA!#@?f!>0>%SXN!#@?=!Gxc@9!+&:$X!AIRS93!#@?$PQXP!vJ$p+090p+08op!#Z'&!#Z:+Rp!#xb&N!s:'!vS$!#@v,!#z&+`p!$C#4!#@]6!Gxc~!Gxc98!GxcB94!vn%Q!vG,4O2SXR!#@EOfQW!4sT%XAQX!/>=-90O2SXS!#>r3!1<,%XTQXDQW|O4SXU!s]/2O2SXV!#>/8X!#[;%XWQX?QX!'y,-8nO2SX!;8k3!#B3%SXYQXFQWzO4SXZ!#@iF!:;<$SX[!#@i0OO2O2QX!'Wk-8oO2SX!:6O3W!5m8%X]QW{QX0O4SX^!#@}<91!#@}CW!::0$SX_QHoQW!1Yo-8mO2SX!3}b&XCQWyQWg!#@}-T!#@}%S!#@}%!5[i/i3;7HfieldspB113;i3<5Hhead!s5$<pB0134!#92+MQX!/v0?!#9f$a!#8j$gQ6HQXa!#8j;!+SJ;9!+SJS9!+SJ&XH!#8S90!#8/$cp!#AJ$Q!sJ>Cp+01[f~fz!#8P9!+S?;90O4fvQX!,fo99!+S@;9!+S@B9!+S@;90fnO5fj!#8QD!w[$!#;L$p!Fc^&!?pc9!#;V&Tp!H/Z&Dp!%w&%wfsOAg06BKp!#5x%6Ip+08BO!$^X-!s{82O!%<U'=F!79\$!tc$!#76=Q!#7d&!#7<+3PO<SXbp+03J!2$c$XbO1!88de9!'k[%SXc!#:K=cQX!?11KXRO6SXdQXd!vJ'!#9{,!u\,!uk$S!uz+!v#+93p!#S<&kp!$5#4!#9{E!'k1~!'k198!5mxB9!++W$Xe!#9v+!'kT0!#7D;!s+$WgQW!%DL$QX`QX!'i<-9!x'$!-cs&X_QX?QW}O4SX!#QH-93O2SXh!s{0!#8<&!w1$O2SXi!#89$X\QX^!#9+F!1j9%X!;F+0XQO2SXkO2!#;h$XSQ!#;9+!#8X52!#8X:XWQHo!#;=$XXQ!#:f$O4SX!y1$!'jH%8!'jH%3!'jH'!9MK?<!s27!s%2!9Mr95_O1SXmO1SXnO1SX!:7j$1SXp!s,%!;FN%SXrO1!s$ASXs!8;w%X!3al$Xtg01W4SXug01W`SXv!8N^5!s~$2!8<%7!tQ$!so$w!sD$2Q!tv%x!3%},!ug$!u0%yO1SX!<~8%SX{Q>gQXxQX!<~-$X|O4SX}!8<l%!w2'5E!<|w%lSX~!xR$kQHcO3SY!7F-&!t80!w&/!s5/v!tA$Y!v$,Y2!v70Y3O2SY4!sy6!8=8,Y5O2SY6!>S:0SY7!x|8!8=L1XtO2SY8O!8=L1rO2QY8!8=L2Xt!8=L@!vD$O4O2SY!:8+$!8=L%!s^$Y9!GC`$^XSY!<c|$!8=NHWzQX!'vr%XXQXYO4Q!#DM'XWQXi!{w$SY!,c+-9!tR$!5GZ0Xj!#Ey'!}7&!~,E!%Q5%Y!4\u0XeO2SY>O2!#3}$XfQ!#3_+!~,63!~,<[!~,$!#3g/!#C3$!FrI$8U!x'&R!#C2,!%%g$`!z?%Q!z:,\O3!9OU%HrQ>oQXx!s@$|O3!s?/?|O3!y>-101QY7g01c1SY?QY0QHqQY3QY5Q?0!{j$!GcE&!zG%@!s4'5O2O9O4QY0Q5EQ3pQ5Ef0O2SYA!yD&!tg%Y>!{{$f0O3!u#$!sA-Xc!sA,!#Poe!'c:$YB!#j0?!5sZ@9!'xZ$Y!,P<S9!'c]$YDQYDp+096p+095!zE$p!#i-&!#i=+Wp!#=|&S!s:'97p!#QI/!$,d1dp!#>3C!'c]~!'c]98!1g9B9!'r2$YE!vG,9O2SYF!#PoO}QX!'b%$!|v$_!~C/5O2SY!6;n&Y=!~}$!'an,!vw$O2SYH!~<:!$+#%YI!}5$]O4Q!#>M'X[QXA!}Q$!#3,EX!'dc%YJ!~b0YCO2SYKO2QXTO4Q!#4='XjQX`QX!/G6,!#3;5!'chD!#5k%SYLQHo!#5n'Y;!#3L+Y!#3'$f1QY4Q!#8n2p+08!'cf%3!'cf/i3=1KpB113=f1!}i1N!#;%%MQ5FO3Q@^!#I]%1[QHdO3SYNdSYOQYN!#bj%Hd!sD$!si$6\!uS%!v;'!3?0$YP!#3=$Q!sx$!y,$jf1!3_J$6!s`3!vj$1[O2SYR!tP%!2iY$YP!t5/!%m}$2SYS!sz-SYTf0QYEg01dnSYU!s1%fSSYVQYE!3/K98T!tr%W!2gI88!3YY$YX!2c+PYFO6O2SYYO2SY!DSa%3hQYWO1SY!9V3$hQYXO1SY\!s1$YO1SY]O2SY^O2SY_!2gG8YWQY!<l&&Y[O2QYZQY^!2gGJYXQY!9<3&Y\O2QYYQY]!s7']O!2gG&83O4QY_!2gDZ8!9_i$Y`O!4A0,Y`O1SYa!7{]~!7{]'9HO2SYbO6SYcO2SY!:6F/Y!:6F%!2g>68g!x[%e!sW0e!sW%!2XSK!2XG-!2X_/!7{l9!2_Ni!2}bC!4,M\!3{`+YfQAVO7SYg!7ymDQ!2`<'!4'a%YhQ1\Q5IQ3Qf!9[/&!#oA$!s++!3A|D9!/gU$Yip!-on&4O!7l;-!2\4~!2\4~!2\4+!|K$j!#5p-Y!9jc%Yk!#5h$!~B&\!#5e+1!#6`$l!sF&VQ!7yH%3SYm!v{%SYn!s>&1f0O3SYo!sd,!<h-$Yp!sd$SY!>0d%QYq!sX&3f2O3SYr!s>%g01gl!t@%f1n20!#9h&1!>\P&!xm$!<x6&Ys!t}&Yn!xN$!HGU$bSYtf0QYB!Gf|%SYu!#9]%!s9$O3SYvQ=!$/mg!'c?$YwO2SYx!#Df=!1`v@9!'nB$Y!%UaS9!'ce$YzQYzp+09:p+099p+098p!$/&&!#mZ+[p!#Dk&W!s:'9!#LZ$p!#[i&!$0Y1hp!#DzC!'ce~!'ce98!'ceB9=!vn%{!vG,=O2SY|!#DfNXCQX!;$h%YGQY!-2q-!#E\$!,Me3!#E=%SY~QXVQX_O4SZ!$gG-9;O2SZ1!#Bk9!'aU%Z2QXhQX[O4Q!#EM'YIQXSQX]O4SZ3!#D}F!2Um%Z!#DL0Y!%Um$X!-v}-98O2SZ!,LS&YJQXfQXTO4SZ6!#E2=!'ctDX!&$#%Z7QHoQX!7Rj-96O2SZ!'H>&YLQX\QXY!#n$-]QY!s-$!'ct%3!'ct/!#BI:WO2O2SZ!3zl98!8O1$Z!3zl&YzO2SZ!wW$!3z9+Z9O1SZ!3z9&Z:O1SZ>!s1$;O1SZ?O2SZ@O2SZ!3z99Z9QZ!3z9&Z=O2QZ<QZ!3z9KZ:QZ!3z9&Z>O2QZ;QZ!3z9&Z!3z9+86O4QZ!3z6[8^!vG%B!#?n-ZB!#?n$!#Au~!#Au$KO2SZCO6SZDO2SZ!:fo/ZE!#Au=!45@$Z!:ex/ZF!#AuQ!2sJWp!9TO8!Gi#<!8h521Q>SO!H%x%!Gih-!s2'!4>^`4Q1GQOaO2SZGQ>VQ52!3\Y&!8S~_2QARQZG!sr3@x!8=jI!vU'VUQYhf3!#Bj4!3Ir'=!#7tA!/a'$ZHfRp!2]p$!t:$!#Bp~!#Bp~!#Bp3pB213=!s4$[!s2,!s8,013=!#B,%YMQ?QO3Q!#S%:YQ!sF$!#Rd8YR!sc%!#RQ4YS!s]-SZIf0QYEQ!#DU,Yk!sa%!#DJ1Yl!s=&YQYm!%@h&SZJ!s7$oO!#UR&Yp!sM$SZK!#D&%ZK!sH$r!sY'g01jS!#C{C!>Y#&ZL!tV&ZJ!yY$`!s+$_SZMQYu!t#$vO1!=wE&6D5QY6g06ESSZNQ!=wC$HHO1SZOQ>dQZ!G?Y'<QO`O1SZPO1SZQO1SZRQ>gQZOQZRO2O3SZSO2Q1t!=x%$ZTO2SZUO!9535!#m71!#p28!s/$!GrR@SZVO2SZW!w_&3SZX!95r2ZU!#dw$2QZXQ3pQ1;QZ!=_m%!s1$QZW!95r/ZU!#XW&!6=7%g02:3SZYQY5QZUO2O!=TP&Y6Q>oQ1@Q1:g06F3SZZQ1@QZOQ>cQZSQ1^!:?#&SZ[O5O3O3SZ\g06F[QY6QZS!sr$!tV&\QZW!961k9!'f9$Z]O2SZ^!#HB=lQY!,n8KY|O6SZ_QZ_!#G;'!#Gr'!#Gc,Zp!#{`&Xp!#H--9<p!#f//!#|X+!#GrJW!#Gm~!#Gm9[!#GmB!'~f$Z`!#=T+>O2SZa!#|QKXYQX!&`C$QZ8QYLO4SZ!;Ji+9:O2SZ!%1l&Z7QXhQXWO4SZ!$k~-9<O2SZ!%1^0Z4QY<!#FG$Z5QZ6O4SZ!<9wD!#IE%SZ!%1B0Y!,n&$Y=O4QY}Q!#I%+!#Fw5;!#Fw:Z2QHo!#I,'!#Ht$SZh!#FN$^QY!zP$]!#FN%Z!#|G;<!#x=6!s8'ZQ!~{/i!#364j!#{J%Zj!#4_$kg06H9!9J\+I9O1SZl!#{++!sk$2O3!}f$SZm!98//!uU0bQ!wo/!v=%ZWO2SZn!wz$O4QZeQ!wK'!uo,!#5i2!#~?02=O1SZoO1SZpO1SZqO1SZ!#~'+2SZs!vV8!#yy1ZkO2SZt!#yy1Y6O2QZt!#yy2Zk!#yy@!u|$O4O2SZu!#yy-!s^$Zu!98GVX]QX!1CR$QYHQYIO4SZvQ!#Op'Z2Q?`!yR$!{]/=O2SZ!/jy0Zg!#QA'!zg&SZx!{]E!&jU%Z!/j]0Z!+q4$YLO4QZcQ!}&,!{]6<!{]<4!{]$!}?-O4SZz!xl%_Q!x,%^!x,&[!#y{3k!#8j$!9K2/QZW!9K,5!{},!s+$5aO1SZ{!{]%|!{f'}O1SZ~!9KL%Z~!{k$[0O2S[1!#=?+B!>$F$[2!4Qk$Q[2!3Um'3[f0Q=!1j\'g02=cS[3Q1:g02>LS[4!s1&jS[5f0O1O4S[6O2S[7Q>Bi3>2bs!?4#$!$Ss'>0!&&y0!{p0!#>^4!u\/!#>a$f!~E3!s$3S[8O2S[9O2S[:!#>j'[;!#>j3VQ[1!x/$!sB%NzQ!4T&%SQ@OQ[9O1S[<O1O2!sA$VQ!v@-f0Q!uY$!uS5S[=Q[:O3i3?1!2e7$?!tG&[9!w8&[!{E$!tj,Q3pQ[2Q[:!|l%!s1$!sE$eQ!w2$Q!w,$Q[5Q?m!te$O1O4g06HeS[>!s7%6!wy,Z!#3i9<!s+4!sA-5b!vrC?O2S[@!x{$g06J<S[A!t?+[?!6&i%[<!#=L&O3S[BQ4jQ[<Q=RQ[@p!'q;$!:K92[<O2S[C!#C%%!sA%g02h@S[DQ!sh$O2Q[CO3eQ@!#Au$lQ=RQ@RQ!wa$3e!#Cl%!3_d$[?Q!9r0-[E!#D%'[@Q[EO3eO<O!9l_3ZWO2!xy'@>!y-+!#D$&ZW!9Rk+[0O3O3S[FQ@=!s?$c!s9%!ti$[2g02D_S[G!v8,FQ=R!yI$6!xz$>S[HO5S[I!xN&!x]&I!x`$2!#D>i!+#a$[JO2S[K!#D>=mQZ!,,{KZaO6S[LQ[L!#Cd'!#DC'!#D4,[p!$@}&Yp!#DW-9=p!$'L-8mp!#DCRX!#D>~!#D>9\f0QY!,l6+9!{j$M!#Cs?!#:e1Zn!#:e&ZwQ!#:9&!#8]C!$>]<!#5}-!#5q1!#AT4}!}v/N!~15O!s95!:dM$@Q[P!#8z$Qg02F?S[RQ?eQ5F!#Ap%!#Ah-!sl$!sR$S!sD7!7<y$3Q[0O5S[T!#B-<!vV1[:!vV@!#Pf4!#A[/[U!vu8O7S[V!#A^/[QO2S[W!#A^1ZsO2Q[W!#A^2[Q!#A^@!uT$O4O2S[X!#A^-!s^$[X!>1k$GWS[YQ!>$C/3[!#3,%[H!#8r%!:df3g02JLS[Z!vt$;Q[Sf0!#@o<!s+$XTQX!-wi$QZ5QYJO4S[[Q!#JT'Z4!zY$j!#B@0>O2S[!$Y+0Zy!#Ko&!#AJ&S[]!#B@D!1`7%[!'q%&YxO2QYIO4!xT0Y<!xT$S[_!#BI==!#BI;gQHo!#D'/O4S[`O4O5p+08`!#7e&s!:eA&8_Q>B!sC$!AOi$!#Y5$!#F2%[VO2S[af0Q@DQ[aO1O;!#B`+[9Q!:$y,!#A`7\!#A`&!#>V9!uV&26O2S[b!#?}+c!#?}2[8!:#c&!sB%!#?}126O1S[d!#?}0[=Q!sz'!#?U'26Q!#?U/b!#?U2b!#?U+b!sE$!#?U62!:`j$4Q[>!s2%!#?P,[Q[9!uj&A!s9,8!#>J&d!#>J-eQ4jQ[d!{M$9p!+Dg$!#>J3dO2S[f!#>J/Q[DQ!sc$O2Q[f!#>E6d!#>E58!#>E0g!#>E+9Q[g!#>E9[9!:'~/!wN'!#>E&[9!:'~$[hQ@=Q[9!:'~0[2Q!#>5'[Q[h!~-%O5S[i!vz&!sK&i!w4$!#>%j!?^]$[jO2S[k!#>%=nQY!%GwK[MO6S[lQ[l!#=O'!#>-'!#=w,\p!$@x&Zp!#>B-9>p!$Au&!tI%p!#>-RY!#>%~!#>%9]f0QZ]!#>%+@O2S[m!#>%?!#6N1[:!#6N%S[nQ[\Q!#5}&[`!#:T$`Q!#:5$_!#:5%\!#>+M!#Lw43QI!;4l$[o!s,%!$Q2+[!<td3S[!<tT&[!<tT$[sQ!#=i1!;vb'1tQ[!<tW%S[t!#=i2Z!9j\$[uQFQO5S[v!#=g5!uu%!#9;1[b!#9;/!v93!#Or7ZqO1S[!;wR-[x!v`8O7S[y!#=o0sO2S[z!#=o1[UO2Q[z!#=o3!<tRA[!<tR'[{!#=o/sO1Q[{O3dQ!#=j3\!~b+!#7/%!:{R4!#=e+t!#=eD_QX!<+p$QY}QY~O4S[|Q!#X\'ZgQ[:QY=!z=%!3Wb+!#F0$!7s?0[^!#Yj&QZ1Q[_!$%uF!/7s%\!#:d&Z^O2QYJ!#]z$!tQ&4QYG!{h$S\1!#=e=!+HR;ZyQHo!y;2S\2!#=e&a!#7,&U!#=e'`!#=e']!#=e4yO2S\3!#=e$\3!#=e0Yx!#YG%?gO2S\4O!>g28Z]!5#a$\5O2S\6!#=J'\7!#=J2YwQ\!3Nj$\!>Pc$!sB1!=O\%\8!#9~'\8Q\8!9}<5YxO2!sq'@>!s~+!9}-&YxQ?tO3S\9Q>r!u=$!>>y$!#mp'\9Q\8!#mpl!+Uo$\:O2S\;!#9U=oQZ!@^rK[mO6S\<Q\<!#8{'!#9Z'!#9K,]p!$ST&[p!#9n-9?p!$74%97p!$TL&!#9ZO!+UE~!+UE98^f0Q[J!#9U+AO2S\=!#9U9[}Q!}j5[b!}j0S\>!}m%\2!#6B$aQ!#5s$!+Q3%3]!#9UA!s//!#[[7!s%$!#b%$S\?!#9I3\@!s95A!#9\%\AO2O3S\B!9|R/!#O~-!sd$2!=/241tQ!t:$2O3Q?gO4S\C!#PA;!#5W1!#3w$\6!#nx%O4Q[~Q!vD5!#PI4!#9X/\D!vc8!#j~1\BO2S\E!#9U2!}s$E!#9U2\B!#9U@!uY$O4O2S\F!#9U-!s^$\F!#j~WWQX!%'[$QZcQZ7O4S\G!#=++ZyQ?`!#t+$\H!#Og-@O2S\!+[^0\0!z9$!#8:%\1O4S\J!#9$D!<@=%\K!w^&[KO2!#:V$\L!w}0Z8!wu$S\M!#9'=?!#9',S\!3Dq0[^QHo!|&2OO4S\P!xa%bQ!xB%a!xB&^!#k;5!#6\$Z^Q?tO3Q\6!#kF+g023XS\QQ\6!t]$2!$pr$\RQ>dQ\RQNnQ>g!s/%!{Z%SO2S\T!#9H6NmQ3=Q[J!#9K%U!4+O$\VO2S\!$$b'!$-B%\5!$,c%!v,+Nmf!4z#$O2S\XQ!sX+j!#9f/NmQ\5!sM+YO!9]m%!{}$S\ZQYUQ\5QYVQ\!=]E&Y`!$=v9!<]%$\[!$:5%\<O2S\\O2S\]O2Q1NQYaQ!$=n$\[O1S\^!s1$\O1S\_O2S\`O2S\a!$Xh9`!sd$!$Wq$aO2Q\]Q\`!$=nJ\[Q\^!sd&\^O2Q\\Q\!<eJ&\_!$=n+:O4Q\a!$=n[b!vd%b!$;g-\bO1S\c!$=q~!$=q+OO2O6S\dO2S\!$X4/\!$X4%!$=n7n!x#%f!sW0fO1S\g!$Xh~!$Xh~!$XhFNi!50,E!:kp,7!$XbK!$XX$!vj&=f!>Zd$S\!C::%\h!$Xk[!6>|$\ip!0#|&;O!$Xk~!$Xk~!$Xk;!#Eq'!#4O+Z!#4O%Q\YO3eQ>mg0255S\jQ\6g025aS\kQ\RQ1:Q\SO3S\lO3S\mg026LS\nQ\6Q\!$5e-\mQ\Y!#Fsl!+[|$\oO2S\p!#Fs<9!#CX$!~1I\=O6S\qQ\q!#FA'!#Fx'!#Fi,^p!$sN&\p!#G4-9@p!$W--!$tF,!#FxJ!IwU~!IwU98_f0Q[j!#4}+BO2S\r!#YJ?!#@41!#>N-\UO2S\s!$'$%O4Q\IQ\JO4S\tQ>BQ!#>,C!#G-B!#G47<QX!?+m4\u!s95v!#Fy&v!#>E$wg027kS\xQ\j!#F~&T!#Fc,!>r$0!#GA-X!?,C&\SO4S\y!#F~/!ub%!vP0L!#G+6W!#G++\NQ\OO!$U_%b!#Y`6!#Yc$pO1S\zO1S\!>tf+2S\|!vk8!#G62wO2S\!=O92\DO2Q\!=O93\w!#G6Ay!#G6'!=O9/!s^$\~!#G6W[QY!6|]%Z1QZ2!#J;$!#Dn'!#EM1[!>lK%]!%Y{$Y!&$Q09AO2S]!$\c0\KQ[bQY~!#t^$\MO4O4S]2!#GKB!%MN%]3!#GK&kO2!#H|$]4Q[\Q!#Hk+!#G:5@!#G:-]!9G}0\0QHo!#I'0]6!xr'cQ!xC%b!xC&_!#G78\jQ\sQ\lO3Q\W!#G7/8WS]7Q\WQ26!#Y09NmQ]!5A,%]8!4bU$]9O2S]!$0^+]!$0^3\V!#F'%26O2S]<!uO%=Q!sP825!sE%>Q]!=yl$;Q]>!#YU']>Q]>O3eQ]=QZYQ25Q\V!#9#$!#Ye0!|6$!t8%Q@>Q\V!s3%!#Ye&!uY%3S]?g02;YS]@!ul'!#9r']?Q]>!#9rl!+k$$]!yy$B!#9r=1Q[!,kqK\rO6S]CQ]C!#9@'!#9w'!#9h,_p!%-G&]p!#:3-9Ap!$j#/1!#9wS\!#9r~!#9r9`f0Q\:!#9r+CO2S]D!#9r3!}Z5!}0%!s2%!#9x1]8O2S]E!#9x+]5Q!|eF!#9o<<!#9o6!s%2!s>$DaO1S]F!#9c%]G!#9v3]H!s95I!#:1%]IO2O3S]Jg02=7S]K!#Z1,!#:1,!si$!#:1,!sA/!8b\$3QDgO4S]L!#:1/!vaJ]:!vV<!#:12<Q!#9y/]M!vu8!#9y1]JO2S]N!#9y2|O2Q]N!#9y2]J!#9y@!uY$O4O2S]O!#9y-!s^$]O!#9yWjQY!8&-%ZeQZ!#@O%!#7U'!#841\:!#9y%PO2S]Q!#k4%!#9|-BO2S]!#Ay0]3Q[bQZ7O!wF1YH!#[1$]S!#:5$T!#:5A!#;p%S]U!#?4&;O2QZ!s9$V!#;~/?`!#;c/!#:C5A!#:C/W!t90\KQHo!#;{/S]X!y+'dQ!xe%c!xe&`!#ZT;]EQ26O3Q]:!$Ft0]:!$':C`f0!5pG01;Q>oQ1CQ1:!$%B,CQ!$Es']YO3S]ZO2S][!$'m11!$'m,g02?jQNoO1S]\O2S]]!#;>+^!#:l2]9!$#\&]^Q@BQ]8Q2!A~w$Q1V!zL$9!sM&1[!}<$!4xT'NmQ]P!4x%,]_!#[|%!ud8aQGn!ue-!u7;!tz+j!$,T/NpO2S]`!$FI7!sqC!$,j']\!wU,?`!t9,!$,j&]]O!$,j&]]!sE$e!wW;QNp!wX%aO3g02A_!w5$!$,u-!#yL&]_O2S]b!uq,p+02KO6!vs$!E8<$!@K@'[!#>`2]:!$+C/!wr'!$+C&]:!$+C$]cQ@=Q]:!$+C<_Q]c!5w6'>8Q]Z!v8$>S]dO5S]e!ud&!us&eQ]]!$+Tl!<+g$]fO2S]g!#?<=2Q\!-j'K]DO6S]hQ]h!#>b'!#?A'!#?2,`p!%$f&^p!#?U-9Bp!$aN/2!#?AS]!#?<~!#?<9af0Q\o!#?<+DO2S]i!#?<+S]!&f|&!#6d4!#6:1!#;\%b!#K#+]WQ!#5VE!$+\B!#?43Z!?Du/S]!:oB4]!:oB&]!$'d$]mQ[Rg02FkS]n!$C<,!#>P-!:oJ%S]o!sD3Z!89G$FQO5S]p!#>i0!v3C]]!v'4S]q!v-%!#Qo5<Q\zO1S]!$CB'S]sO2S]t!vX8O7S]u!#>r0mO2S]v!#>r1]MO2Q]v!#>r3!:oFA!ub$!#>r$w!#>r/mO1Q]w!$+T7!$?J&]b!:~d$!~~']d!#6%%!$+d=]o!$+dCY=QZ!+f5$QZwQZgO4S]xQ!#Qr'!#qS'!#?]+o!#?]%yO2S]z!#qi%!#?]-CO2S]!&T-0]UQ[b!#S[4Z5!$`#$]|O4S]}O4S]~!#?`B!83d%^!#AF&\pO2QZ4O4S^1!#Ae>NmQ]y!#;O+!#Te$!6gv?9!,66-S^!$,a0]3QHo!#B#']SO4S^!1n\$5p+08e!w|'M!$,a'd!$,a'a!$,a3]uO2S^4!$,a$^4O1O;!#7{%]jQ!{D'!zr:!~L=!#}b:!~d1!%f0'^5!~U3!s$3S^6!~e&^6!~9$^7QXug02LWS^8!~b6!sy$2O3Q!%eh$!%e`1!%gb&O1S^9Q!%eU$^9!t#%:O4S^;!~y&!ux'!%eU%2MIS^<!%QU%]\QHcO3O1S^=!#JE5!s%%!%e61^>O2S^?!sU6!#3-,^@O2S^A!%e61^B!#3?9!#3</^7O2S^C!#3<2tO2Q^C!#3<2^7!#3<@!u}$O4O2S^D!#3<-!s^$^DO3dQ!%e17!|Z5!|02]]!{h'^2Q^3O4S^EO4S^F!{$$!%bk$!,=k%3a!#H'3!%bk&!wP0!;Wv$!{b&t!%bp+^:!%bp,]t!%bp6^BQY?Q^=Q]sQ^>Q^@!%bk%^!>UZ&^>O!5:j&^@!%bh%!#IA+Q!#IACaf0Q=Q!#I</@Q!#Dc/@!#I<'O3S^GO2S^H!#I9@MgS^!IQ~&!&$v8DO4S^JO2S^KO1S^LO2S^!L\L&3S^N!#Ia3P!#Dz&^NQ@B!#OM$!#Ia/P!sM&!#Ia/]y!#IN>bQGn!ur%!uG@Q!uBBEO4!;^E$S^O!#Ix7@SQLmQ!u`%!8qx$!#J&6!tR;!s{'!#J&'^LQ!#J&-!tC+!#J&&^M!#J&'^MQ^M!#J&&!xE6g02Qh!th$!xM%g02S:!s6%!#J-,aQ]z!vF$g02TY!s;+\o!$Q#%!7kT'!&/%;!x]$!?L{$1Q!?Vo+Q!<5>&Q!&'N9Dp+01CO5S^RO3O2!7mN1p!It\$!sy+!s>'Q6HQ!t<2^P!tz4L!#tq:!sw5!#JC'!&0GHD!&0G$!so-!tD,C!tDE!sS,N!tqN!K+i%!s>73!t'8Q!t'E!wj2!=4k%QQ!wT$!wV,!sz'p+01W!seDR!se3!ty-1o!ty6p+01S!s>:O!uQ8W!w'OX!sSMp!KJV$!uW1f~!u@4!&1b9!tP;]!wP[S!vi;!&5N@DO5!t%$!$[l'!s$US^SQ=UQ^PQ=QQ]zfCQ!$\C3^PO2S^T!#mq%!$\C+!s`$O2Q^T!$\+&lQ=!;Mv%!s1$Q@RQ^P!$\K4\o!>[Q&^U!#no+zQ^U!$\F&3=Q]y!#W>BQ!#W>0P!#W>1Q!#W>$^VQ@=Q]Q!#W><`Q^VQ=QQ>8Q^G!#W9%^WO5S^X!#9-HC!#9-+Y!#Wh+^XQ^Y!#Whl!,`\$^ZO2S^[!#Wh=3Q\!7z@K]iO6S^\Q^\p!#W6&!#Wm'!#W^,ap!%8a&_p!#X%-9Cp!$tx/3p!#WmR!,`2~!,`298bf0Q]AQ!#Wh'EO2S^]!#o~,!#DO%Q^Ap!#DP6!#V}B!$J+3[o!#Hl0^!s5/!s9%_!#K>&_!#J=$`!#V}$jn!$s88!si$!sO$aQ!$\7&^b!$I];!#RP1^M!#R2&]{Q]}!$E`$^E!#Yl$!$SV&1!%5u4<QZoO1S^cO1S^dO1S^!@2V+2S^f!vL8O7S^g!#J[0`O2S^h!#J[1^AO2Q^h!#J[3`!#J[Ab!#J['i!#J[/`O1Q^i!#Vq7!$XV&]z!#Vq$=QQ^W!#Bk%!#Vl=^a!#VlDLQY!2D=%[\QZyO4S^jQ!#nb'!$$t'!#4x']A!$X$%!$%+%!#Vf-DO2S^!0Oc0^0Q[b!#pH4Y}!$tM$^lO4S^m!$JyC!#X`%S^!-eU$;Q]BO2!#Xk$^o!yA0]]!#XM/!#7%1!#5R$!#VC-p!t90]UQHo!#Xe']|O4S^qO4S^r!#VF&f!wQ&^A!#VF'e!#VF'b!#VF3^gO2S^s!#VF%s!$]%,^K!tm$!%j\d!,\O$^tO2S^u!#6e=4Q]!MQDK^]O6S^vQ^v!#63'!#6j'!#6[,bp!%'0&`p!#6~-9Dp!$m\/4!#6jS!<qB~!<qB98cf0Q]f!#6e+FO2S^w!#gO,^x!#4\8!|@2?`!$2-$^yO4Q^kQ!{F'^r!#4_$fQ!#4$$e!#4$%b!#Tx,!$Ox01X!s+$!y:$!tKJ!{\%Gn!}U,!tPXj!$2W&6K\Q!%UI$!%UA'!$ZW$!s/$!#7y$zO2!#gh$1!zy,!%Tv,!:3E$S^{!#P;-1;Q^!?6;&;Q^{Q^{!#P;/!%S0-^zQ!%R}$S^|g06M8Q^z!5nN&1;Q^|Q^{!$1E/^x!vGK!ts&XO2S^}O2S^~!vU2S_0!vXH!#<R3<!#<I0!#<X-7!#<5'_1!#<H3_2!#<H%_2!v|$_3g06NT!#`Z5!sc$2O3Q^zO2S_4!#<</!u,%!uv0o!#gl5^{O2S_5!#62&^pQ^q!#o5&!<n|4<Q!#<//_6!y[:!#<+/_3O2S_7!#<+2fO2Q_7!#<+2_3!#<+@!u\$O4O2S_8!#<+-!s^$_8!$'kVYIQZ!/\r%[~Q[^!#?L$!y>&UQ^~QZ2!#;-0EO2S_!1mD0^nQ[bQZgO4!w'0Zc!$^>$_:O4O4S_;!#jkB!&|x%_<!#;-&gO2!#=,$_=Q]RQ^y!#:x=D!#:x-_!,:[0^0QHo!#<w'^lO4S_?!xX'gQ!x9%f!x9&c!$'?5!|t$!$>Q-6O@Q^{!%K+3!#if7<QD`!{P5@O1S_AQ!%K0$_!$gf$_!=uR$!#3N6!t%;1<QO3O1S_C!t13!zd%D!#3~1_D!#3~'_DQ_D!#3~-g06P^Q>ng06QFQ^{O1!%CN&@Q_B!#Q7%_Eg06QnQ^{Q!t}$!#47&_EQ_D!$>Vl!6:n$_FO2S_G!#=o=5Q]f!#=oKwO6S_HQ_H!#=='!#=t'!#=e,cp!%&v&ap!#>0-9Ep!$qv/!%`;'!#=tK`!#=o~!#=o9df0Q^Z!#=o+GO2S_I!#=o,_!'hd&!}W5!},%!~l&3Q_5!#8n&_>Q!|OF!#N96!#NB4!#NT7!s>-_!$q-,S_K!{K3S_L!s95M!#9=&!#=;$_Ng06SL!#9=6LO!$>B:!t9$2O3!{a$S_!<%P0!vJD!#4U$_DO2S_P!vU4S_Q!vX%!#N|5<Q^dO1S_!AJx+_SO2S_T!w&8!#9f2NO2S_U!#9f1_6O2Q_U!#9f3N!#9fA!<%l'_V!#9f/NO1Q_V!#9fWJQY!'4_$Q\IQ\0!#?R$!#7L'^~QZ4!#9f0!~`$!$<60_<Q[bQZyO4!w90Z1!#EQ$_!$&e$_Y!#MnB!/QM%_!>,W&^[O2Q[^O4S_[!#;M/?`!#;M/!#9t5E!#9t/!%2'0^nQHo!#;e'_:O4S_]!|K'hQ!xG%g!xG&d!#9t5_EQ_D!@N6,_JQ!yV'!y+:!#|tK<!s87!#X[-pO1S_!#XQ,S__!|}3!s$3S_`!}5'`!}5%aQXuQ!#}%+!#Xi,!st$!}6:^!sA,!&c{4I:!t?/b!#}F%_!@P&$_cO4S_d!}h&!vJ'!#xo1^}Q_D!#<&$eQ!&b}7!}9/fO2S_g!#|m1_h!}JHaO2S_i!}J3TO2Q_i!}J4a!}JBd!}J+j!}J0aO1Q_j!#|m;!{t5!{J2_P!{J&S_kQ_\Q!za%S_l!zd$!#|m$!zc=!#|m&_!$,A&_T!#|]+_!<Nz$!s?+!#|]5_hQY?Q_eQ_SQY3Q_f!#|]%_cQ!&`?'_f!#|U3g!#B`/Oc!#B,%!6cx%_mO2S_nO!$ZQ8^Z!6<&$_oO2S_!:]7&3S_q!#{K3fQ_!$l-$_qQ!%4[1]!6Tm$O2S_r!#B8+rQ_r!%4[5]gO2!sq'@>!s~+!$Yt&]g!%^v+_mO3S_sO3S_tQ>r!sB$c!s<$!#BP+tQ_r!#BPlJ!#BP$uO2S_v!#BP=6Q^Z!#BPJ_IO6S_wQ_w!#Av'!#BU'!#BF,dp!%3q&bp!#Bi-9Fp!$mS/!%^M'!#BUKa!#BP~!#BP9ef0Q^tQYb!#hs,!|U&Q_g!|V8!#7V9!#7_1!s823!sD3O!%hb,S_xO!#7>3!@rJ4_z!#7Q&z!|A%{!<1\;_y!#7Q/!%40-!t:$2O3Q_mO4S_|!#Aa0!#4$,!#3a$!#;c1!#Aa%p!#c[%!#;k&!#;h+!#A[5!#A^$cO1S_}O1S_~!uJ+2S`!#4Z:!#7<0{O2S`1!#7<2gO2Q`1!#7<3{!#7<A|!#7<&`2!#7</{O1Q`2!#A`W~QZ!'5B$Q]1Q\KO4S`3Q!#T$'^nQ^~!vN$!#Ac-GO2S`!,s+0_ZQ[b!#U04Ze!$X/$`5O4S`6O4S`7!#TNB!'Px%`8!#Af&uO2!#CJ4_P!#CJ%S`9!#Af;!-;~-S`!9>K0_<Q?`!#UN$`;Q]RQ!#CW$!x|%iQ!xM%!-;X%3e!#Af5!#6L$^[Q_sO3Q_p!$Xu,\QQ_pQ!%3u>^t!#8e$`<!$l=$`=O2S`>!#b{1_oQ!%3u'\XQ!sF+!%3c3_o!%3c&`?O!%3c&_pO2S`@QYUQ_oQYVQ_o!%3c%\!Agt98e!{A%!%0#&_wO2S`BO2S`!CK>%\cQ!%3c$`AO1S`D!s1$BO1S`EO2S`FO2S`G!%3c8\b!sd$!%2l$cO2Q`CQ`F!%3cJ`AQ`D!sd&`DO2Q`BQ`!7nK&`E!%3c+AO4Q`G!%3c[!<z{$`!>-j/`!>-j%!%3`~!%3`$VO2S`IO6S`JO2S`K!tT0!Mo&$!%3c79!8#m$`L!sW0LO!&eJ~!&eJ~!&eJGPF!6FVF!%3`g!}b%M!%3`$`M!%3`[iO4O1p!1L$&BO!%3]~!%3]~!%3]M`@!%3]&`?!%3]$Q\jQ_pQ\lO3S`NQ\n!s4$!%3@-`NQ`?!#EJl!-Uz$`OO2S`P!#EJ=7Q^tQYcQYcp!#DD&!#D{'!#Dl,!&oK$p!#E2&!#E7'9Gp!$xW/!%eB'!#D{K!-T|~!-T|98ff0Q_F!#41+IO2S`Q!$wx3!#=N-`9Q!#<;4!#<r-`<O2S`R!#jv%!#<K+S`S!#<NA!#EyB!#V91!s+-XyO1S`!B%I4`!B%I4`V!#Ee%`VO2O3S`WQ!%2o/!#V8,!sd$!#Ee+!#F$-!t:$!%2o'`X!$08;!#B/1!vG%`>!#E_%O4Q`4Q`6!#y5$!v?,!#V#5!#EU/Y!v^8!#EU1`WO2S`Z!#EU1`0O2Q`Z!#EU2`W!#EU@!uY$!#EU$[!#EU-!s^$`[!#EUVZ7QZ!'Vg$Q]RQ]3O4S`\Q_WQ`!'9Z/HO2S`!,ev0`8Q[b!#DE4Zw!$]n$`^O4S`_!$-tD!'U?%`!,e^&_GO2Q\KO4!wz0_P!#G'/!#EA5G!%dn:_Z!sZ3_F!#9F%!+Rz$!#G[&`!<p7$`b!xp%jQ!xQ%i!xQ&f!#EY8\jQ`R!%2m$`>!#EY,]7Q`>!%2h?`a!#EQ%c!$u<$`dO2S`e!#WH'`f!#WH2`=!%1K%S`gQ!sE8!%2]%`hQ`!=;i$;Q`h!#WW'`hQ`hO3eQ`g!%2]%`=!%2]6!|&$!%2]+!tE'!#Wg&!uN%3S`iQ]@!u\'!#92+iQ`h!#92l!-Uy$`jO2S`!%wp=98Q_!,#fK`QO6S`lQ`l!#9+'!#9c'!#9T,fp!%1`&dp!#9w-9Hp!$ry/!%eK'!#9cKc!#9^~!#9^9gf0Q_!3Xc+9JO2S`!%wp@!~i%!|U&!#9X1!|O$n!#9X%O4Q`]Q!~M'!|PD!#9[<<!#9[63!sG3!%2P'`o!#9R4p!s95q!#9e&q!#9e$rQ!%2K/!#9e-p!#hw0!sA/o!sA&DgO4S`s!#9e<!vT7`e!vIB!#XL5<Q_}O1S`tO!#9m,u!#4B9!#9m0rO2S`!$r_2`YO2Q`!$r_3`r!#9mAs!#9m'!$r_/!s^$`w!#9mW2QZ!'hD$Q]{Q]UO4S`xQ!#Wy'_ZQ?`Q[!4o$0!#AO$!+G=0``Q[b!#8|4[\!$A-$`zO4S`{!#9{D!'k2%`|!#9{&vO2Q]3O4!x80_P!x0'!#9{:H!#9{:!#YC'!#9{+u!#9{%!23@$!#<7&`!uk$S`~!y-%kQ!x_%j!x_&g!#XV;`n!%2M$`e!%2M0`e!$h2Cg!%2M5\k!%,t%]YO3Sa0O2Sa1!$e\>!z~&PQ1CQNoO2O2Sa!s'$3!#:o'a4!#:P3d!$UB&a4Q@BQ`c!%2A1`d!sM&!%2A5`}!%2A,a!%g?&!uX8h!%2A0!u@;!tz+!$gG&!%269!sfC!$g2&g06T8!%5E$a!&9+0!v4,Q!$g<$a3!|i%[!1Pm&a6O!s<$3e!wR-aO3g06UJ!%223!$#I&a!v&$7!%220N!$Yr$a5!$YrA`e!$Yr/!wc'!$Yr&`e!$Yr$a8Q@=Q`e!$Yr<fQa8!%22-!Ni|$3>Sa9O5Sa:!uN&!s\%!s5$!$YHlMO!+XvA99Q_!Mn#K`mO6Sa;Qa!#G,$p!#>m-!#>^,gp!%14&ep!#?%-9Ip!$Yy/!%]@+!#>mJd!#>h~!#>h9hf0Q`OQZC!#>[@!#7W0!zt&7!#Gw%O4Q`yQ!#6z&!#4}C!$$X<3!#>P;!#~Z-O1O1Sa<!#>93a=!#>9%a=O2O3Sa>Q[RQ]nQ?Q!#=y5!sg$!sM$?!$Yx'a@!#>#<!ux7!MjP'1PQ1Cf0O!/yv&3!~g&AO2SaB!vC@!#>J2<Q!#>B+SaCO2SaD!#8d9SaE!#>H/a>O2SaF!#>H2uO2QaF!#>H2a>!#>H@!v&$O4O2SaG!#>H-!s^$aGO!$Z66!>0h&a7!%2%0a9QaAQ1!$Z;?a?!$Z;CZ4QZ!1~u$Q^kQ^0O4SaHQ!#Qb'!#<f4!#lm$`O!#<l$aI!%0+1\0!#?[0JO2Sa!,F;0`|Q[b!#>\4[~!#o3$aKO4SaL!#?[D!+&U%a!/Z1&`PO2Q]U!#W6$!yl+_P!yA&SaN!#?^;I!#pv-a!96e0`!-:@0aIO2SaP!#Sk,`z!t,%Q!$Z^&l!#8?&u!$Z^'k!$Z^'h!$Z^3aEO2SaR!$Z^$aR!&8a0aDQ>bQXx!$1U2!$E_&SaS!$1K%aS!}1%TO2Sa!'$~,a!s/$;O2SaVQ1e!s4%Qa2!$1_2a2!%'P%!>;Z'aD!u6$SaW!$1G/1O4!sn,Hc!sn3H!'f+$O!N}J=!#4<,Y!#3x1!s$&2SaX!sf=xO1SaYO1SaZ!sX/[!$3>1a\O4Sa]!#tB/!xl-aCQa!9%b%!vH$!v=Ec!v=&!t83O4Qa!%K9/aVQa!%K9%!s1$!sE$!$-f3aDO2!tQ'@>!t^+6!wE,!$2:'aTO3O3Sa^Q@=QaD!x^$T!#>y&!u/BA!%0p&a^Q!x90101O4Sa_!to$V!#>~iN!#>~C:Q`OQZDQZDp!#=x&!#>W'!#>H,hp!$ov&fp!#>k-9Jp!$af/!}w$!#>WN8e!#>R~!#>R9if0Q`!%tb,L!+$N-Sa`!#5:5!#7-1aB!#6[&aJQ!#5v&aQ!#;:$lQ!#:p$k!#:p%h!$@1S!s/5!#VA6O!O/&&aa!}d,Sa!&q\AO1Sac!#?/&!$9'$ad!$@;;!st$!#VB+!'}C-!tD$2O3QaTO4Sae!#?A;!#:b7HcO2Saf!ve2Sag!vh'Sah!vk&\!vk8!#U|1adO2Sa!$?X2!~4%!$?X3ad!#>ZAe!#>Z'!$?X/!s^$aj!#U|%a!~L$!#U|JgQ[!'1K%_9Q^nO4SakQ!#UY'!#:w+f!s+$;f0O3!#:v%!#=Y-KO2Sa!@LI0aMQ[b!#<Z4\I!#<Z'!$p~E!2?T%a!#mh'kO2Q^0!#[#$!x%+_P!wv&Sao!#=V;!/3,-Sa!$p~0!#W;'!#S<+j!$?3%!#WK,a!uk$Saq!|^%mQ1g!v3,!y'%!x{%i!#V@5a_Qa]!$JX,a`Q!y`+[!}MR3!}A1!#`_,H!%kR1Sa!+/T3Sa!+/D&a!+/D$at!&YG2!#r`-a!+/=%SauQ!=VZ$5Sa!&Y10!|'%!s2&NQ!#AR@!%268K!{<%w!#Ai3O4Sax!vE%!#I$4!#=q+SayO2Saz!}I:Sa{!}L1tO2Sa|!}L3[O2Qa|!}L4!+,}Aa!&YY'a}!}L0tO1Qa}!#I$7h!#=V&P!#UF%~!&Yg%aw!vX$!#H~=u!#H~7!}k2af!}Y'alQamO4Sb0Q>BQaq!#EW&m!tP'[!#EW'l!#EW'i!#EW4{O2Sb1g06Vj!#[7'`O!%7/3!%@M:KO4Sb2!ya$!%779!%@M8Kp+01JO5Sb3!%@M9BO!%=I4Q6HQ!t<2!:-n+W!z?<!%9O5L!sSE!%@qYK!%@qR!tq;N!tqN+02>!s>::!t'8Q!t'E!%@q:!wx$!%@q8^!seDR!se3!ty/6!ty6p!N,5%!s>7V!uQ8!xvPX!sSMp+!N<s$!uW0p!7Ks%!uC+awO1Sb4!t74]!w7[S!vP;!%@X@K!%@XdQ4i!s%~!s%~!s%[=V!#<C2!s$~!s$XSb5QawQa~f!>=,$!%E,/b4!#P]$7Qa~QaI!#ZJ%3hQb5O1O!?^o&a~!yU&3=Qa!G8:$Sb6O2Sb7QaP!sK6!#Qg%PO!>dJ'b7Q@=QaPQ!>dJ,!sq&!>dJ1b6!tT'=QO!>nJ%2Sb8!>17%b8Qb6Q@B!#\B$Q1[!A~M+6XM!s<&b!A[+&OcO2O4O5O:Q@DQb1!%c|,a`Q!#?5&!#>k9!#L{N<Q!=r>-!wJ59!#BG%b!%bZ$b:QXuQXvQHN!#K~3[O!$e6/HHO1Sb;!#ZU%b;!sf%<O4Sb=!#BZ%!u>'!+BX-aw!+5i$b>!w]&!#{21!OZ7/b?O2Sb@!sP9aYO1SbA!sS,BO2SbC!#Y41bD!#LrFb:O2Sb!&bP2azO2Qb!&bP3b:!#BL@!uv$O4O2Sb!&bP/!s^$bFO!$eL:b!%,_,aoQ!#Iw@!#E{8L!tE%G!#J13!#J-%!$ep$!#I{<`!wr4!+GL+az!#Zg+b<O3!s?/!$e{5bDQY?Qb>QayQb?QbB!$e{%b!>og$GQb?!%cZ'bB!$f'%b>Q5EQ!+G:1bG!+G:;!v&?NO4O2!+GYoR!#[[C!4,{@9!/cs$bHQ\dQ\dp+09M!w|$p!#Du%!%=$$!$~A+np!#\'&j!s:'9Np!$3s/!&r@0!'aA1!#\:68i!#[~~!#[~9m!$MhBPO!,2&-9PO2SbI!+%5N\0Q]!$?i%`]Q`8!#UQ-LO2Sb!#l+&anQafQ^!#lO1NO2Sb!0Ge9[!+]:%bLQ[bQ_<!#Yk$!}L+]{!|z$!sv$!#V&@\!/bC%b!0Ge0bHO2O2Q_Z!#Lz$!tu&MQ_PQ]UO!$,?>M!$,?:!u2,!'YC%bN!#3DEO!#3D$OO2Q^n!#tD$!u\&`Q]R!#Nm%!#3R%90Q!+GR&b@Q!#6u2p+08o!#3l%!?}$,O3i3@2K4pB113@!+GS1!th?M!~&+SbP!+7>$!+G]I!sv9PO4SbQ!#=X$Rf0O2SbS!+GwF!v:$!#?N$T!+Gw-bRQYTf0QbQQYU!s+$VQbQ!++%:k!tG%UQ1qQ\!8a1QbIO6O2SbVO2Sb!AAu&hQbUO1SbXQ3=Q\g!s7$VO1SbYO2SbZO2Sb[!$`\8bUQbX!#7+&XO2QbWQbZ!&mAKf!t<$!$aB$gO2QbVQbY!su'Y!$`\+JO4Qb[!$`\Z9!#^P$b!Ll@/b!Ll@%!$`\~!$`\$_O2Sb]O6Sb^O2Sb_!tT0!:xD$!$`\8!8N}$b!+I2/b`O!$`\~!$`\_!$`/9Yf!8a>CARQ!8vP'O7Sba!$a''Yg!$`;F!,9;$3Qf!I@?-NbQ3Qf1!$`42!8$,$!~68:!'#n$6IO!8$D~!8$D~!8$D8!{d$b!#4=-b!GK'$Sbc!#5d%sQYt!v5;9RO4Sbd!+DM&b!/3f&!s9$O3Sbf!+DMi!>H&$bgO2Sbh!#A]=B!smAS!sm%i!}`TSO2O6SbjQbjp+09Qp+09Pp+09Op!$MJ%!$5j+!,3j$n!s''!s:%Rp!#Bh%!#wE$!$6q+!&Zv0!#BO;8m!#B;~!#B;891!#B;B!/d:$bk!vG,TO2Sbl!#B>N^0Q_!AAt%bJQa!68W-!#C4$!6[~3!#Bm%SbnQafQ`!/BJ09RO2Sb!6[~9]!+bF%bpQ[bQ`|O4Q!#Bz'bLQ`4Q_<O4Sbq!#BRE^!2+q%br!#BR0iO2SbsO2Qa!07;-9OO2Sb!0$/&bMQ_PQ_Z!#Bb?Q!#BbC]!0c<%bu!#BbE!Fk$&`!-Pz-9MO2Sb!/pt&bNQ_WQ^n!#Bl-4Qb!za$3!#BS$40!#BS-!#?n:!$ya$b!?/S991!#:]$x!#;}%bjO2SbyO2Sbz!#?^+wO1Sb{Q!$yD$bxO1Sb|!s1$yO1Sb}O2Sb~O2Sc!MVK9bwQb!9y+&b{O2QbzQb~!#?fJbxQb!+p~&b|O2QbyQb!>-U&b}!#?f+MO4Qc0!#?f[!$^M$c!?-;/c1!#?f~!#?f-bO2Sc2O6Sc3O2Sc4!tT04!#?f=!%aD$c5!sW05!#?f~!#?f&p-0p!8f`;!+D[02!+E%72!s64>3O4O4f2!M/0M!+DwF[oO2Sc6!+Dw/Sc!+DzBg01iRSc8!tD[ZPO2Sc9!tD0O6!$|:B!t>:c!saF!+c6\c6!+G9&N]!+H2gc9!+H225j!MFQ$!=^|OQi3A4__!7e`$3A!z001!+`&$!#@l$c:Qc:Q=!-\L'!+_l$!$Uu$=!/#A-NQ1[f4O2f!H?S%!s4&8!$~^1!s+5!8lM1pB113A!Ai&$3Q!#F$95O4Sc;Q5zO2Qc!0@-@:5O4O1fRfifrp!88r%7NO!Cb7$!+J5~!+J5~!+J58!t6%[!s2,!s8,013@!#F~%bPQ?!+J5>b!+IV-!#Tz2bT!sc%!#Tg'ZI!#Tg$!#H/,bc!sJ%ZLQZMQbeQ1YQbf!+H4&Q>aQbs!$^N-!$qK,bkO2Sc<!$]D'c=!$BO2bi!$Xl&!sB&GQbi!zt';QGnQ!se+!%8/&b!>I[%!s1$QbsO!>oW$biQ1[O2QGoQbi!>oR6!s^$!$Z%+!tH'!$q8&bs!$'a$c>Q>rQbsQ!>oR2c>Qbs!$q;l!6,D$c?O2Sc@!#J==CQb!6~LKblO6ScAQcAp!#I6&!#Im+!#I^'!#Im$3!#I|&!#J%,!tg$!#eW'!%|o1!#ImE8!0'4~!0'499!0'4B9!6GK$c!68\+9UO2Sc!$Z%@!s+/^nQ_!1iy%bvQb!-/J-9QO2Sc!,mo&buQafQ``!#IT0SO2Sc!C3:0brQ[b!#H<$!#H/-`]Q_ZO4Sc!>i#$cG!#IFA!#KK%Sc!10I$;Qc<O2ScI!#KY$!#KL'bnQ_P!#K;%ScJ!#I4;!0&d-Sc!#g#0bp!#H~E!G'6&!#Kl&!#K[$!#Hc$5Qb!yf$4!#Hc%!>k=N!#we&5!'Zz'ScLO!#wf2c!%hJ&c!%hJ$cN!%Mh;!sd$2O3QBt!>j]$c!%h30!w@/cJQ!v&5cI!u[:!v=%!$:T-!#w<,cPO2ScQ!u}8!#w'1cNO2ScR!#w'1bCO2QcR!#w'2c!%guAc!%gu'cS!#w'-!s^$cS!$suV_<Q`!/Fq%bKQbLO4Q!#Qx'bp!{m$|!z-%T!{p,TO2ScU!sn0cH!{p$!zn3`y!zn$ScVO4ScWO4ScX!{sC!1U}%cY!zh0cBO2ScZO2Sc[!}r%!}e/_P!}e&Sc\!{~<!:wX&Sc]O2Sc^O2Sc!7T_0brQ?`!~-+!}u%!y$%6Q!x^%!C7V&!>kE<c<!$`\$c<f0O!$%R$!t['1zO2Sc`!#;>'c`Qc`!$l]%1;!#yp%cQ!$Z9$caQc`!#:Fl!64A$cbO2Sc!,W87Scd!#:I%DQc!@}JKcCO6SceQcep!#9o&!#:N+!#:?'!#:N$!#pq$p!#:b/Tp!#y#/!%yI0!#:NE8!;&K~!;&K993f0QbgQ`!#ws'ScfORSc!0l+&!{J/c\Q!y{5c[!y{2Sch!y~B!#6]3!%+A1!$K/4<!s%7!sJ58!#7#2!s$9Sc!+WS4c!+WS&c!+WS$ckg06Yg!$04&!C>&2c!+WP&>dQ12Q56O1SclQ!$a|83!s%6!P_M&!s$9ScmQ>gQclQcm!t]%nO2Sco!$VH5!#4{&Qc`O2ScpQcW!#_[$chO4Scq!wP%!}k&|O2Scr!w[8O7Scs!#8>0kO2Sc!+Wm2cQO2Qc!+Wm3c!+WmA!u2$!#8>$!+Wm/!s^$cuO3dg06ZS!#8:8!uZ,aO2!uW0!uT%!#3t'>oQcl!s2$nO3O3Scv!ub:O2!t8,!vB'!sSEcsO2!#:5TZQ`!;36%btQbMO4Q!#BY'brQaf!|N$O4ScwQ!CHU1cYQ[b!#8p4aJQ``O4ScxO4Scy!#e:C!#;\%Scz!ve&bhO2Sc{!#;j4_P!#;j%!#9o;!>~F'c!yb$}!#e'1cHQc{!#<&'cV!uO%!$uI$97!w%&6!w%&!>kF6caQc`f0O5Q!,Xb=cwQcpQ!up'c~O4Sd0!t0$f0!t/A`QcvQcrg06\1QcPQ1|!|s$n!#br%1|O2O5O4O5g02n9!{V$gQcsg02oQSd!#7?$FQ3Z!v;$;!s/~!s/K?Q1?!s/$A!s%$\!|h$!zTF!y3,!,Zq%d!8bg+9YO2Sd!C]}19`O2Sd!C]},c!,OK%d!C]s-9d!#k+2!s}-UO2Sd!0|p%d7Qa!5oS'2Qb!/b[%d!#nE$cp!t{9!sq+WO2Sd!#K1%d:Q[b!sq-!02$%d!%Kb/bO2Sd!;~r12!}?$!sR$=!sP,[O2Sd!&>1'2Qa!0P~%d?O!$2cF!sn+XO2Sd@!vc-!#@iF!4Ul$dAO2SdBO2Sd!@9|,b!2UM%d!05_-9cO2Sd!C[E3c!1sm%dFQ_!A7|,b!,|q%dG!~C@!=F?&SdHO2SdI!#pH:!tS+VO2Sd!t&'KQ!u+0!0_m%d!-[>-9aO2Sd!;u;12Qb!5r|%dN!sP,ZO2SdO!wU-!t5'PO4Sd!A+k+9HQ!#:x$G!~[&!=:c,Q2<Qc`QdI!z`$!vT$f@f?f>QdBQ26!6XF%:f9!4_5$!uH$!zo$p!#C]&!#D<1!#zS'!$=E$Mf5f4!DdY&Q1|fAO!=_H,;f=Qd!<&:&Tf0O1Q1\!,x4%e!t[$p!#DX&!%{[+Fp+09!AD]S9gO2SdRO6SdSQd!u'$B!sy$fAO<Q1\p+09AQ!1Nj&fAQdH!$TY'p!x6$1!s60^!s62_!s62f!$Te54!t-0!BBh'O4!#FQ~!#FQ-D!tF%dRO!/YA%!s$'i3B2fcpB013BO2i3C1F!s3$CO2i3D2t!+a[$DO2i3E2t5!s4$EO2i3F2t4!s4$FO2i3G2t!%=V$GO2i3H2a7!s4$HO2i3I2a!sl%IO2i3J2a!sl%JO2i3K2a!sl%KO2i3L2a!sl%LO2i3M2a!#jG$MO2i3N2a1!s4$N!#:U%1O2i3O2t!sJ%OO2i3P2t!sJ%PO2i3Q2t!%<+$Q!sX&2!#@R$d!|E$!#:H~!#:H~!#:H1!-fV%dTQ!#6V/!zW%2SdUQdDO4Q!#5d'dFQafQ!#5B%!#9I1dKQ[bQdLO4QdMQd!AFb=d:!#7eL!4qy$dVO2SdWO2SdXQd;O4Q!#9p'd=Q_PQd!/tW?9!=Zr&SdYO2SdZ!#6}1d7QdXQd8O4Q!#<~'d5Qd3Qd!v=$[!#5j+G!#5j%F!#5j%C!#5j4Zp!#40&b!#5j&W!#5j9!#5eKp+09L!#5j1!tM$!#5m3W!#5m8d!t^$p!#4m'p!#5w/A!#5mSfO2Sd\O6Sd]Qd]p!#T=&C!tc%!#5p&@Q!1]\,4CQdY!#5C/U!#5S1]!#6'Ae!#5s?!t1&V!#5v~!#5v8C!tI+d\!#5y2p!#5s%p!#5n%p!#5h%p!#5b%p!#5\%p!#5V%p!#5P%p!#5J%p!#5D%p!#5>%p!#58%p!#52%p!#5+1p!#4~%p!#4x%!s-$!yj%!#4j~!#4jI!#4aZczQd!BQA19^O2Sd^!~m5af!~m'!#4P27Q[b!~E+!~4%!#4P9K!#4PL!/D2$d_O2Sd`O2Sda!#5['!ss&NQ_PQdP!#4P?!/=?&SdbO2Sdc!#4P2FQdaQdGO4Qd!#e2&dDQd@QdTO4Sdd!#4P+F!#4P%!/=&%4B!#4P4!#4K$p+09ap+09`!#4S$`!#4S9!#4NKp+09K!#4S5B!#4S3`!#4S8c!ta+!#3S'!#4],@!#4SSeO2SdeO6SdfQdfp!#ae&!v5%!#4S'?!#3H/BQdb!#3{/T!#431\!#4cAd!#4SCBQd_!#4S~!#4S8B!tI+de!#4S~!#4STp+09O!#4K~!#4K@!#4B[YQ!#N`%!#4B+]O2Sdg!~_5af!~_'!#4B2FQ[b!~7+dd!#4B=7!#4BL!5JR$dhO2SdiO2Sdj!#@l4_PQd!&Y+@!C%Y'dkO2Sdl!#4B2=QdjQd?O4Qd!;O/&d;Qd9QczO4Sdm!#4B+E!#4B%!4OK%4A!#4B4lp!#4='p+09_p+09^f>Qdi!#4E9!#4@Kp+09J!#4E5!#Pa4i!#4E8b!td+!#3E'!#4O,!FinS9dO2SdnO6SdoQdop!#o#&A!tc%!#4E&>!#3:/AQdk!#3m/S!#3}1[!#4UAc!#4ECAQdh!#4E~!#4E8A!tI+dn!#4E~!#4ELp+09N!#4=~!#4=7!#44[HQ!#a8%!#44+\O2Sdp!~Q5af!~Q'!#442=Q[b!~%+!}p%!#449F!#44L!5c?$dqO2SdrO2Sds!#@P4_PQd!2RW?9!;M?&SdtO2Sdu!#442NQdsQdPO4Qd!#va&dLQdJQcYO4Sdv!#44+D!#44%!;M&%4@!#444up!#4/0p+09]!vq$Qdr!#479!#42Kp+09I!#475@!#473r!#478a!tg+!#37'!#4A,>!#47ScO2SdwO6SdxQdxp!#|3&@!tc%!#47&=!#3+/@Qdt!#3_/R!#3o1Z!#4GAb!#47C@Qdq!#47~!#478@!tI+dw!#47~!#47DQcZ!#4,~!#4,-!#3|Zbr!#j/&Qd>!~45af!~4'!#3o2NQ[b!}d+!}S%!#3o9!-L?0\iO2SdyO2Sdz!#?Z4_PQcz!#3L?!>KB&Sd{O2Sd|!#3L25QdzQd!uF$!u$'d8Qd6QcHO4Sd}!#3L+C!#3L%B!#3L%?!#3L4|p!#3G5!{r$QdyQ26Qdy!#3M4!#3HKp+09H!#3M5?!#3M/QdyQdy!#3N8`!ti+!~N+!#3X,=Qc3Qc3p!$/u&?!t'%!~m'<!}b0?Qd{!~=0Q!~M2Y!~}Ba!~mD?Q\i!~m~!~m:?!tI+c2!~m~!~m>QHc!~e~!~\`p!#x6&QdO!}D5af!}D'!~\35!~\$!|t&!|c%!~\:N!#?ML!0?l$d~O2Se0O2Se1!#>M4_PQcY!#3#?!08y&Se2O2Se3!#3#2DQe1QdT!#5G$!s:&GQcUQbrO4Se!$h$,B!#3#%!08d%4>!#3#3e!|k$!~z3!|+$Qe0Q26Qe0QHc!#3$2!~{Lp+09G!#3$5>!#3$0e0Qe0!#3$8_!tj+!~a+!#32,!1U:S9aO2Se5O6Se6Qe!uC$!,%d'4>!#3a';!~V0>Qe2!#31/P!#3A1X!#3qA`!#3aC>Qd~!#3a~!#3a8>!tI+e5!#3a~!#3a4Q_D!#3Yx!#3P[u!$$1&Qd3!}m5af!}m'!#3P2DQ[b!}E+e!$+u=d5!#3PL`O4O1Se7O2Se8O2Se9!#>Q4_PQcH!#3P?!5J'&Se:O2Se;!#3P2;Qe!#Xq$Q!$&d'd?QcEQbpO4Se<!#3P+A!#3P%!5In%4=!#3P4!#\d$p!#3K0!{s$Qe8Q26Qe8QHcQ_D!#3Q0!#3LKp+09F!#3Q5=!#3Q18Qe8!#3Q8^!tk+!,571?p!~Q%!#3QQ`O2Se=O6Se>Qe!st$;!sy'4=!#3Q':!~F0=Qe:!~y0O!#311W!#3aA_!#3QC=Qe7!#3Q~!#3Q8=!tI+e=!#3Q~!#3Q+p+09I!#3Ko!#3B[n!$;8&Qd@!}_5af!}_'!#3B2;Q[b!}7+!|~%!#3B9D!#3BL!<:T$e?O2Se@O2SeA!#>l4_PQbr!#3B?!<33&SeBO2SeC!#3B2LQeAQcY!#6,$!s:&PQboQbuO4SeD!#3B+@!#3B%?!#3B%<!#3B4Cp!#3=5!{d$Qe@Q26Qe@!#3B$p+09S!#3E-!#3@Kp+09E!#3E5<!#3E1@Qe@!#3E8]!tn+!~E+!#3O,:Qb^Qb^p!%2q&<!t'%!~d'9!}Y0<QeB!~40N!~D2V!~tB^!~dD<Qe?!~d~!~d:<!tI+b]!~d~13!xW$H!~\g!~S\M!$BT&Qd9!|p5af!|p'!~S3L!~S$!|H&!|7%!~S:!6KI0ZHO2SeEO2SeF!#=L4_PQbp!~0@!DAU'eGO2SeH!~038QeFQcH!#4s$!s:&2QcDQbnO4SeI!~0,?!~0&>!~0&;!~05!}0$!~'3!{0$QeE!~0$E!~0,!#c>$!~3,!~-Lp+09D!~36;!~32EQeE!~39!}S$!tq$!}l+!~=-9!#>RS^O2SeJO6SeKQe!u4$9!sy'4;!~l+!39y/4;QeG!~<0M!~L2U!~|B]!~lD;QZH!~l~!~l:;!tI+eJ!~lyp+09G!~d^!~[\L!$PZ&QdJ!}C5af!}C'!~[38!~[$!|s&!|b%!~[:L!#>0L!1;e$e!~:$MO2SeN!#=04_PQb!9@e?9!Dcc'eOO2SeP!~~3GQeNQbr!#5F$!s:&TQbmQbMO4Se!$N,,>!~~&!14]%4:!~~5Pp!~y6!{B$QeM!~~$M!~~,!#bo,!#3%&!~|Lp+09C!#3%5:!#3%1MQeM!#3%8[p!tt'!~%+!#33,!7'TS9]O2SeRO6SeSQe!x-$8!sy'4:!#3%'7!}v0:QeO!~Q0L!~a2T!#39A\!#3%C:QeL!#3%~!#3%8:!tI+eR!#3%pp+09F!~yU!~p\N!$Wu&Qd6!}55af!}5'!~p3GQ[b!|e+e!$K3>8!~pM!6H4$eTO2SeUO2SeV!#=p4_PQbn!~p@!6Aa&SeWO2SeX!~p3?QeVQbp!#5[$!s:%czQbtQbLO4SeY!~p,=!~p&!6AL%49!~p5!~a$!~k3!{1$QeU!~p$U!~p,!$Y[3!~s$!~nLp+09B!~s69!~s2UQeU!~s9Zp!tw'!}s+!~}-!<|}S9\O2SeZO6Se[Qe[p!%qq&9!td%!~s'6!}h09QeW!~C0K!~S2S!#3'A[!~sD9QeT!~s~!~s:9!tI+eZ!~sip+09E!~kL!~b[an!$h{&QcU!}#5af!}#'!~b3?!~b$!|W&!|F%!~b:!Axo0YiO2Se!yR$]!#=14_PQb!2V[?9!?lI'e^O2Se_!~?3PQe]Qbu!#5&$!~?&YQbKQbNO4Se`!~?,<!~?&;!~?&8!~?5_p!~:6!zU$Qe\!~?$\!~?,!~:-p!#>,Sp!$:z'!~B68!~B2\Qe\!~B9Yp!tz'!}B+!~L-!=u,S9[O2SeaO6SebQebp!%}0&8!td%!~B'5!}708Qe^!}j0J!}z2R!~RBZ!~BD8QY!#zt~!#zt98!tI+ea!~Ba!wX$!~:C!~1\M!$p#&QcE!|q5af!|q'!~13P!~1$!|I&!|8%!~1:?!#=mL!8'[$ecO2SedO2See!#<m4_PQb!01b?9!<{M&SefO2Seg!~T32QeeQbn!#4t$!s~&HQbvQanO4Seh!~T,;!~T&:!~T&7!~T5gp!~O6!zg$Qed!~T$d!~T,!~Oep!$+t'!~W47!~W2dQed!~W9Xp!t}'!}W+!~a-!?|tS9ZO2SeiO6SejQejp!&ep&7!td%!~W'!}L17Qef!~#0I!~72Q!~gBY!~WD7Qec!~W~!~W:7!tI+ei!~WY!wP$!~O:!~F[`|!$}c&Qbo!|c5af!|c'!~F32!~F$!|;&!|&%!~F:P!~FM!29/$ekO2SelO2Sem!#<t4_PQbN!~F@!E=d'enO2Seo!~F3TQem!%3;4bJQaMO4Sep!~F,:!~F&!21a%46!~F5op!${`:Qel!~F$l!~F,!~Ajp!#wl'!~I26!~I2lQel!~I9Wp!u$'!}I+!~S-!OQvS9YO2SeqO6SerQe!vR$4!sy'46!~I+3!}>06Qen!}q0H!~%2P!~YBX!~ID6Qek!~I~!~I:6!tI+eq!~IQ!wH$!~A1!~8\`!%+F&QcD!|U5af!|U'!~83T!~8$!|,&!{t%!~8:!';x&ccO2Ses!#<&4_PQa!#Sq@!EKE'etO2Se!$P&2czQes!%Q-5lQ`|O4Se!$P&,9!}b&!77j%45!}b5up!$wX:QccQ26Qcc!}b,!}]op!#k%'!}e05!}e1ccQcc!}e9Vp!u''!|e+!}o-!@2~S9XO2SewO6SexQexp!%NF&5!td%!}e'2!|Z05Qe!$PF0G!}E2O!}uBW!}eD5Qcb!}e~!}e:5!tI+e!$PFI!w@$!}]$!}T\8!%>d&Qbm!|G5af!|G'!}T2cz!}T$!{w&e!$N=>!%IW'@O2Sey!#;84_P!%GM%!}T<U!}T+zO2Se{!}T3YQey!%Gr'cx!}C,8!}C&7!}C&4!}C5{p!$tH:Qc@!}C$!$%2,!}>tp!#]S'!}F-4!}F2@Qc!$%J9Up!u-'!|F+!}P-!>K3S9WO2Se|O6Se}Qe}p!%Xa-44!}F+1!|;04Qez!|n0F!|~2N!}VBV!}FD4Qc!$&'~!$&'94!tI+e|!}FA!w8$!}>$!}54!%L'%!zF&!%L+5!zF&c!w4$!$nI7QbhQ26Qbh!zF,!zAyp!#N''!zI+3!zI1bhQbh!zI9!|Q$!u1$!%_++!zS,1Q`JQ`!u,$!%_U'43!yh+0!x]03Qc|!y80E!yH2M!yxBU!yhD3Qbg!yh~!yh:3!tI+`I!yh9!vO$!AtR%?[Qcs!y5'^p!$gG:QcZQ26QcZ!y5,!y0~p!#>5'!y8&2OSSe~!#4^/ZQcZO3Sf!&'b$!&7,%!yA-!{L$!%eQ<Q!%f#'0!s@'42O<Sf1!yD%8o!x902Qc]!xl0D!x|2L!yTBT!yD7Sf2!t43!607'O4Sf3!yJ~!yJ02!tL+cCOBSf4O2Sf5O2Sf6O2Sf7O2Sf8O2Sf9!&ej$?[Qe~!@tP$f0Qf9!%lI%cZ!s:%!wU,f8p+08h!sO$1Qf7fQQAg!v}%f6p+08d!sA$2Qf5p+04>!s4$3Qf4g06]!v2,!&@/890O2O2Sf:!&@/93O1O2Sf;!&<F%ceO2Sf<O2Sf=!&@/'f:O1Sf>Q!&@/$f;O1Sf?!s1$<O1Sf@O2SfAO2SfB!&@/8f:Q!BSR%GQf>O2Qf=QfA!&@/Jf;Q!DK~%GQf?O2Qf<Qf!+Pq&f@!&@/+OO4QfB!&@/[7!vG%CO!&>$,!S>j%!&@/UdoO2Sf!Pgp/!S<u%!&?N8!<Z@$f!/]r/fE!&?N,!&?B-!&?Z/!/]AZOQQOUQ!<t-Z!+9lOba!+8~Q!/w:&!:y>&!&8y2!&+&A:7O!+8k%Op+07!C-10!;TE~!;TE~!;TE,p+!Ox&$!s$R!%x`+!%wb0!%w6~!%w6LcfQcsOSeO4OBi3R3sf!vJ$3RO!vd$3!wZ$!&:|Bn0112301!&v?$f!GB3%!sJ&3OBOB!&ZB%a`Q>?!'B:'!&wX$?QQaX!'TA3p!&{B8O3e!tg'!s-C!tA&_JQ!+cc3?QQY4Q!+c-2p!+z|93eOB!t'4^Jp+08UO6Q^Lg032jQ^J!&Qd:!CRQ$f!BD^98b!#43$!FgU&^\O2SfHO2Sf!Ffz+fFO1Sf!Ffz&fGO1SfK!s1$HO1SfLO2SfMO2Sf!Ffz9fFQ!'-+%GQfJO2QfIQf!FfzKfGQf!EV1&fKO2QfHQf!Ffz&fL!#8[+>O4Qf!Ffz[8!-o5$f!ETr/f!FfzUb!D:N+b}!#8K;!,Kc$f!BDY/!S0>%!;j,~!;j,[!&LxUg032!xB$!<a?/!2s[$fQO!01M0!&jJFfQ!&jJ+fR!#9a'fR!&jJI1!Nli$?O1SfSf0!&jY&!MR3,NQfS!AB>'!s?&!&j`1!'DT8fO4p!;Y&$!tF$!&j`~!&j`~!&j`46!#5$1]jQ!,p,2Q?QQ^?Q!,nw2p!-5?9!#5$6!s-K!s+$!/okA!#8^9!sJ%3OBi3S2K!u{$3Si3T3Hsn!s3$T!se$;!s+$<p+01Wf1f^fVO8i3U3_H!%h3$Ui3V6Hf!;7q'Vf1f!A-4$1!us$1012!u|&!z:$[i3W3_H!%hb$W!sSEX3_!GVX$3X!sSEY3_!GVy$3Y!sSEZ3_H!%iC$Z!sSE[2_H!sR$[!sR=i3\3Hf!zU$3\i3]4Hrng!s[$]i3^5Hdisj!s5$^!sj+0!t>;_2Hz!sR$_!tjE`4Hmem!sT$`!sTC!sL$;!szEa3Hzs!sS$a!syH<!sL'1!sL>2v!sr7!+-5$!sL-w!sLHx!sLHy!sLHz!sLH{!sLH|!sLH}!sLH~!sLG30!sLH1!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLA3Zi3b4Hrel!s4$b!s+$!~U,!}i:!sz7!sF%i3c3Kf!#6s$ci3d3Hb0!s3$di3e3RD!s3%e!s+%i3f2SH!s2$fi3g2Hb!s2$gi3h2RD!s2$h!s+-f!tk%i3i3Hpe!s3$i!txCi3j3Hp!ua%j!u,=!#99$i3k4Hac!%zl$k!v%E!#9m'Z!vUIi3l2G!#8-$l!tZ?!sR%m2G!#8,$m!u-En4Hec!sT%ni3o3_H9!s3$o!taEp3_H8!sS$p!sSEq3_H!%}0$q!sSEr3_H!%}O$r!udEs3_H!%}n$s!sSC!sL$U!sLHW!sLHX!sLHY!sLHZ!sLH[!v/Et5Henv!xB%t!sU'1!xp<u2H!#@e$ui3v3H!}9&vi3w3Hk!s3%wi3x5HART!s5%x!#B>622i3y3Hst!s9$yi3z2WM!s2$zi3{2MU!s2${i3|3dSC!s3$|i3}9diet_hull!s9$}i3~3dHd!s3$~i403dH!s@$40i413dHa!s3$1i423zhT!s3$2i433zhS!s3$3i444zhL3!s4$4i452CH!s2$5i463Hmi!s3$6i473HB!u{$47OBi482m!s4%8!u7%!u1%!u'%!t|%!to%!th%!ta%!tZ%!tS'94zhS!s:%9i4:4zhL2!s4$:!tN%!tG%!t@'p!vR$!t:Y!s+$3i4;4zhL!s:%;!t2;!uF7i4<3zh!xd$4<!t?L9i4=4zhL!s@%=!t?5i4>3zh!tD%>p!tr&?3zhL!s3$?!#I7+i4@2F!yM$4!#Z9$y!s2,!{O%4@!{5$i!{U7!#:I-i4A2ST!sX$A!{RB!9{kJ>>!'PD>4!9e8@4!-Pn$fTQ=dQ=dp!F~?3!Gjk$dp!GQ%-!H9x$a!s:'!ESV$>p!F~X&5p!GMCR!,P\~!,P\93d!#eAA4!KqX$=!;t=-!H>K$Ep!G%]I!wg&f!JFU$!GPv~p!H>}5!H>K%eOSO!#?n%!|]+B4KAR!#4<$Bi4C4Kenv!s4$Ci4D2Kf!s2$Di4E3Kec!s3$Ei4F3Hin!s3$F!zXJ<x!zX?3nQ<qQ<{Q<{p!G,'3!HEU$]p!HK[&^p!HEs&Z!s:'!w'%!vZ+!HB6U!/\[~!/\[93]!z5C@!z5$<|!z54>p!G0IIQ<rp!ybrp!HEaD!z,&^!z,$i4G6HagainpB014Gi4H5Hple!s5%H!#B1C4I5Hpath!sU$I!sUEJ7Hout!t-'J!#?[C4K6Hin!sV'K!sVEL5Haout!sU$L!#7_>!sU%M5Hn!sU'M!t+EN4H!vI'N!sTEO4Herr!sT$O!sTEP6Hseek!s6$4P!sVEQ5H!#[=&4Q!sUER6Hrese!ua%R!sVES6Hstra!sV%S!sVET6Hlev!#Nt$4T!sVEU5H!;oM&4!#GaCi4V4H!;ol%4!#]zD4W6H!;o4'4!#]}D4X4H!;pc%4!#]~D4Y7Hdirec!t,%!#^&D4Z5Hwan!sU%!#^+D4[5Hsize!sU$!#HfD4\3Hfd!sS$\!sSE]5Hmod!t&%]!sUE^4Hpos!sT$^!sTE_5Hne!;rt$4!#^xD4`5Hhav!tZ%!#^y?2!sU$a5Hgok!#DT$ai4b3Hhi!sb$bi4c3Hnz!s3$c!so+!#43;d4Hgok!sT$d!sT?2124i4e3H!sS&!#U8$!#Vj>4f3H!=G-$4fi4g5Hssep!s5$gi4h4Hseg!s4$hi4i5Esp3!#G$$!;w=$Zp!#NGH4j4Hlo!s4$4!#V@D4k3Rs!tR%!#V?%i4l4Hto!#3@$l!vMEm3H!|X&m!tjEn4Hs!#X+$4n!sTC!t]$y!u8C!u1$6i4o3Lc!}Y%oi4p5Lc!vy$014!#U|D4q6Labo!z%&!#V#D4r5Lmo!;|&$4r!sUEs6Ltran!|6%s!sVEt5Lref!#6%$t!sUEu4Lloc!sT$u!sTEv4Lp!xK&v!sTEw5Lpus!#=V$w!xMEx4Low!#;G$x!sTEy5Lperm!sU$y!sUEz5Ls!xC'z!sUE{4Lst!}P%{!sTE|3Lm!#35$|!z0Ci4}3Hb!#6Q$}i4~3Hc!#9p$~!vnD503Hc!xG$50!sSE15Hli!zT%51!u9D523H!<&o$52!sSE35Henv!s5$53!uhD542HB!sR$4i555Hsee!vx$55i563Hm!v'$56i573He!zI$57i583H!&^h$58i595Hcal!ur%9i5:4HART!s4$:i5;3Hl!|]$5;i5<4Hsr!s^%<i5=2H!v|$5=i5>4Henv!s4$>i5?3Bu!tG%?i5@2Σ!s2$@i5A2!ss&Ai5B1!},$5!#HT$W!s+$apB013!s8$3C!s+$D!s+$E!s+$!&`]$Gi5C3s11!sc$Ci5D3s1!vL%Di5E2s9!s2$Ei5F2s8!s2$Fi5G2s7!s2$Gi5H2s6!s2$Hi5I2s5!s2$Ii5J2s4!s2$Ji5K2s3!s2$Ki5L2s2!s2$L!tN$!#t~$I!s+$J!s+$K!s+$!sD%M!s+$Ni5M2s!tq%Mi5N2s!tp%N!sD$O!s+$P!s+$Qi5O2!y3&Oi5P2g!s2%Pi5Q2s!s2%Qi5R2r!v:$5RpB012Vo").
Qed.

(** gz_zero's return (0x8b008), done (0): s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR0 : forall (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 <= A < 2 ^ 63 -> Bud -> (forall m2 a0, P m2 a0 -> a0 = gzw 0 /\ Pm m2) ->
  gw_atR 0x8bb90 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt asegs (gw_atX 0x8bba8 0x8b090 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK) A O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Pm P ms HA HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hpm]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hpm) as Kpm. clear Hpm.
  (* li a1,-1; beq a0,a1: not taken; li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  zstep. zstep. first [if_lit | br K1].
  do 4 zstep.
  unfold keep in KI, Kpm.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; exact HA| exact Kpm].
Qed.

(** gz_zero's return (0x8b008), failed (-1): s2 := the handle's err, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR1 : forall (g1 : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St)
    (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (P : mem -> word -> Prop) ms,
  In (g_self g1, GZ_STATE_SIZE) O -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw (-1) /\ gzf st m2 A (Some g1)) ->
  gw_atR 0x8bb90 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt asegs (gw_atX 0x8bbec 0x8b090 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw (g_err g1)) A O0 O sp
               gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud []
               (fun m3 => gzf st m3 A (Some g1))) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g1 A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud P ms Hself HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hf2]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof Hf2 as Hf3. destruct Hf3 as [[Hfile Hrel] Hok]. cbn in Hfile. subst A.
  destruct (Hok g1 eq_refl) as [Hgok [Hnz Hhi]]. clear Hok. unfold GZ_STATE_SIZE in Hhi.
  gz_ok_parts Hgok.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g1) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g1) + 120). hb (addr (g_self g1) + 120).
  clear Hacc.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hh & _).
  unfold gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hf2) as Kf2. clear Hf2.
  (* li a1,-1; beq a0,a1: taken, to 0x8b040; the check on err passes; s2 := err *)
  zstep. zstep. first [if_lit | br K1].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  (* li a1,4; mv a0,s0; jal gz_comp *)
  do 3 zstep.
  unfold keep in KI, Kf2.
  rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf2].
Qed.

(** gz_comp's return (0x8b020 from the call after s2 := 0, or 0x8b064 from the one after s2 := err): s2 := the
    handle's err if it failed; the check on size passes; to the test on size at 0x8b098. *)
Lemma gwA_cR : forall (g2 : G) (rac r2 rv : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop)
    ms,
  rac = 0x8bba8 \/ rac = 0x8bbec -> (r2 = 0 \/ r2 = -1) -> In (g_self g2, GZ_STATE_SIZE) O ->
  0 < addr (g_self g2) -> addr (g_self g2) + 248 < 2 ^ 63 -> in_int (g_err g2) -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw r2
     /\ rw_cells asegs m2 (addr (g_self g2)) (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
     /\ Pm m2) ->
  gw_atR rac (wz 2147450880) (gzw rv) (addr (g_self g2)) O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt asegs (gw_atP 0x8bc20 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880)
               (gzw (if r2 =? -1 then g_err g2 else rv)) (addr (g_self g2)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
               s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  ltac2:(KReplay.run1z (kr_t_PGzclose_wA ()) [] "#9A5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g0000p,3ptrp,2DSp,2ISO3g002GS10Q!s%$g001GS11g001gS12!sV%Q10O2S13O1S14Q14g002eS15g003HS16g003fS17Q!s%1g004KS18O1O1S19O1S1:!s2%;O1S1<O1S1=O1S1>Q!s%&0p,2Clp,2StQ1>g0050S1?Q15Q16Q1:O1S1@O1S1AO1pB1000S1BQ1Bg005RS1Cp,2RTO1Q!s0+!sp'!s%Gp-!uz&!s%:1Q1AO1S1DQ1DQ1Bp-0!tQ%Q1B!sd%!s5%!s+%g006gS1Eg03nkS1Fg00>jS1GQ10f[g00:\S1H!vG/;:S1I!s4$!s++I!s2:!vb$!s$%S1J!s1,K!s,%L!s,%M!s?,NO3Q!tI&Q!tD,!t,2KO1S1OO1S1P!t-,O1S1QO3O2Q1FQ!u4,8JS1R!s{,g00KGS1SQ!xY$3O2g00<<S1TQ13g00<SS1U!y_+g008hS1V!zH3f^O4g00=3S1WO4fY!zX$7nS1XQ1Rp,4addrQ!s]6_O4O1O2Q1Xg00:?S1Y!sS>`O4O1!uz-!v{/IQ!zh'ZO1S1[O1S1\!u},]!uM$;_S1^!sg'!sU&_!s6$IQ1\O1S1`O1S1aO2S1bO2g046@g02eRS1c!t\4aO4O1fD!yW%f:f1f0!t3$@[S1d!v{$>f1g06_9S1efdO1O3Q1dg00R2S1fg00MeS1gf2!ug>fO4O1S1hg00EUS1i!sG3!sa&fffGfFfEfDfCfBfAf@f?f>f=O@S1jO4f<f2O1O2O2!{D%i202a0pB1120i212m2!s2$1g06`Rfcg00DoS1kQ1=!w21!s%GI!s%@!v|$l!z]/m!zl/!s$?S1nO2S1oQ1efaO1!vS>d!w^$`f_g00VXS1pQ12!~d%O2S1qO1S1rf^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGf9f8OQg00FoS1s!xa$BQ1s!#4+&!s/~!s/Gg00GIQ16!w&$!{@,tO1S1uQ1>O2S1vQ1v!sZ$!#73$;O1S1wO1S1xQ1xQ!zo&EfKg00H5S1yg00IIS1zQ!xw$fvO2S1{!s3%Q1Yg00J]S1|Q1=fqO2Q1S!sy&}O2S1~O2fpfo!zE%!sZ%!wv>w!~a'of=f<f;f:f9f8f7f6Q1eftO1fbfaf`f_!w{-5f4f3f2OOf1Q1{f0g00KeS20Q1>O1S21fAg00LGS22Q1gO1O7!}2'O<S23f0O1!s5%PNS24fqfofnfmflfkfifsfrfhfgfAO<!v6$fQ1gfAQ1~g00SJS25g00SjS26g00UAS27fcO1Q25Q26Q27fd!s3/e!s3/fO1Q1pQ26O1O3!s$&4!tV$5W9S28Q1gQ1rfjfAO4fLfAf=O2!s$,i222fcpB012!s4$31F!s3$3O2i242t6!s4$4O2i252t5!s4$5O2i262t4!s4$6O2i272t3!s4$7O2i282a7!s4$8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a2!s4$=O2i2>2a1!s4$>O!s<%0O2i2?2t!s4%?O2i2@2t!sJ%@O2i2A2t0!s4$A!sX&1g00W8S29Q1gg00CHS2:!#4:6I!s54J!{a$2;!#3;%2<!#3L12=!#7@$!{0+Q1h!t$1tO1S2!y\$?O1S2@O1S2A!wI%Q1oQ1eg01;VS2BQ10g01dQS2CfdQ!#<-&2Q!#8y5fO4fcn010!s#$2000!z@$h!{@6!#4;CQ1jf<OQf:O3f0!#45~!#45SQ!#3k+!#3[0MQ1yQ!#3Q'xO2S2D!wG-|Q1=fsO2Q1}O2S2EO2frfq!#3DIy!#3D?vO1fdfc!w-2!#3D-2Df0Q21fAQ!#320Q!#3,'Q24fsfqfp!#3+%kfuftfjfi!#3$22E!~W>!s3+g!s3/h!~q:Q!~l+l!~l$N!~l3!|5$!s-'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<O!}}+!s-$!}w-!s-$?!s-&@!s-&AO2!z3~!z3K!z<CN!z<0yO2S2F!z<3t!z<+GO2fsfr!z<JzO4O1S2H!z?<wO1fe!zA4!z?0F!z?%B!z?@t!{y$!zA%lfvfufkfjfB!z?/BQ2G!z2K!s3+i!z?DmfBO4fOfB!z?~!z?\Q29Q1gQ2:Q!#8#3!w|>j!w|%IQ!#8#0Q2BQ10Q2Cfh!#7u@jO4fg!#7u32Iff!xZ4!#E:CQ!#IL<j!#EV,!#IT,O@f@OQf>!#8N$!}/~!}/cP!}/0{O2S2J!}/3v!}/+KO2fuft!}/J|!#8E?yO1fg!wT4!}+0J!}+%D!}+@vft!~k$qfpfnfxfwfmflfD!}+/DQ2K!|j>!s3+j!s3/k!}+DofDO4fQfD!}+~!}+V!z'~!z'bQ!z'0|O2S2L!z'3w!z'+MO2fvfufA!z'H}!z'@zO1fh!z,4!z'0L!z'%E!z'@w!{e$!z,%ofyfxfnfmfE!z'/EQ2M!yvK!s3+l!z'DpfEO4fRfE!z'~!z'T!#8%Xn!#8%$N!#8%;l!#8%@nO4fk!#8%4Nfjfi!xT2!#I-0!#815!#8%=n!#Va5FfEO@fDOQfB!#8%~!#8%G!|s:S!|s0~O2S2O!|s3y!|s+PO2fxfwfC!|sGp+01@!|v@|O1!wL6!|v0O!|v%G!|v@yfw!~Z$tfsfqf{fzfpfofG!|v/GQ2P!|\>!s3+m!s3/n!|vDrfGO4fTfG!|v~!|vN!yu~!yuYT!yu/!y#%2S2Q!yx3z!yx+RO2fyfxfDf@!yxIA!yx@}O1fk!yz4!yx0Q!yx%H!yx@z!{]$!yz%rf|f{fqfpfH!yx/HQ2R!ykK!s3+o!yxDsfHO4fUfH!yx~!yxL!#7hXr!#7h$S!#7h;p!#7h@rO4fo!#7h4S!#`p'!xN,!#Up4!#7p1!#7h=r!#Z>8O@fHOQfF!#7h~!#7h>!|h:V!|h3BO2S2T!|h3|!|h+UO2f{fzfFfB!|hIC!w}%V!|k;!~,%1!wJ4e!|n1T!|n%J!|n@|fz!~U$wfvftf~f}fsfrfJ!|n/JQ2U!|T>!s3+p!s3/q!|nDufJO4fWfJ!|n~!|nF!ym~!ymPW!ym3CO2S2W!ym3}!ym+XO2f|f{fGfCf?!ymGD!#7W>!#7x$1!~86!yj0W!yj%K!yj@}!{U$!yl%u!zk$f~ftfsfK!ym/KQ2X!y`K!s3+r!ymDvfKO4fXfK!ym~!ymD!#7UXv!~V%Y!#7U;t!#7U@vO4fs!#7U4Y!#^-,!xK'!#M{4!#7]1!#7U=v!#Yv8O@fLOQfJ!#7U~!#7U5!|]:Y!|]3EO2S2Z!|]2!#AO%!|`&[O2f~f}fIfEfA!|`GF!|`CCO1!w?2ifh!|`1Z!|`%M!|`?!|R%}!~M$zfyfwp+01B!}i$fvfufM!|f/MQ2[!|L>!s3+s!s3/t!|fDxfMO4fZfM!|f~!|f>!ye~!yeGZ!ye3FO2S2\!ye6A!ye+]O2!#5S&JfFfB!yhGG!~a%^!yk%>!yk8DO1!~-4i!yk1\!yk%N!ykCA!{V$!ym%x!zo$!yp$fwfvfN!yk/NQ2]!y^K!s3+u!ykDyfNO4f[fNf>!yk~!yk:!#7K=Q2H!#7';x!#7'@zO4fw!#7'4H!#S-'!#n;-!#M84!#73/!#7'=z!#Xx8O@fPOQfN!#7'~!#7'+!|;:\!|;3HO2S2_!|;6C!|;+`!|;%!#5'%LfHfD!|>GI!#7$+@!|;8FO1!w:0!|?%!|;0_!|;%P!|;C!|&$A!~1'}f|fzp+01E!}J$fyfxfP!|A/PQ2`!|#>!s3+v!s3/w!|AD{fPO4f]fPf@!|A~!|A4!y`~!y`>]!y`3IO2S2a!y`6D!y`+b!y`%!#4x%MfIfE!y`GJ!y`,Af=!y`6GO1!}v2mfl!y`1a!y`%Q!y`CD!{Q,!ye,{!zm$!yh$fzfyfQ!yc/QQ2b!yVK!s3+x!ycD|fQO4f^fQfA!yc~!yc2!#GCX~!#;`$c!#7>;|!#7>@~O4f{!#7>4c!#R^,!#7F&!#C84!#7F1!#7>=~!#XN8O@fTOQfR!#7>~!|S;_!|S3KO2S2d!|S6F!|S+e!|S%!#52%OfKfG!|SGL!|S,Cf?!|S6IO1!#;O5!|S0d!|S%S!|SCF!|X+C!|]3}p+01Hp+01Gf|f{fS!|Y/SQ2e!|?>!s3+y!s3/z!|YD~fSO4f`fSfC!|Y~!|Y+!yX~!yX5`!yX3LO2S2f!yX6G!yX+g!yX%!#5#%PfLfH!yXGM!yX,Df@f<!yX4JO1!}c0!yZ%!yX0f!yX%T!yXCGp!{I+!y]2f~p+01I!y]$f}f|fT!yX/TQ2g!yKK!s3+{!yXCp!zy$TO4fafTfD!y[~!y[&!#F~?V!#6f:!v>$!#6i?!vj$O!#Qk$!#6o4V!#K9,!#bW+!#C%4!#6w/!#6o<!t;$!#Wk8O@fXOQfV!#6rv!|7:b!|73NO2S2h!|76I!|7+i!|7%!#4]%RfNfJ!|7GO!#;V$j!|:%FfBf>!|:4LO1!#:{3q!|:1h!|:%V!|:C!{r$!|?$!~0%p!|D0Ap+01Kp+01Jp!#@_%V!|@/VQ2i!{~>!s3+|!s3/}!|@GBfVO4fcfVfF!|@~2!yS~!yS+c!yS3OO2S2k!yS6J!yS+l!yS%!#4X%SfOfK!ySGP!#6d+G!#=@%!yP1MO1!#AO5!yP0k!yP%W!yPC!y$$!{D%p!yU5Bp+01Lp!yU'!#=W%W!yS/WQ2l!yFK!s3+~!ySGCfWO4fdfWfG!yS}!#6e?^!#6e>E!#6eCG!#6e$D!#6e4^p!#AO6!#[4,!#<35!#6y/!#6q@G!#WY8O@f\OQfZ!#6qm!|;:e!|;3QO2S2m!|;6L!|;+n!|;%!#4V$fUfQfM!|;GR!|;,IfEfAf=!|;2OO1!#:o1uft!|;1m!|;%Y!|;C!{p$!|@$!~1%p!|E0!|@$Np+01Mp!#RA+Y!|;/YQ2n!{y>!s3'p!#y9$!s60A!|AGEfYO4fffYfI!|Aw!yH~f!yH3RO2S2o!yH6M!yH+p!yH%!#4N$fVfRfN!yHGS!#=2$q!yK%J!#=4'!yK/PO1!#A>3u!yK1o!yK%Z!yKC!x{$!#<l+!yP2Ep+01Op!yP'!#=K$fZ!yK/ZQ2p!y>Q!s6/B!yNGFfZO4fgfZfJ!yNu!#VPW!vS$!wo%r!#7+>I!#7+CK!#7+$H!#7+4rp!#Al>!#7@0!#3H4!#7@1!#78@K!#WS8O@f`OQf^!#78d!|e:h!|e3TO2S2s!|e6O!|e+t!|e%!#4x$fXfTfP!|eGU!#7/+LfH!#P-%!|b/RO1p!#;-1!vn%!|e0s!|e%\!|eC!|B$!|j$!#@-+!|o,!xD$Qp+01Pp!#RF+\!|e/\Q2t!|HD!s6/C!s62D!|hGHf\O4fif\fL!|ho!y@ui!y@3UO2S2u!y@6P!y@+v!y@%!#4m$fYfUfQ!y@GV!y@,M!#=K,!y@,S!y@%!#AM3yfx!yC1u!yC%]!yCC!xs$!#=1+!yH2Hp+01Rp!yH'!~p%f]!yC/]Q2v!y3T!s6/E!yCGIf]O4fjf]fM!yCm!#F`?j!#6Z>M!#6ZCO!#6Z$L!#6Z4jp!#;<>!#Q\;!~{5!#6k/!#6c@O!#WG8O@fdOQfb!#6c[!|@:k!|@3WO2S2w!|@6R!|@+x!|@%!#4H$f[fWfS!|@GX!|@,OfK!#O|'!|@,U!|@%!#Jq=!|F0w!|F%_!|FC!{{$!|K$!#@1+!|P,!xH$Tp+01!#x<$p+01Hf_!|F/_Q2x!{~D!s6/F!s62G!|FGKf_O4flf_fO!|Fg!y8ll!y83XO2S2y!y86S!y8+z!y8%!#4=$f\fXfT!y8GY!y8,P!#<n/!y8'V!y8%!#@n:!y=%!y;0y!y;%`!y;C!tN$!#<Z+!y@2!~b$Up!y@'!~l%f`!y;/`Q2z!y'T!s6/H!y;GLf`O4fmf`fP!y;e!#6S?q!#6S>Q!#6SCS!#6S$P!#6S4qp!}@:!#J}@!xbA!#6g/!#6_@S!#W58O@fhOQff!#6_R!|D:n!|D3ZO2S2{!|D6U!|D+|!|D%!#4;$f^fZfV!|DG[!#K$$}!|G%RfN!#Ou,!|G'X!|G%!#JAD}!|M1{!|M%b!|MC!|&$!#Wq$p!|W5!xR$Wp+01Vp!#RJ+b!|M/bQ2|!|,D!s6/I!s62J!|MGNfbO4fofbfR!|M_!y3co!y33[O2S2~!y36V!y3'30!y3%!#43$f_f[fW!y3G\!#6Q+S!#<e0!y0&Y!y0%!#PPI!y30~!y3%c!y3C!xc$!#<Q+!y82!~d$Xp!y8'!~n%fc!y3/cQ30!x{T!s6/K!y3GOfcO4fpfcfS!y3]!#U~[W!}|$31!#6u>U!#6uCW!#6u$T!#6u33!xT$!}X<!#716!#FmE!#71;!#7%@W!#V~8O@flOQfj!#7%I!|k:q!|k3]O2S32!|k6X!|k+3!|k%!#4Q$faf]fY!|kG^!|k,UfQ!#On-!|k&[!|k%!vhL!|n032!|n%e!|nC!|K$!|s$!#@1+!xX,!xS$Zp+01Yp!#RF+e!|n/eQ33!|ND!s6/L!s62M!|nGQfeO4frfefU!|nW!x}Zr!x}3^O2S34!x}6Y!x}+5!x}%!#4C$fbf^fZ!x}G_!}y%!tz$o!#fI$!#<y+!y$&\!y$%!#P^JBf6!y$/4!y$%f!y$C!xX$!#<_+!y,2!~Z$[p!y,'!~d%ff!y$/fQ35!xpT!s6/N!y$GRffO4fsfffV!y$U!#F<?}!#6E>Y!#6EC[!#6E$X!#F<4}p!vx?!#A3;!#F_@!#6YG!#6Q@[!#Vl8O@fpOQfn!#6Q@!|I:t!|I3`O2S37!|I6[!|I+8!|I%!#3v$fdf`f\!|IGa!#6H+XfT!#Od-!|F&^!|F%!vfLf8!|F/7!|F%h!|FC!{{$!|K$!#?w+!xV,!tx$]p+01\p!#R<+h!|F/hQ38!{~D!s6/O!s62P!|FGTfhO4fufhfX!|FO!xlQu!xl3aO2S39!xl6\!xl+:!xl%!#3b$fefaf]!xlGb!xl,Y!#<80!xl&_!xl%!|YLf9f5!xl,9!xl%i!xlC!xD$!#;p+!xq2!~D$^p!xq'!~N%fi!xl/iQ3:!x\T!s6/Q!xlGUfiO4fvfifY!xlM!#6+>36!#6+>]!#6+C_!#6+$\!#EK46p!#9`/!|h<!#::1!#En@!#6@P!#65@_p!#VE:O@ftOQfr!#687!|A:w!|A3cO2S3;!|A6^!|A+<!|A%!#3]$fgfcf_!|AGd!|A,[fW!#OB-!|A&a!|A%!vdLf;f7!|A,;!|A%k!|AC!{v$!|F$!xT7!xO$`p!w-'!#Qr%k!|A/kQ3<!{yD!s6/R!s62S!|AGWfkO4fxfkf[!|AG!x[Hx!x[3dO2S3=!x[6_!x[+>!x[%!#3L$fhfdf`!x[Ge!x[,\!#;f0!x[&b!x[%!|FLf<f8f4!x['=!x[%l!x[C!x3$!#;F+!x`2!~1$ap!x`'!~;%fl!x[/lQ3>!xKT!s6/T!x[GXflO4fyflf\!x[E!#T^[c!#Ic$?!#69>a!#69Cc!#69$`!#694?p!w8'!#9j+!|w<!wB$!#EbE!#6MP!#69@cp!#UaFO@fxOQfv!#6E-!|_:z!|_3fO2S3@!|_6a!|_+A!|_%!#3j$fjfffb!|_Gg!x'%B!|b%^fZ!#Nl-!|b&d!|b%!veL!#eF$!|b'@!|b%n!|bC!|?$!xU<!xP$!w/$bp!#QG+n!|b/nQ3A!|BD!s6/U!s62V!|bGZfnO4f{fnf^!|b?!xM?{!xM3gO2S3C!xM6b!xM+D!xM%!#3\$fkfgfc!xMGh!#6-+_!#;e0!xJ&eO!#^MP!#zG%3!xJ%C!xJ%o!xJC!wz$!#;E+!xO2!}y$dp!xO'!~'%fo!xJ/oQ3D!x:T!s6/W!xJG[foO4f|fof_!xJ=!#Dn?B!#5[>e!#5[Cg!#5[$d!#5[4Bp!{f0!#9T+!|@A!#E9@!#5oP!#5[@gp!#TwRO@f|OQfz!#5g$!|77}!|73iO2S3E!|76d!|7+F!|7%!vI%fmfife!|7Gj!|7,af]!#N;-!|7&g!|7%!v`L!$4t%5!|7%E!|7%q!|7C!{l$!xP<!xK$fp+0!#e&%p+01Zfq!|7/qQ3F!{oD!s6/X!s62Y!|7G]fqO4f~fqfa!|77!x96~!x93jO2S3G!x96e!x9+H!x9%!~x%fnfjff!x9Gk!#:q$I!x<%b!#:s0!x<&h!x<%!{{L!#y;&OOf2Q3G!x<%r!x<C!t9$!}k<!}f$!|E$!xA$!}p%fr!x</rQ3H!x+T!s6/Z!x<G^fr!$g$%frfb!x?5!#5H?I!#5H>i!#5HCk!tH%h!#5H4I!v=1!#?p$p!voD!#DH@!#5\P!#5H@kp!#T;XO@p+01AOQf~!#5Q$!|5,!s?$!|83lO2S3J!|86g!|8+K!|8%!vG%fpflfh!|8Gm!#5K+df`!#Mh-!|5&j!|5%!v^L!$3m&OOf4Q3!%s1%t!|5C!xS$!xN<!xI$ip+01hp!#P@+t!|5/tQ3K!{mD!s6/[!s62\!|5G`ft!zk%Bftfd!|5/!x-0B!x-3mO2S3L!x-6h!x-+M!x-%!{T%fqfmfi!x-Gn!x-,e!#:U0!x-&k!x-%!{kL!#w[&OOf5Q3Lf1Q21fu!x-61!x-/!w^$!}[<!}V$jp!x3'!#:l$fu!x-/uQ3M!wvT!s6/]!x-Gafu!x-%Cfufe!x+-!#RWZo!#9_$N!#5X>m!#5XCo!tc%l!#5X4Np!#3l&!v],!w2$!#5l;!#DEE!#5lP!#5X@op!#SZX!#5X$EOQp+01C!#5[$!|M'D!|M3oO2S3O!|M6j!|M&!|J%!v<%fsfofk!|JF20!|J,gfc!#M4-!|J&m!|J%!vSL!$2n&OOf7Q3Of3Q21fw!|J/g00XgS3PQ1E!u[220O2S3Q!u[6k!#3&'R!u^%!xy%ftfpfl!u^G1!u^,h!#840!u^&n!u^%!y8L!#t=&OOf8Q3Qf4Q21fx!u^,!uT$dQ23f5!#3'-lp!{-?!{%$np+01mp!#I4+y!#3'-y!v60l!v6&!~e0^!~u2_!s62`!s62a!#3=Fefy!}X%Gfyfi!#3;&S3S!#3@\23!#3@$T!#3@=21!#3@B23!tf$20!#3@4!zP$o!vr1!wG$!#3T;!#B=E!#3TP!#3@?23p!#Q?X!#3@$IOQS3Uf1O3!&YO&B2mspB012B!z:&4!z:/!ul$!#6=;!ug$!vA,!uq%fx!z:/xQ3R!#9g3!z8S!z$Ddfx!z$%Ffxfh!#?E0!|]&3S!z2&3U!#3I2!zS$V!#3I5m!#5~/!xu%fvfrfn!sS&3T!~~%jff!#ME-!~~%20!~~%!xlL!$1_&OOf:Q3Vf6Q21fz!#5^-f0Q23f7!wh/!zj$!ze<g!{v$!t[$p!#Fe+|!wh/|!ui0o!~|7a!wZ2b!s62c!s62d!wzGhf|!wz%Jf|fl!wx04!u#+!};<h!x#$!uT'!#D-&}!uO/}!uO/!%o&$!uO3!u?G!s6/e!uOGif}!uO%Kf}fmO!#A`_27!#5F$W!#5F>5!#5FC7!#5F$4!#5F4W!#3Z&!vk,!w@%!#5Z;!#B'E!#5ZP!#5F@!w>$!#Q=U!#5F$MOQ!~L36O2S3X!~L521!~L/!u{&fzfvfr!~L'W!~L%n!~N1!~L&4!~L%!urL!#mA&OOf>Q3Xf:Q21f~!~L34!wa+!w\<j!tL$!x6'!wf-@!{t-p!#R~$!ue-3!{w7e!{W2f!s62g!s62h!{wG!tt$A!{z%N!s2$fp!~L,!tm+B!tm04!tm7!t]G!s6/i!tmG!vh$B!tm%!yR$Bfq!}j`;!}j%Y!}j?9!}jD;!}j%8!}j5Y!{~'26p+025!xn0!}~8!#@UE!}~Q!}jA;p!#MOX!}j%Q!}j5:O2S3!%tD5!$9H$!}j+!u{%f~fzfv!}j'Y!}j%r!}l1!}j&8!}j%!urL!#d:&OOfBQ3Zf>Q!#9u$C!}m2!{:+D!t|06!{:7!zr7!s6/j!s62k!{:F!xi%E!{:%R!s2$ft!#<M'!sN-!u4$F!sN%!wJ$Ffu!{`^?!{`%[!{`?=!{`D?!{`%<!{`5[!yt'2:p+029!x2$p!{t?!#:oE!{tQ!{`A?p!#IoX!{`%U!{`5>O2S3!%v?5!%$J$!{`+!u{+1Cf~f!sf&Q3[!{c%v!{e1!{c&<!{c%!uuL!#ly&OOfFQ3\fB!{c&G!#:R2!yv-3p+01H!yv%!~Q$If!$w`%Np+01Jfyf0!#^Y$!y}$fy!tj&@O!'#b$!|X,J!z8ABO4O1!wbA!#xWT!wq%O@!u6%!wu$JO1O!#c>,>fz!u$&A!u$4K!u$AC!u$ECp!#B5X!u$'!y|$K!|x$!~0[D!~0%]!~0?B!~0DD!~0%A!~05]!x\$p!|I&2>p+02!{F$<p!~I:!#;:J!~IL!wJADp!#F^X!~0%Z!~05CO2S3^!~06>!~00!u{+!#a5$!tU$!$46&3]!~6%{fw!#`E$!$C:&!zH'p!u{O!#`N&OOfKQ3^fG!~6&L!#:s2!{V$|!t4&C!{V4N!y`AF!{VEFp!#?tX!{V'!w@$N!zF%!tg-O!tgAG!tgEGp!#AbX!tg'!y-$OO1!}=\H!}=%_!}=?F!}=D!#7/$2E!}=5_!{Q'!~0&!y^$p!}Q?!#<oJ!}QL!wHA!{k$!#F1U!}=%^!}=5GO2S3`!}=6B!}=0!u{+!#_2$!}B%!}='_!wN$p+01@!}B1!|2&E!}@$!u~M!#jj&OOfOQ3`fK!}@&P!#E5:Q!yLAI!{@EIp!#J-X!{@'!w+$RO1g00YES3a!{9$!us$IO1!s3$GQ1>p+01Df0O3i2C1bpB012Cf5!wS,IO2S3bg06b9S3c!sd&O6!sc,CQ3bO3Q3P!|A+p+02JO2S3dQ1>!|f\M!|f%e!|f?K!|fDM!|f%J!|f5e!w&'!{#$2Gp!#5<%2Ep!}#:!#;MJ!}#L!xnAMp!#G<X!|f%c!|f5LO2S3!%uJ52G!|f0!u{+!#ZW$!tU$I!|f'e!#:}$!u6$Af|fx!#qk$fh!yq&J!|f%!u~L!#qt&OOfTQ3ffP!|f&U!|f/!zT$0g00Ya!to+!#5h;!wg$!xA,!#=C+T!z#:LO4S3gfCp+01]O?!'<z$[JS3h!~%&T!zg'3gO1S3iQ1]!#O=$1XQ1RQ3iO2!s[%A6S3jQ1YQ!sJ%2g00\]S3kg00]:S3lp,2RT!tc$!sB$^RS3m!{@%TQ1qQ1UQ!'P-$3iQ1WO4g00_mS3n!s]/O3!{s'dQ!to+UQ3e!tc3e!sJ&!t^%!sE$2Q3kQ!tT->O2Q!tO:e!tO$Q!tJ->!tJ'!~/\N!~/%o!~/?L!~/DN!~/%K!~/5op+02Jp!~4N!#F[O!{4G!~/ANp!#RJX!~/%d!~/5MO2S3p!~/6H!~/0!u{+!#Vn$!#OE$!~/'o!wN%3!t9$Bf}fyfu!$0{&!~0$K!~0%!v#L!$1+&OOfUQ3pfQ!~0&V!#;p1!z|+W!yMAO!#;p$!{D/!sWAP!y~%q!{g0q!{g7A!{g=q!{g4A!{g+!tUIQ!tU%r!tU0r!tU7B!tU=r!tU4B!tU%!}<\R!te%s!}<?P!}<DR!}<%O!}<5sp!{P&2Mp+02Lp+02Kp!}P?!#FZO!}PG!}<ARp!#QQX!}<%h!}<5QO2S3t!}<6L!}<0!u{+!#Yd$!}A%!}<'s!wN&!sz'PO2S3up!$Ad&!}N-!}L&O!}L%!v7Lfi!}N%OOfYQ3tfU!}L&Z!#F>2!{?ESO!$0K%!{<&!sTAT!z-%v!{_7E!{_=v!{_4E!{_&!tEIU!tE%w!tE7F!tE=w!tE4FO2O3!||\V!tU%x!||?T!||DV!||%S!||5xp!{8'Qp+02Pp+02Op!}8?!#FkJ!}8L!||AVp!#Q8X!||%l!||5UO2S3!%Uu52P!||0!u{+!#a`$!}%%!||'x!||2T!#c~$J!|~5!||&!%eC$!v7M!$YY$faOOf]Q3yfY!||&^!#;J2!{/EW!#;E&!{+3H!{+;!svAX!sv%!{L2IO2O3g00aFS3zp+01a!slAY!{>%{Q1]Q1YQ3{!{G$S3|f9g00bcS3}g00cJS3~g00cdS40Q40p,5lv_ofg00d;S41O1!s8-eXS42O1O2S43!s=-g5S44!s=%5!s=-hRS46!|A$!#<H$1Yg00ioS47!sK'Q4!'Y[$48Q!s;/2!s;%9O2S4:!s@04!s@%;O2S4<!s@06!s@%=O2S4>g00jOS4?g00k4S4@Q10Q3~Q47Q3jg00kSS4AQ45Q4<g00l5S4BQ4@!s%&!'r`&g00l[S4CQ47!s%&!u6$m;S4DQ43Q4:Q!s]7Q!sX1Q4D!uc0Q48g00m^S4E!sS$8O2!un0Q49Q!sA&9O2OB!uq0Q4;!sC';!sC16O1Q4=!sC'=O2O<p,3HlvO4S4FQ4>Q3}Q3~p,6cfk!wd%n8S4G!xL$!s8$Q!wq,47!sN+Q4G!vv%H!w3%!sQ-1S4IO2S4JQ4?Q!w%1Q4A!sh1Q4H!tj'H!ug$!sn,Q4I!sA'!su$KO<p,5Hfk_dO4S4LQ4J!u2'!s\'4!u+<!sH-O1S4M!sz&N!tq:!sU-Q4M!tU'M!tp7!te,eO4S4OQ4N!te32!teD!{>&P!te&Q!teB!x}$P!te'P!teAcO4S4RQ4Q!te31!teD!}:&S!te&T!teB!{+$S!te'S!teAzO4S4UQ4Tg00oYS4V!~&4W!~|$R!{9$S4XQ!sI$!x61Y!sI'MO2S4ZQ!sl/!u3&[!sI'8O2S4\!sl0!sI&]!sI'SO2S4^!sl0!w`&_!sI'9O2S4`!sl0!sI&a!sI'PO2S4b!sl0!{}&c!sI'=O2S4d!sl0!sI&e!sI'!w8$f!sI$!}%3g!sJ'HO2S4hg010>S4iQ1_Q1aO2S4j!#VF%1_O2S4k!sU&!$|I$!s?%bO!'wh%S4l!s/'m!sN'!s\$ng00XKS4og010fS4p!t,%!$Ey$0000i2D2HapB012DS4qQ4nQ4o!si'!t-+pB1!sF$rQ!to&H!'{e$4sO2S4tQ!tl+4s!tl,^Q1_!s7$S4u!tw,v!s/'w!t:&!tb%4s!tb,!t\'x!t\0!sk,!t\'yf1Q4Eg011Jg0120!um'O2Q4keS4zO1S4{Q4vf4Q!s3%|Q4lQ10Q1pg012QS4}O1Q11Q4}O1g013=S4~Q10f1O2S50g013[S51Q10!sE$49S52g014]S53!s;'5HS54g015gS55Q55g016GS56g016gS57!'m+$7RS58!tH$8O2S59g0185S5:g018\S5;Q10Q!s<$9?S5<Q10!#F+$3S5=O4g019bS5>O7g01:BQ!tK&Q56O2S5?g01:df0f2Q4EQ2Bg01<6S5@O2Q1G!s6&Vf0f2O2Q5@O3dg01=B!tZ$Rf1O3O4S5Ai2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!'qi$HQ10Q3jf0Q1Yf!u/&!+#$$Hf!#A@A!'N\$5BO1i2I7__arith!t1$Ii2J7__sat15!s7$Ji2K!s7&3!s7$Ki2L!s7&2!s7$L!s='M!s=&4!s7$M!se'N5cstr7!s5$Ni2O!s5$6!s5$Oi2P!s5$!t:%Pi2Q!s5$!sh%Qi2R!s5$!tG%Ri2S!s5$!tE%Si2T!s5$1!s5$Ti2U!s5$0!s5$Ui2V4cstr!s4$Vi2W6Hfk_z!sD%Wi2X!s6$c!s6%Xi2Y!s6$e!s6%Yi2Z!s6$d!s6%Zi2[4Hlv!s4%[g01=aS5CQ3|!}I$:O1S5DQ!#>P$!#<J$!#:i$!#90$4UQ4TQ4WQ4XQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4jQ4mQ4qQ4rQ4tQ4wQ4xQ4yQ!|n$Q!|g&pQ!|_2>HS5E!zk&!|U%Q52!z~,4Q!|A$Q56Q!|7$Q!{a%1RO2S5Fg01>fS5G!s<&5DO2S5HO4Q5>O7Q5?Q5A!u}$E!s+$F!s+$G!#4'%5DO2f!vD%IS5I!s/$J!s+$K!s+$L!s2-M!sD-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[S5J!#~E$3jQ1Rg01?MS5KQ3|!uD&L!#6+$5L!s6$O2!x%wg01?mS5M!#LUCh!}C%!$g]$S5O!tb$!#6{%5O!s1,!u0$P!s4'K!s~DjO4O!%ik$!u\&!+;`-!yoG!+<y,!yx4@^Q10Q!#7\$2O2f1Q!z/&O4S5QQ!#7c+A<S5R!z97g01A`S5S!zU9!zl@FQ5:Q!#7~%!+05%2S5T!za&g01BD!se7f4O6O7S5UQ20Q55!{{D;!#9:$BhS5V!s7$=Q5TO3!|<'HQ1ZO1S5WO2S5XO3Q5GQ!#9H&!sJ']!#9C$Y!ti&O8!|N;!#7x$i2\4__x!$|V$\i2]4__p!#8<$]!wT-!{>&f1O2f2O2S5Z!}5$YQ3kQ1Yf!xc%S5[!#9r$WO2!s<%1]O2S5\!#=e/H!s+$\!s+$]!#^C$!yqE30!zq%!$6>$S5^!z[&_!zy%5_Q5]fFO!#7l$!~cHi2^!#93%!#8g$^!s+$!~tri2_1H!s1$_!#7R~!#7R@!|[4Q50!#7K+R!{tYGQ59!yy&S5`!{EJ!|T%=!s^+a!z\CS5b!u6$XQ1Rf0O2S5!#Ha&5[!yk1S5df0Q5Bp!#v<$!sk$!#8[~!#8[?O8g01CKS5e!#q+%aQ1Yg01DbS5f!#=Y&!+EM'5gO2Q1n!$L=$1!'CP$@!#;a%hQ1pQ1AO1O3S5iO4g01EBS5j!s~&bQ1YQ5f!#7?CZ!#7?,!t<'S5kQ5ig01FaS5lg01G@S5mQ5lO1f0g01G_S5nQ3~Q!s;&!s-'O2S5!#Hx$H!u8$!s-'O2S5p!#Q$7!sh+!sX'!#Q$$!s^-q!sI45qO<S5r!#@p~!#@pNQ!#@kV!uV,s!{_$s!#@`B5p!#@X+!#HN$!z{~!z{<4!x&$0Q5l!xa,g01HJQ1AQ5iO2O2S5ueO8Q1GQ1?Q1DO1S5vg01HjS5w!zY'g01IoS5x!za$kQ47!sq&!y`-4g01K@S5yQ1Dg01KbS5z!t3$!sF%g01LAS5{!s9$lQ5iO3O3O2S5|O3Q3a!w&$Y!{hJ[!{h8}!|u$!so$GQ5vQ!u4+dQ5xf0!ty/Q5|O3i2`1zpB012`f0Q5}g01L_S5~Q5}!$6f&!sl/cQ5x!sA$!sm2Q3P!#>#$M@S60!u2D\!u2+S61!#St%5gO2S62!u3&!#=5&0O2Q1Xf0!sK&!+@++[O1S63O1S64O1S65O2S66O!%;f&`S67g01M]S68!#6^%60Q61!#<S$69!#F:$69Q66!xy$N8S6:!sF%!}W~!}WA5bQ5d!#Q+A31O!ue$;p!$#9$!{G$!#8d~!#8d?Q5J!{X$NYS6<!v\&66Q5J!vbyiQ1_Q!xX%=!#ZU+65!#ZU'66!#ZJ'6>!s/'?!#ZJ/65!#ZJ36@!#ZJ/!sk,!#ZJ%6A!x,Gf7!#ZF$6BQ6>!#@1vYQ5Gg01OES6C!#79,_O2S6DQ16Q1`O1O3!#?q&6E!#@QI=!s~&h!s4$HQ!t+%!sy%64!$b%$S6F!#HLI!#@k&Yf!#I0$Q1bO2S6GQ1XQ5[g01PK!y<%O2S6H!#A$0!{bC4!{b%Ip!$S2$!tE$Ii2a!#Ft%!#Xl$a!s+$!{sG^!sV-!#9hr5O4Q5f!{y$gO2S6Jg01PhS6K!s9%!#>C~!#>C}!#Fl$!#Wx$gO2!#>;B!#FV%g!#Wu,6!wS%!#>C~!#>C:3O6!#9M'Q6J!#8P%J!zI$O2Q!#zV$e!#:V@]!z@%M!#zV%6M!#:/%!#9z$NO1S6OO2S6Pf=!xQx6=Q6?Q6@Q!#4BHQ!#4;G!xa@9!xa$!#T@06OO2O3S6Q!xoB!#e86!sb$!#e8H35!w4%RO!#b|$!#;,$!~>~!~>MQ5CQ6P!#>kz!xTY5!v>~!v>SS6S!#ar,Q5K!vL%O2S6T!}/&T!#am}!v`<5MQ1YQ5]!zE$S6U!#a]-6UO2Q!#aRM32!z]%V!ss$!#aU7!wv3f5Q4zO1Q4lf8!s0%6>!#aW;Q!#a9+!#>o;!#_lNQ!#_g$6Q!#_g%!#_T&!#_>J!#_6$!#_-2!#^u3!vx%W!#^u+!#^kg!%4[$6X!w2,S6Y!x+%6YQ6XfI!#^h&i2b!#>N%8!s7$b!s+$!{R%!{vM!s\%!{|r!s+$_!#8g~!#8gp!z3:!#^ZO!#8s'S6Z!#^ZC6[!s_$!#^P&6W!#^P16\f0Q6Rp!$Bm$!sa$!#5K~!#5KQO8Q!#^]'e!#Ts%6P!#TK+Q5iO4Q!#^$'f!#U>I^O4O!|e%!#U>,6]Q5i!#Wv,f0Q5nQ5oQ5pQ!#\Ry!#:4Yt!w7-!wg~!wgH4Q!#[+'!#W{-fQ!#Zr$6]!#Zr8Q!#Z=V_!w}8^!#Z=:h!#Z=8!#Z8'6^Q5~Q6^!#Z36gQ5x!sA$!#Z37Q!#Z-E`!t{+S6_Q62O2Q67Q!#Y1/!#nV$S6`!#=V%`Q66O2Q6:!sA%!z1~!z1S6[Q6\!#E2B8!#9G$ap!$FI$!y7$!#E7~!#E7R6SO4Q6<!v{&66Q6S!#9/~!#9/~!#9/&!#W8J6QQ5GQ!#VpO!#V^$6WQ!#VQ4Q!xR%G!#8~~!#8~Y!#U{&!#d&&bQ6K!s4%!|\~!|\TL!ux-!vP~!vPH!#Tr0b!#49%b!#Tr%fG!${F+i!#5G@aO!${FC!yM$!$W7UO@O4g01QQS6c!%M|%\p+02Zp+02Yp+02Xp+02Wp!$WE&Tp+02^p+02]p+02!tn$Rp+01jO<S6dfYO2g01RkS6eQ6dO1Q6c!u^,k!u^Ac!u^Ecp!$YyXO@O4S6ffIO2Q6eQ6f!th$p!v'&1lO1!sA&!s9/O1!,Au'p+02dQ!,Bp+!s6&Q!$^,]!,=y$6g!$^,>d!$^,Cf!$^,$!,,z46gp+02bp!y3'`p+02_p!x+0!xY$[p!x^'!xY2Up!x^'!xT+!$^xK!$i2$!x:Afp!$_DXO!s7$<!$^,4eO2S6!'j]52`O!$^,-!u{+!$h{$fp!#}`$!s\$6gO!$^,0d!$^,$!$^W,p!$ru'p!$^A'!$^9%c!$^9$!vCL!$^x&OOfmQ6hfi!$^9%!&F%/p!$ao$!z4'e!zD%!#Ad$1N!yB$!z@:5O!ym:f!ymDh!ym%e!ym45!uD$dp!}B'!ywF!#3R;!yw[!ymAhp!%-&R!yw%!ym%>OQS6!'KB/f0O2S6j!ym6!&GC&O2S6kp!u~/!$ow$hp+01!+%p&5NO2S6l!ys0fO2S6mp!%=I&Xp!%U^&Pp!%6h2!yv$!&GR$!vLP!%79&OOfoQ6jfkQ!$|m&!yy-i2c3ra!,?I$cS6n!#5M/eQ1RO3S6o!s90!yV&3S6p!z>&!vT1Q1!uf$qQ!v8?!v,%!ux~!ux5q!ux9p!%\z$!uW'f!uj&r!|v'R!s+$B!%7,$2A!,OY$Q!%Ll'1Q1ef3!%D9/!,OE>p+02m!#8M$s!{3Amp!$xpR!{L%O@S6!&33$2C!,Oj0pB112!s+%1S6u!#:][!&@s$6v!#:]%S6wO2S6x!#3t1f!%y{DkO4S6yp+02!&<r46vp+02gp!#8|&!xr$!#4'@!#:w6!#4'_!wgA!{D$!w]Lp!#4''O@S6zp+02AOQS6!&T?&6q!#3m5e!#3m,|p!uw/!$rc$kp+01g!#:_&vO2S6}!#3m'f1O2S6~p!%HZ&[p!%Yc&Sp!%fg&!|4$G!|p&!&Eo$!vBP!%Yc$fvOOfrQ6qfn!|p&3!#3j0d2HP!z6$di2e2r!$-z$eS7!|g-@!|g%S71!|j1Q1R!|kPl!z[$72!x&Alp!|fTp+02CO@S7!&%q%B!|k%S74!|n875!%C2$g01k4S76g01a<S77g01lQS78Q16!,L1,!$?6$79O1S7:O1S7;g01U^S7<Q7;Q1HQ1mO1S7=g01VAS7>Q7;Q7=O2O3S7?O2S7@O2!%EB'f0!ya'!}6'S7A!#ZB%CS7B!%Ds-!z,$RQ7@O2O2Q7BQ4EQ1>Q7AO2!~r&7AQ7AO3e!z]2!s5'RO2S7CO2!si&g01m9S7D!s{+6g01n]S7Eg01oES7FQ!uz$bFS7G!uR$=Q7?O3O3S7Hg0201S7IQ77!uW$?O3O6S7J!tX'HQ7AQ1>eO3S7Kg01T?S7L!#4r+!#41&p!{2%!#3I~!#3IL!~I,7M!~F&!~%?!}v%7C!}l~!}lFQ7<Q1w!$Fk&I!,T%3!,hW-7!s%=!,`w,S7NO!,TD/O1S7O!s95PQ7>Q1wQ7P!{C%Qg021PS7RQ7F!td$u!td'tO1S7SO1S7T!sZ$!s?$!sy$2O3!sQ'R!sA-N!sA'?O4S7U!sn$!}#$VQ1yg01XRS7W!y~$!s+?g01Y?!,\a$7XQ5yQ1>fvO2Q7XO4!s5%!wm$O2S7Y!s;2gO2S7Z!ss'X!s?+2R!sf&S7[!sV-2dO2S7\!tQ1!s\-V!s\+]!s;%!}l$S7^!sR6N!sR&O4O4S7_!sV&6qO2S7`!ua7!sb,1G!t6+a!s^&1oO2S7b!t66P!sR+c!up/!sV$d!u@<T!s\+e!sZ,WO2S7f!sT2f~!sQ+g!uB%hO4S7iQ21!w}=!uB-K!se+j!uz'}O2!ta6Q!sO+k!wY/cO2S7l!u?<U!s\+m!tB,[O2S7n!t[6C!sT+o!uB%p!tb'|O2S7q!uB>!~Z,!sj+r!s@&7CO2S7s!tl6O!sR+t!wc/kO2S7u!uJ<S!s\+v!sZ,SO2S7w!wc3z!sQ+xO4S7y!uL%zO4S7{!&+r'1!,t}-!,uI+7!uj$}!#?$6Q4EQ1?Q1xO1S7~!t:$xQ7QO2S80O2S81Q1GQ7~g01ZYS82Q1g!{@$Q80O3dS83!$q&'[[S84O2S85Q!$q,&\;S86Q7QO1Q84!sU$!t=+2g01];S88Q1!t5$9O1S8:Q5yQ89Q1UQ!s?$Q7UQ7VO!s|$;!#;z$8:g01]gS8<!s~&;!s~$=g022<S8!'$`$>g01`4S8?!&H_%!z{<!w\6fwO!#3v2PO2S8@!s;2hO2S8AQ7vO4S8B!x@,eO2S8C!x_<W!x4'8D!t>&!uu$EQ7t!x?$8FQ!#3:CH!sj+GQ7bQ!|S1!su$H!s\'!|8-XO2S8I!su6@!su+J!tQ%KO4S8L!~TKL!se+M!s;%!zI&72O2S8NO2Q7[O4Q!#6j+]!sb,\O2S8O!s{6D!s{+P!tb%Q!t&0!#I=-f!#I='O2S8R!t|>!~6&i!~6,8SQ7sQ!#6M0lO2S8T!sa'!#62,TO2S8U!sz2f{!sr+VO4S8W!t}%XO4fsQ7}fo!}$&4!#I&,2i2f1tpB012f!#BV$f0O5Q!#BL$7MQ!~-$!}d7!#>x97!s57!#>l1!-&&4!s/%!}-$YO1S8ZO1S8[O1S8\!#>r,8]!#?,2!s$3S8^!#?=%8^O2O3S8_g01W4S8`g01W`S8a!#?B+2>O1S8b!#>w+!t-$!#?:+!#?U-!tV$!sA'6Q1IQ7!t|$cO1S8d!#5A+8Z!tU%eO1S8fQ7>Q8dQ8f!tZ%gO4S8hQ7V!~f${frQ2B!#?O%lS8i!zg$CQ7AO3S8j!#6C6!s+%PO1S8kO1S8!,|['S8mO2S8n!s[4!sa+LO1S8oO1S8p!s[,qO2S8r!#T@0S8s!#7A:!#79'8_O2S8t!#5\$7~Q!#71$7}O2Q8tO3dS8uQ!#6y&Q86Q8_!#6t+vQ4EQ!#6\4!v6$!#6\$w!#6\&Q8<!sa&w!sa$xg01^XS8!|N$!#6O=8BQ!#5L'8DQ7^!#5#'zQ7`Q!#3Z${Q21Q8!|;$|fsf0!|+;g1y!|+$g!ws%Q8jg01aaS8}!wv$}Q7GQ8dQ1=Q8gO3O3S8~Q!sB+!#4+%VO2S90O3S91!w3-101Q8sg01c1S92Q8jQ7|Q8mQ8qQ7V!yN$g!$e]%!xL$93!s4'qO2S94O9O4!#OG%76Q6}Q78Q7;Q!#PW$2AQ!#PJ$!%-8%95O2S96!#PJ7YQ72!$]Q$97O2S98!#PP'99!#PP26vQ9!$J}$9!%A2$>Q6w!#PP'6wQ6w!#PP56}O2S9:!sa'7D!sn+6Q7EQ7F!u5$!#P4&95O3S9;O3S9<Q7I!sB$;!s<$O6S9!#]X&9<Q6w!#P2%9>Q!#P,-!sG&8O2S9?!#P8+iO1Q72p!#ge&!#P=J!#pY;!#P=ZQ73p+02BOQS9@Q8|fsQ8r!z=5!#NYB!#6G1!s%5!s>$2@!#5t,9AO!#6/29B!s95C!#6B%9C!yR%DQ!#NT-!#60-!sd$!#60+5D!sA-A!sA&95O4S9E!#5M&!}L%{!#=h+8QQ!#;p18S!#;j%98O2!#;X$8TQ!#:m%9FO4fs!#5t5!#5/+O2S9G!~-7!#4s/9DO2S9HO2S9I!#4v/8rO2Q9HO3dS9J!#4v/9D!#4v'9K!#4v8!u_$O4O2S9L!#4v-!sa$9L!sa$MQ!#DJ&Q!#DEXx!#DE3QO2S9N!s;2iO2S9OQ7eO4S9P!s>+2fO2S9Q!t%8!{9$!#?+&9RQ7^!wF$O4S9S!#D;DI!s`+TQ7bQ!#RC0!w]$!#@A'!#BW,YO2S9V!su6A!su+!xi&!s2$Y!#D;JM!se+Z!yf&!#dm%s!#44$vO4!#8v/!s_+]O2S9[!sx6E!sx+\!t_%]!t#0!#D8-g!#D8-9^!ty>!#4L%j!#D8+9_Q8E!#Gq01mO2S9!wF+!#Gq,UO2S9a!sz2f|!sr+bO4S9!x1&dO4S9eftQ9Gfp!|,&5!#;5-!#D6&EQ7FQ8NQ!#7+$fQ98f0O!#cn'23XS9gQ98!ue$6!#AA$9hQ7<Q9hQ5gQ7>!s/%!#3E$!zE$j!#9q65fQ1YQ6!%jZ$S9k!$3=$9lO2S9m!#9|&!#qU%97Q!$?K$!w5+5ff!$`E%2S9nQ!sX+`!#:7%!t2+97!sM+oO2!#:2%!#8m$pg01dnS9qQ97g01fSS9rQ97!$4]~!$4]4!%HT'<O1S9sO2S9!%HT,9!%HT2!sH%!%HT+9!%HT&9!%HT09!%HT49!%HT09!%HT29y!$6;89vQ6BQ4lf:!$m&$9z!$;{g!$NND!%7o9a!$lqE!$lf,=O3S9{!$<m&7O8!$NwC9|Q!$<t'!%5j$S9}!$7P+1Yf!#Ai&~!wd%9~!vl$!$Y#0!$OL%:0!$CCB!,BC$:!#f^+WO3S:!$m#'h!$UW%9!s7$!%Gz$!$:^Xb!sh-!$:jr2O2!&46&!}2-p!}2&Q9oO3eQ7Eg0255S:3Q98g025aQ9h!}F$iO3S:4O3S:5g026LS:6Q98Q9iO2O6S:7!t$&:5Q9o!#C~%:8!#C~5!tI%9kO2S:9O2S::!#D1+jO1Q6sp+02ip!#D6M!$5i@!#D6UQ6tp+02COQS:;!#7b%!#:w-9]Q!#9&19!#fI&:9O2!#8j$9`Q!#8#%:<O4!#7|9!#lOQ!s+48c!#DD%:=!#DW3:>!s95?!#Dj%:?O2O3S:@g027kQ:!#S[6!sf$!#Dl+!#E/-!t<$2O3Q9iO4S:A!#Dl/!v60PQ!#@Y'9R!vB&9m!#Df%O4S:BQ7`Q9XO4Q21Q!vH&!#S,5IQ8oO1S:C!uD+2S:D!#;m6!#Dt/:@O2S:EO2S:F!#Dt/9GO2Q:EO3dS:G!#Dt/:@!#Dt':H!#Dt8!ug$O4O2S:I!#Dt-!sa$:I!sa$J!#Dtby!#Dt3RO2S:K!s;2jO2S:LQ7mO4S:M!s>+2gO2S:N!t%8!{|$!#?h&:O!#@\&O4S:P!#DtDJ!s`+QQ7b!#C-$!s}+2O2S:!#JM&!#C;-ZO2S:S!su6B!su+T!tQ%UO4S:V!#DtJ!#p_&S:W!yt&!#52%B!#Dt$eO4!z@5p+!+-7$:X!sx6F!sx+Y!t_%!#Eu0!#Dt-h!#Dt-:[!ty>!#57%k!#Dt+:\!s}35!'UO$S:]O2S:^O2!#Hp01nO2S:_!t#'!#Hp,VO2S:`!t@2f}!t8+aO4S:b!uC%cO4fuQ:Dfq!|H&6!#E78:3Q:9Q!#8?$dQ9m!#E7/8WS:eQ9mQ!&|S$!#WY55fQ:]!#D^$:f!$\z$:!s3$h!#Wd':i!#Wd29l!$$a&oO2S:j!vu%kQ!sP9n!sE%lQ:i!#E$%:l!#X9':lQ:lO3eQ:kg02:3S:mQ1nQ9l!#;K$!#XN09mO2Q!t=%Q7DQ9l!s3%!#XK&!u^%3S:ng02;YS:o!uq'O6S:p!t@'nQ:l!#;?&q!#;?5:!z0$r!#;4+kO1!%GU%jp!#;9M!$I|E!#;9P!$0p@np!$JHIp!$0z0O@S:sp+02DOQS:t!|&6:MQ!#4O':O!{t0:fO2S:u!#<9%O4S:vQ7`Q:U!#8u%!{+=!#<?<I!#<?67!sG38[!#;q&w!#<+4x!s95y!#<?&y!#<?$zg02=7!#Z,+!#<?/x!#i7;!t<$!$%f,HQ8YO1S:{!sI&:{O2O3O4S:|!#<Z;!vn8:h!vc-}!vc6!#<Z2IQ!#<R0~!#306!#<R0zO2S;0O2S;1!#<R/:DO2Q;0O3dS;2!#<R0z!#<R';3!#<R9|!#<R&;4!#<R/zO1Q;!sa%5!#<RTxQ7w!#<0$7uQ7]O4S;6!#6H'2hO2S;7!sX1!#;{,Z!#6Q&;8Q8EQ7[!vu$;9!#;{3jQ7b!#9r$!sb+3O2S;:!sG&9RQ7nQ!$#U%;;O4S;<!#;8A!$-D%S;=!|8/!$<2@!'J{$;>O2S;?O2Q7mO4!y:5p+01_O2S;@Q7a!t`%A!#;9;i!#;9%S;BO2S;CO2S;D!u$9!#;?-l!#;?+;E!t'3;>!#;?$;FO2S;GO!#[C%!$-#'8DQ7fQ7gO4S;H!to%IO4fvQ:~fr!z[&7!#Xv;:u!#7e$;JQ:h!#:e+Q76Q:h!#k\/!$3l$!s/$!~'$;KO2S;L!#;%+!$36%;M!%N3$Q;M!$o{'27f0!$ou-!uX$7GQ1@Q1=g02=cS;N!s1%>LS;OQ1@g02>jS;Pf0O1O4O3S;QO2S;RQ21i2i1xi2j2bsn10112i00021112j00!t'%g02?jQ5hO1S;SO2S;T!#<H';U!#;v2:gQ;LO2O2Q;Ug02A<S;VQ:fQ1nQ!-yD+Q:g!sR&!uv%!$t0+5fQ;F!$s],;W!#[3%!v$88Q6j!v%-!uG$!u<6!u#+`S;XQ3PQ5!$-V$DQ5iO2S;YQ5v!t22f0!st@i2k1o!sy$kS;Z!uz&;S!x+&;MQ8E!tD,CQ4EQ;MQ;T!#3d$!s1$!sE$e!w~+Q!wy$Q!wt$Q;PQ5i!wp%g02A_!wB$O6S;[!xs-!w9&;WO2S;\!u|,fCO6!{Q$W!v{$f0O!%cz$!,iZ2!#7V$!wr&7D!x#+6!#tc%:h!#q?+;KO3S;]O3S;^g02C?S;_!sG$;!sA$!#UC$;Mg02D_S;`!tq&6Q;^!%[2+DQ;Q!v,$jS;aO5S;b!uy%S;c!v3'b!v6$MeS;dO3S;e!#@i5;GO2S;f!#@i+lO1Q;>p!$Ms&!#@nJ!$clJ!#@nK!#@i@op!$d8Np!#@n'O@S;!u:$EOQS;h!#5T5;6Q!#9=';8!~l&;\!#II%O4S;iQ7`Q;;!#<y$!#4}=Q!$'N;7!#@^>7S!#@93;j!s95k!#@L%;k!#5G$lg02F?S;mg02FkQ5@!#@95!sn$!sT$n!sD37TO2O3Q;KO5S;o!#@7;!v<2;T!v4+p!v4'S;q!v7'S;r!'4r'1!/$a7!$EU%S;s!uP,tO2S;u!#8m6S;v!#@M/;lO2S;wO2S;x!#@M0~O2Q;wO3dS;y!#@M/;l!#@M+z!#@M8!uu$!#@M${!#@M-!sa$;{!sa$|g02GWS;}!|^$!tn%!t{%!~K%;\Q!~=%!%g$+;a!#5#%8!$:w$2I:S<0Q1BO2S<1Q1UQ!s4$g02IcS<2g02JLS<3!x%$>Q;nf0!#=B6!s+-8VQ8U!#AW$8TQ8DO4S<!#@T,iO2S<5!#>$7p+02[!#={&<6!#={25fQ5^!#9:+O!#rB&O4S<7!#Aw28MQ7b!#@=$!t&+4O2S<8!sG&:OQ8OQ!$7X%<9!|U%!uP<XQ!$<B%S<:!tf05]O2S<;O2Q7]O4!}j5p+!+Sm$<<Q8G!t:%=!#AQ;!'b&&S<>O2S<?O2S<@!t]9!#AQ-m!#AQ+<!#BV05^O2S<BO!#Wm%!$<Y'9RQ8IQ8JO4S<C!td%DO4O5fw!#8t&~Q90O3S<EfsQ21O5p+028O!+KE&i!#GT%;vO2S<Ff0g02K<S<GQ<FO1O;!#80%;hQ!}1$!|U7!#4E<!#4T7!sD5!#4]1!/;_%S<H!#4M,<IO1!s$AS<J!#4p%<JO2O3S<KQ8`Q!$8U'!#4f-!st$!$Pa8<HO1S<L!sD'8dQ<LQ!$8'$!s<%S<MO4S<N!#5%%!v5$!$36%i!}`$SQ7CO3S<!'h2&2=O2S<P!#Mt5!#4S,<QO2S<R!$7G1<S!#4d6!#4a/<KO2S<!#@G%!#4^';uO2Q<TO3dS<U!#4^/<K!#4^'<V!#4^8!uR$O!|r$W!#4^-!sa$<W!sa$XQ!$7BC<4Q!~}+<6Q;T!~B+YQ7`Q<9O4S<ZQ21Q<DO4S<[fwf0!zc$!za$!#I;3g!w,47O3S<\!#5x&u!$7F+<MO3O3!s?,90O3!$750S<]Q<SQ92Q<OQ;tQ2=Q<Q!$73%<!&K:&!x$%^!s4&<QO2O9S<_O4g02n9S<`!|%&!xu'<P!#9[7<ag02oQS<b!/9#~!/9#V!s/-!+>Z8!#SLD!#eB&p+!+DE$<c!#hc02>O2S<!$U~'X!y&$XO4S<!#Rq-3;O2S<f!#5r7!#5o$2S<g!s_&h!yb$!sJ'8C!s=&i!ys%j!#i,;:X!sP&kQ!$X7-:!$0[$S<l!u,/FO2S<m!t_<kO2S<n!s_&oQ!#eb+XQ:`!s=&p!t_%qO4S<r!#i;JbO2S<s!sh&t!#8R-!#z6@BO4O1S<uO2S<vO!$XM,;7!ss&w!w6/:O2S<x!uU<lO2S<y!s_&zQ!#l5'7XQ:S!s=&{!uU%|!#;K:3<!#;K'!s'$~O2S=0!uu>!#;K$3?!#;K'!t$3<u!$tM&=1O2S=!u\-9Q!td%=3!x3/BO2S=4!u\<jO2S=!zM&=6Q:L!u\-!#pj$S=7O4S=8!ua$=9!'2<$JQ<Pp+01F!~J&!-X3,!$rW$fAQ<~!{<$!w1$!-{Q%<vQ!-Hz:3?!#Ct$mp!$o-&!#MBA!+z,/<P!+/?$!/,P,S=:!'J_,Q=1f=O3S=;Q1!+/U33<!ts$p+039p+038p+037p+036p+03!sI$!yI$!xB$3p+032!/-/%p!%4B$!$q|&BQ<}!'TC-2n!'TS02o!s6130!s621O!'Ts3S=<!&z\%!t1'u!#O/?3Bp!%-JM!#PU,O@S==!$rd$Xf!$@z$!s$+S=!-Sc&!%}:&!,lGc!s-&!/6hUi2l2r!&UP$lO2i2m2m!&=x$!yS$7Q<bQ1!#9S~!#9S~!#9S2!$=e&p+01eO2S=?!#9S1=O2S=@Q<wO4Q!#4}'<z!#8o/7\!~%&A!}|%B!#8o;9[!sP&CQ7bQ!#3Q0EO2S=!#cd&=6Q!$=8+XQ9a!s^&E!t0%FO4S=G!#8@JaO2S=H!sh&I!#8@LAO4O1S=JO2S=KO2Q!#:^/39O2S=!#5#&<oQ!$Bn+XQ9V!t<&M!t~%N!#7i;;!#7i&=OO2S=PO2S=Q!uF>!#4}%>!#7i;=J!#7i'RO2S=SQ<i!w,/AO2S=!x''<eQ9!$`5,!$Ft%S=UO4S=V!u2%!,5n%I!#7:%E!#7:%I!#7:5=Pp!#5@'!#7:%=K!#7:<>!#7:$!#75Fp+02d!#7:6!tY2S=X!#7=/Rf=!+?i7!#9/$!#7565p!#7'&!#<Q$p+032p+03!t9%!#7='cQ!'OR,2IQ=O!#70/m!#7@1!#7PF!'e57!t1/!%<x@3Ap!#7;Sp+02X!'G{%!#`n$I!#7@-S=YO2S=Z!#5s%!#7C~!#7CI!s-$lQ6q!#7,~!#7,R!#6|Z8!$2a+1dO2S=[!#6|1<O2S=\!#4#$!#3r-!#6|/l!}k&]!}f%^!#6|;8O!sP&_Q7b!~u2DO2S=`!~u,8!#Iw-!#]:$S=!#t_$=bO4S=c!#6|A<<!s[&d!#6oL@!#6o$eO2S=fO2!#8o038O2S=g!t0&=6!#ZA+7XQ8I!t<&h!tq%i!#6o;:!#6o'jO2S=kO2S=l!u99!#6o-=!#6o<!'O+&S=mO2S=nQ=A!vx/@O2S=o!vx'wQ8AQ<:O4S=!#L+$=q!#6^$H!#6^%D!#5'%H!#6^2Q6qQ=k!#4e+!#6_&f!#6_<=!#6_$!#m,K!#6_:!/'K3!#6\%m!#6\::p!#6W9!sD$2p!#6W&;p!#6W%30!t6$!#6\'b!#5Q/HQ=j!#6</l!#6L1!#6lF!#6\@HQ=e!#6\@@p!#pCX!#6\&V!t5$!#6\0rO2S=s!#5+%!#6\~!#6\Gp+023!#6V~!#6VI!#6MZ!%,u&p+!,,U$=t!#6M1;O2S=u!#3]$!#3P-!#6M-!sS+b!#gO&=!#_;$=w!#6W;7!#WN%=xQ7b!~]2CO2S=y!~],!%+c+X!$/D&S=z!t0%{O4S=|!#6WA;!#j|%=}!#6WL!'{g$=~O2S>0O2!#8J037O2S>!tB'<e!$+:+7XQ7f!t<%>2!tq$>3!#6W;!'xh&S>4O2S>5O2S>6!u99!#6W-<!#6W<~!#6W&>!tp$8Q=]!vx/?O2S>9!u,'lQ7ZQ;=O4S>:!ty%!+-H$1G!#6W%C!#4{%G!#6W6>5!#4`/2!/B$$>0!#6Z<!'ze$!$>LL!#6Z:G!#6Z8>7!#6Z:9p!#6U93!#6K'!#Xd$p!#6U&o!t6$!#6Z'a!#5O/GQ>4!#6&/k!#6:1!#6jF!#6Z@GQ=~!#6Z@?p!$#rX!#6Z&U!t5$!#6Z/><O2S>!#5R&!#6Z~!#6Z?p+01o!#6R~!#6R@!#hC[QQ!#dR%!|~,:O2S>>!#3B$!#35-!#6<7a!#6<&>?!}D%@!#6<2<{Q7b!~1%!#ax'<lQ:LQ=7!sY%AO4S>B!#5e8<k!#5TL>O4O1S>CO2S>DO2!#7G036O2S>E!s}'wQ:_Q!#h#%>F!#5C;8!#5C'GO2S>HO2S>I!vl7!#5C0;!#5C;>C!#5C'JO2S>KQ=vO4Q!#lF'=3Q<cQ:WO4S>L!tl%!'lm$1F!#56%!+/>%2F!#567H!#3</!%ec$>f>Q>D!#59<;!#59$!$`mK!#59:F!#599J!#59:8p!#5492!#5&&!#d}+!#54$n!t6$!#59'`!#4-/FQ>G!#4a/!+::1!#5IG!#59@FQ>C!#59@!{|$!$6$U!#59&!'T_%!#59/NO2S>O!#59~!#59>p+01k!#51~!#517!#cp[TQ!#a:%!#4S+9O2S>P!~n%!~a/!#5$7`!#5$'Q!}6%R!#5$2=MQ7b!}n%!#_H'=3Q9OQ=U!sY%SO4S>T!#5$8=C!#5$L=!#5$$UO2S>VO2!#AO035O2S>W!uE'lQ9`Q!#dg%>X!#5$;7!#5$'YO2S>ZO2S>!$^cD3:!#5$<U!#5$'\O2S>]Q>?O4Q=!$0t&<iQ=?Q9ZO4S>^!tl%!,Rl%E!#5$%A!#3F%E!#5$7Z!#3'/!#L+$=!xD$Q>V!#5'<:!#5'$!%3}K!#5':E!#5'9\!#5':7!#4~:!su$op!#bn-!#4~$m!t6$!#5''_!#3x/EQ>Y!#4S/!+HO1!#5;G!#5'@EQ>!+fT@3!w6$!$D$U!#5'&S!t5$!#5'0`O2S>a!#5'~!#5'6Q;G!#4y~!#4y-!#ad[G!#_;&!#4C+8O2S>!#A|%!~Q/!#4p7_!#4p'!$r,$>d!#4p3hQ7b!}^&!#]I'i!#]I&O4S>eO4S>f!#4p9_!#4pL<!#4p$gO2S>hO2!#64$!#4p'4O2S>i!s}'3Q8TQ!#b[%>j!#4p;!+Q]&S>kO2S>lO2S>m!vl7!#4p09!#4p<!&2J&S>nO2S>oQ>QO4Q=!%Qh&=AQ=[Q8MO4S>!#D`%!#`[%D!#4p%@!#33%D!#4p7l!~p0!&%M$<!xD$Q>hQ1oQ>n!#4q79!#4q$!#4lF!xe$!#4q:D!#4q9nQ>n!#4r86!#4m9!#Pv$np!#SJ/!$&J+D!#4r'^!#3g/DQ>k!#4B/!+VS1!#5&G!#4r@DQ>g!#4r@!w8$!$QoU!#4r&R!t5$!$$^1>r!#4o~!#4o-Q;S!#4g~!#_u^a!#]B&!#41+7O2S>s!~L%!~?/!#4^7^!#4^'!%PA$>u!#4^2>2Q7b!}L%!#[P'=A!#[P&O4S>vO4S>w!#4^9x!#4^L!+dK$>xO2S>yO2!#5z$!#4^'3O2S>z!s}&<iQ7uQ!#`b%>{!#4^;!+a;&S>|O2S>!s0$~!vf7!#4^08!#4^<!'w1&S?0O2S?1Q>cO4Q=!#bP&=]Q=tQ7jO4S?!#`]$?!%|E$1CQ<Pf~!~u&C!#4[7}!~Y0!&=v$;!xA$Q>yQ1oQ?0Q;S!#4\5!+c3$!%x[K^!#4\:C!#4\8?0Q?0!#4\85!#4W:op!#4M%!#Rp,!$#l+C!#4\']!#3Q/CQ>!-A^/2!+l51!#4lG!#4\@CQ>!-7f@3!w9$!$_HU!#4\&Q!t5$!#4\1?4!#4\~012=p+01_!#4Vx!#]y[Y!$EF&!#3x+6O2S?5!~;%!~-/!#4M7]!#4M&?6!|[%!$Xh3<pQ7b!};%!#Zg+]!#Zg&O4S?8O4S?9!#]y9{!#4ML:O4O1S?:O2S?;O2!#5i$!#4M'!xR$<!tO'A!#_J,?!$Xp;3!+tx&S?>O2S??O2S?!$XpD37!#4M;?:!#4M'AO2S?BQ>tO4Q>!#75'vQ<sQ:QO4S?!$Xx$?!+_g$1BQ<Pf}!~f&B!#4M6??!~J0!&K@$:!xA$Q?;Q1oQ?AQ;Sp+01j!#4P37!#4P$!#4KF!xf$!#4P:B!#4P9AQ?A!#4P84!#4K:np!#4A%!#R@,!#}]+!$Cc+\!#3E/BQ?!,s'/2!+yo1!#4`G!#4P@BQ?:!#4P@!w<$!$lmU!#4P&P!t5$!#4P2E!#4Pzp+01[!#4Ho!#]8[\!$@n&!#3j+5O2S?F!~,%!}x/!#4?7\!#4?'!$d,$?H!#OF3EQ7b!},%!#Y~'=v!#Y~&O4S?IO4S?J!#Af9M!#4?L9!#4?$KO2S?LO2!#5[$!#4?'1O2S?M!s}']!#^a,?!$@y<!,+$&S?OO2S?PO2S?!$@yE6!#4?<K!#4?'RO2S?SQ?6O4Q>P!so&>?Q=HQ9TO4S?!%@>$?U!#4?$AQ<Pf|!~U&A!#4?7P!~90!#]0%!xA$Q?LQ1oQ?R!#4?%ip+01e!#4B16!#4B$!#4=F!xi$!#4B:A!#4B9RQ?R!#4B83!#4=:mp!#43%!#Qj,!#{E+A!#4B'[!#37/AQ?!$@h0!,0z1!#4RG!#4B@AQ?K!#4B@!w?$!%;tU!#4B&O!t5$!#4B2V!#4Brp+01W!#4:f!#\Q[P!$={&Q<8!}j%!}]/;TQ<!#@z%W!#3a3aQ7b!|O%!#Xo'>?!#Xo&O4S?XO4S?!%gX9=h!}S06aO2S?ZO2!#4Z$!#3>'0O2S?!#hd&=v!#]/,?\!#3>;2!#3>']O2S?^O2S?_!uy7!#3>05!#3>;6a!#3>'`O2S?aQ?GO4Q>!$c9&>QQ!$t2%S?!%HX$?!--'%@Q<Pf{!}Q&@!#3>7^!}51!#[V$p+024Q?ZQ1oQ?`!#3>%!&Z3$p+01`!#3A/5!#3A$!$YYK!#3A:@!#3A9`Q?`!#3A82!#3<:lp!#32%!#PP,!#yM+@!#3A'Z!~60@Q?]!~i0!,En1!#3QG!#3A@@Q6!,/A@!#kU$!%\EU!#3A&N!t5$!#3A2d!#3Ajp+01!#[G^!#Z{[o!$:T&Q;:!}\%!}O/;TQ;!$ej$?e!#303zQ7b!|A%!#WA'>Q!#WA&O4S?fO4S?g!#308>2!#300XO2S?hO2!#4%$!#AB'oO2S?!#\O&>?!#[Y,?!#gh<1!#30'kO2S?lO2S?!#ghE4!#30<X!#30'nO2S?oQ<6O4Q>!&Co&>cQ!%Bg%S?!#gh$?qO4f~Q<Pfz!}=&?!#3,7l!|y1!#Z$$p+023Q?hQ1oQ?n!#3,%gp!+u^&!&QQ$!#30,!,I2$!$UIL!#30:?!#309nQ?!#go91p!#3'9kp!~y&!#O3,!#wR+?!#30'Y!}}0?Q?!#go0!,R01!#3@G!#30@?Q6X!#30@!so$!&,ZU!#30&M!t5$!#302!#gocp+01O!#3$T!#YM[T!$t/&Q:R!}K%!}>/;TQ:O!{P%s!~w47Q7b!|0&!~M+c!#Uk&O4S?tO4S?u!#X}9p!#KdL6!#Kd$vO2S?wO2!#4;$!#3B'!}a$!$hz&>Q!#ZN-y!#3B;!,Y_&S?zO2S?{O2S?|!vD7!#3B03!#Kd<!&kq'?!s}$~Q;8O4Q?!%'8&>tQ:XQ:YO4S@0!tl$@1O4f}Q<Pfy!}O&>!#3B7{p!}30!#Xu$p+022Q?wQ1oQ?}!#3B%!&|Z$p!,3x&Zp+01V!#3E'3!#3E$!$R2K!#3E:>!#3E9}Q?}!#3E8!#su'!$w77hp!#N9/!#u~+>!#3E'X!~:0>Q?!/2_/2!,^_1!#3UG!#3E@>Q?v!#3E@!wH$!&c3U!#3E&L!t5$!#3E1@2!#3EZp+01K!#3=K!#XB[W!$oR&Q9U!}=$S@3Q!}3/;TQ9R!{E%4!#373UQ7b!{}%!#Tc+t!#Tc&O4S@5O4S@6!#K:9!%WB06RO2S@7O2!#40$<!$U6&>c!#Xn,@8!~_;2!,gi&S@9O2S@:O2S@;!uo7!~_12!#>{<R!%Xx$@<O2S@=O2S@>Q:OO4Q?F!sr&?6Q9[Q9\O4S@!$GN$@@O4f|Q<Pfx!|l&=!~b7@!~S$!|P,!#W@$p+021Q@7Q1oQ@=!~b&ep!,5T&]p!,H'&Up!,~&$!u8'p!$N=N!~e;=!~e9@=Q@!$5i8!#q~+!$rb7gp!#M`/!#t/+=!~e+W!}Z0=Q@9!~50!,lo1!~uH!~eA=Q6R!~eA!wK$!~`Qp+02LO@S@!,bK$!%R'$=!~h3B!~hSp!$XK$!~`A!#Vh[J!$k:&Q8H!}$$S@C!}'0;!%KX$O4S@D!#pg3:Q7b!{r%!#S|'?6Q!%I0+@EO4S@F!~W:a!~W1IO2S@GO2!#3P$<!u1'>t!#Wd,@H!~W<n!~W+!so$JO2S@K!uo7!~W11!~W=!-@q$S@LO2S@MO2S@NQ9R!#Z3$!uc&G!%M%&S@!#B,$@PO4f{Q<Pfw!|^&<!~W8Jp!|B0!#VY$p+020Q@G!~W$M!~W&!#VY$p!'1b5!u8,p!$K[Q1L!~Z9<!~Z:MQ@MO3S@Q!~]7!#p3'!$n`7fp!#M8/!#r<+<O<S@R!~`&V!}U0<Q@I!~00!-+/1!~pH!~`4S@S!t426!-R:@!#e2$!~^Qp+02KO@S@TO4S@!sb$!xY$<O1O2S@VO2S@WO2S@XO2S@Y!~r%!$}/Kp!$+S$!~j8!#VA[g!$gD&Q7d!}2$S@[!}50;TQ7!$z4$@\!~a3;=Q7b!{|%!#SU'?GQ!%o>+@]!%V#:=z!#JHL!-0G$@^O2S@_O2!#3z$<!&rw&?6!#W],@`!#3%;!-&0&S@aO2S@bO2S@c!v17!#3%00!#3%;@!/~Y$S@dO2S@eO2S@fQ8D!#Z+$!sr%<6!%s}&S@!&vu$@hO4fzQ<Pfv!},&;!#3%7bp!|f0!{?$3p+01oQ@_Q1oQ@e!#3%%!#VU,p!'%$0!u8,p!$IYQ!'%_%!#3+6;!#3+9eQ@e!#>`8!#nr'!$k/7!~r$!#Lw+!#p{+;!#>`'U!}p0;Q@a!~N0!-1,1!#36G!#>`@;Q@^!~{A3p!~vTp+02JO@S@i!#>`$I!t8$!#>`2j!~lCf~!~a1!#Uz[a!%MZ&Q:_!|a$S@k!|d0;TQ7m!zs%l!~X3:WQ7b!{S%?!%V},!#Rk%O4S@mO4S@n!~[:7!#>;0VO2S@oO2!#3Q$=!sw'?G!#Vv,@p!~8<!->U&S@qO2S@rO2S@s!uo7!~802o!#>;<!0AR$S@tO2S@uO2S@v!%c7$!%Nb';8Q:SQ:TO4S@w!to%xO4fyQ<Pfu!|9&:!~88rp!{u0!#UK$p+01nQ@o!~8$u!~8&!#UK2p!,<E,!u8'p!$FwQ!,2c/!~;4:!~;:uQ@u!~;9!#ml'!$h17!}u$!#LP+!#ou+:!~;+T!}00:Q@q!}c0!-<R1!~KH!~;A:Q6V!~;A2p!~6Tp+02IO@S@!-De$!%tk$:!~;3z!~;;fz!~3$!#Tp[b!%GD&Q9`!|S5;TQ7e!zb%{!~#39ZQ7b!{B%!#R0';8!#R0&O4S@|O4S@}!~#:U!~#1;O2S@~O2!~x%!%bw-!#Uf+A0!~#<!-Lf'A1O2SA2O2SA3!ul7!~#1n!~#+SA!~&5!&qj$SA5O2SA6O2SA7!%oO$!%H{':OQ9VQ9WO4SA!#p?$A9O4fxQ<Pft!|$&9!~&7A!y@$!{d,!#Tk$p+01mQ@~Q1oQA6!~&&!#Tk7p!-bN$!u;'p!$DEQ!-Si$!-av$f|!~&39!~&9A6QA6!~&9!#lf'!$e07!}s$!#K{+!#no+9!~&+!#H109QA!}R1!-Gf1!~:H!~&A9Q6;!~&A!v%$!}}Qp+02HO@SA:!~&%G!t8$!~&2A;!~&3fv!}z$!}q4<[fwQ<P!%k:6!y`,<?p!wB0!#Ot$p+01lQ<;Q1oQ<B!y`&!#Ot7p+01!-U2%2!-Wj$!$=UO!,x7-f{OO!u$%0!u$5!y`/<BQ<BO3SA<!yc7!#g+'!$]z7!#F]1!#i5+8!yc+R!xX08Q<!$AM0!-aD1!ysH!ycA8Q5!-8k@!#R$$!y^Qp+02GO@SA!%^5%F!t8$!yc3!%^8'frQ6!'hG$EQ<a!y6,;Cp!vm0!#J%$p+01kQ;?Q1oQ;G!y6&!#J%7p+01!-]z%2l!y6%!$6IN!-`Q$Cf~fzOO!%q:<A?!y6/;GQ;GO3SA@!y6&r!y6/!#aU'!&3_<!#A[+!#c^+7O<SAA!y9&Q!x-07Q;B!xa0!-gg1!yIH!#V74AB!t43>Q;gO4SA!wZ$E!td%1O2SADO2SAEO2SAFO2SAGO2SAHO2SA!,C,$EQA?O2Q68QA@QA!,C\$!&72$Q68!v?'AGfj!sI$AQAFf<Q68!u`%A!t7$<!sA$BQADfb!s1$!tR0f;f:O4!s$,SAJ!s5/!s$?!&8m%!&8b~!&8b[!&7b%Q<aOReO!/?Z&!%xa,!%zQ$5@Q<PQ!%}u3AK!&EJ73eOBOBi2n3sf!&np$nOB!s-9!t?&7MQ1!'8v-Q84Q8nQ!'7W2!'_q8!t<$!su%!~H$!vN$gf0p+025O!2+E$_!#6@$!'j/,!'l`'AL!'j4&!s9%Q!'`P&Q!'`E4!s[&1O3Q!'^a9AMQ7JQ7KQ!'Zc6Q6y!'Za~!'ZaXAN!#5_%!'ZaEAp!'Za~!'ZaEQ!'Kb$!#I-,!'S,-pQ!'Po2r!';Y&Q7uQ!'N{%AOO4SAP!'Cs9O7Q83Q87Q8=!&SX;!'Ht-!'227!',b%!'2&,AQ!'Eq?!zc$!'El4ANQ!tw<Q8_Q!'BA'!sL$!&,5-!'ch%SAR!|W7SAS!up9uQ8vQ8x!&/C8!'4y$AQO4SAT!'?/<!uB$!&-k&ARQ8~Q!'>K3ASQ92QAR!'>F593Q!'>0A6O!&QR%!+]c%AUO2SAVO!'>0;6OO2SAWO2SAX!&P$'AY!'>05AVO2O2QAY!'&w/!sB%!+^=$SAZO!&e0&AZQAZ!'>C/9:!si'!'>8$!s3$!'>86AUO3SA[O3SA\!'>8+AUO3O6SA]!t/'\QAZ!&dw%A^!#3Z/!'>,&!'t59lO4!'>B~!'>BXA_QATfsQ8n!'>Bz6!'eh,SA`!&;j3Aa!s95!&wr$wQAb!yd%c!'>B;!sd$!'>B8!t:$2O3QAUO4SAd!'>BVAXO!'>B3Ae!'>B7!&xT$kO1SAf!uB+2SAg!'>JCAcO2SAhO!&;v08nO2QAhO3dSAi!&;v/Ac!&;v'Aj!&;v8!ud$O4O2SAkO!&;v,!sa$Ak!sa$l!#6K59eftQAg!'7FH!|:%mQAX!&]N,9gQAXQ!'6pA!~\%n!&q8$AoO2SAp!'6p1A!&Zc&1>Q9nQ!sF+!'6^3AW!'6^&AqO!'6^&AXO2SArQ9qQAWQ9rQAW!'6T~!'6T39tQ9wQ9xQ!'5&BQ!'4{~!'4{E6Z!+J\F!'4mO!'4j%!'4`3!xc%!'9F%As!'4`;Q:!+Jz-!'3v~!'3vsAr!'3v&Aq!'3v$Q:3QAX!&zH$AtQ:6!|+$!'3\$Au!#9J&tQAq!#9J&v!#9J/!'3F&!#9J9mO4!'3[~!'3[XA!'kx&!'3[I!v]%AnO2SAxO!'3f3AyO4!#4D9Q:@Q!'1URApO!'1U'AzQ!'1U,!t7&!#8#2IQ!#7w0{!'1M7!'171Ag!'17'A|Q:HQ!'0@=!'+}-:ZQ!''01!'&h7!|Z%}!#@e$[!#u+%!$`H$A~O4fuQA{!'%zEAx!zX%B0QAp!#7k,:eQAp!'%u?A}!#7c$B1!&k:$B2O2SB3!#CQ'B4!#CQ2Ao!'$S%SB5Q!sE8!'%j%B6QB4!#84%B6!#C`'B6QB6O3eQB5Q!'%e$Ao!'%e6!xN$!'%e+!tE'!#Cx&!uN%3SB7Q:o!u\'O6SB8!t6'7QB6!}C&B9!}C1r!}C@n!}C$!'%j~!'%jK!'$j+B:!|#6!'$j=B1O2SB;O!&},'B<Q!&},,!yt>Q:zQ!&~>RB3!t7-=!t76!#BD5!s%'2<O1SB>O1SB?O1SB!'\Z+2SBA!&~V7!&~@1A{!&~@'BBQ;3Q!&}I=!&{H-;AQ!&yL1!&y+7!}[$BCO2SBDO!&y++!&xs%BEO4fvQBA!&xsEB;!zs&FQB3!&xs0B3Q;LO2Q!&vT4B!&q`';UQ;VQ!}a$!&vO-B2!sM&!&vO5BC!&vO,BGQ!&uZ';YQ;ZQ!&s\6BGO2SBH!&s\,?!&s\$BG!&s\A!xt$!&s\+!u/'!&s\&B3!&h7$BIQ;_QB3!&sI2Q!&sD,BI!&h[,O5SBJ!&s8%BK!sS&BJQ;dO3SBL!~:0!#aB&!~::oO4SBM!#aZ~!#aZUOQSBN!|y6!&r>7BHO!&r>'BOQ!&r>,!zH>Q;lQ!&p91!&oa$BEO4SBP!&oa5IQ!}@,SBQO2SBR!#j^7BSQ!&o91BA!&o9'BTQ;zQ;|Q!&n=;BH!y+&U!&n=7!&n,,Q<2Q!&m{B!&aP1!#<`2fQ6U!&m48BVQ!&ap%!~~,<=Q!&jy1!&jY16UO2SBWO2SBX!&j\'!&jK%BY!&jK/BA!&jK$BZ!&jK?BSO2SB[f0Q<GQB[!&jF,BNQ!wn$!wL7!&jFHI!s%-!sD2!sY-8e!x`%!'{z-B!'{zDB!'{z&B!'{z$B_Q8`g02LWSB`!&jF5B!'{m0!&jF-B!'{m,!'{]-!u4+8Y!tI1a!&jd%Ba!tI%bO4SBc!{T&!vS$!'{i%2MISBdQ<OO1SBe!#:3>!v6+!2lV$SBf!uh5gO2SBh!sl7IQ!#:i$i!sS,jO2SB!2Im1SBl!&kKCB_O2SBm!#VS1BRO2QBm!|p$n!#VS/B!'{l+Bo!#VS8!v9$O4O2SBp!#VS-!sa$Bp!sa$q!#c-8!&js$BYO4SBr!&jsIBdQ<\O1SBs!{q'R!&jm+BbO!&jm+BR!&jm6BtQBlQ92QBeQBQQBgQBj!#cZ%Bb!&j_%BgO2!s1'jO2O9SBu!#cm-BDQ!'5x,!'2n8!'5p%!s%+!+%N+B!%`q'Q7G!|w$!'1&-wQ!'5s,BwO2SBx!'2\8!si$g02MgSB!-Fk'!#:E630O4SBzO2SB{O1SB|O2SB}!#Hc+~!#>b3C!#<f&B~Q;V!#@D$!#>b/C!sM&!#>b/6!-E3$!v0:9Q6jQ!ur$!uG@Q!uBB1O4SC0O2SC1O1O2SC2!#[I'!'6M,g02O:g02PQSC3Q!um$C!$z}$!'6^6!t_;!t&+k!v@&B|!xb,8E!sF,!'6V&B}O!'6V&B}QB}!'6V&!xR6g02Qh!th$!'6]'S:!s6%6!'9M-BW!vS$g02TY!$''-!#}K$C3!vK%g02V9g02WP!xn;C5O1O2!#~+&g02XdSC6QBvQ!,d'$Bvg02Z;!se8p+02HO5SC7!-\E$!#~n%Q3!1wV-!tW+[RQ!t;1!tt/\h!to:!sU9^?!sUE!tI'!$,{%g02_T!s\%Q1!,}4&2`1!so;3!ty:0?D!tyPaH!tyH3u!u/5+02O!tR9AR!tRF!x40Q!,i/$BvQ!wt$!wv,C3Q3f!s[A!#4_-Bv!#4_'C8!sr3!u0/N!u06p+02K!s>13d!vS7b_!w&Pd7!sUH3b!u^1p!,,r$!wK-!2A2+C4!v0KC8!v0,9!v0;g02f!{I5!$5U,O5!tz$!$022!s$NSC:!#9Q0!s%~!s%~!s%~!s%IC9O1!s$~!s$~!s$CSC;QC4QBvQBWf>Q!+Oy$26O1Q5y!{Z%O2SC<!#_'%!sA%g02h@QC:QC;O2QC<O3eQ4EQ4@QBv!sO%!s1$g02iXQC4O1!sG&1>!,Bw%5]Q47QC!$Z+$1SC=!#`2+WQC=O3eO<!#UP$6U!#UPBD!#UP0C!#UP1D!#OJ$C>Q;_QBD!#UP<7QC>QBvQ1DQBwpB012jSC?O5SC@!#?T2BMO!+j1$CAO3eSCB!sr&C@QCAQ;MeO3SCC!'I~5<!0I9$Q1eQBzO1Q5]p+!&kSMp+!&h:Wp!#Uf?QA=p+02FOQSCDQBrfwQBk!#H'4!'H6B7!#OC0!#L0$?!z&3E!z=5F!#N|%CFO2O3SCGQ;mg02jn!'H++1HQ8ZO1!#Nf+!sn$!sT$H!#}h28bO!'H1'CI!#Vv/!#Ja$!#Sg:!s+&XQB}!$U1$!#S_4CJO4f!1D['!#WV-!#N,'O2SCK!#Ka6SCL!#Mt/CGO2SCM!#Mt2kO2QCMO3dSCN!#Mt/CG!#Mt'CO!#Mt8!ue$O!}f$P!#Mt-!sa$CP!sa$Q!#X]48!|9'W!|9&RQBvQC?!#F@%!#XX=CH!#XX'!$WX-A0Q!$VE1!$U}7!$0I$O2SCS!$Uw'!$Uf%CTO4O5fx!th'k!#Wh$CUft!#Wh'9!#Wh3CLO2SCV!#Wh$CVO1O;!#HZ&{Q!/8H7A6!}F+C0O1Q!,|u$!'-/Kp!%PANp!}KJQA:p+02GOQSCW!z{,!w#A!z{+8E!z{%!vr6XO4fxQCK!$YZ6!$%q/>Q76Q<;Q!+MF2A6!#On'C!$5~35]!+LM&C!$5~&<BO2QA<!+L}3<;O2!+Lz,!s`'!#pn&<;!+<f$CZQ7IQ<;!+Ll,C[!x#&CZQ<B!#pq%C\!#6h%CW!vJQ!zQ%C!$]c'C]!vU7^!vU<Q9DQ!+IO1!tHAC]Q!$^K,!t/'_!t/$!#3[2!#3a'>O1SC`O1SCa!#3k-b!$^i7!+IA1CK!+IA'CcQ9KQ!+HJ=!$mS-@pQ!$l@Ak!#S|<2O4SCd!xL%!vu$e!zT$!$l=%!$l+%CfO4fyQCb!$l+6!#nz1@~!y#&gQA6!$2G16!$2G<@t!#yW$ChO2SCi!$2<25!$2</!sF+!$2<45!$2<&C!t8$!#xq$6O2SCkQ9qQA5Q9rQA5!$2<~!$2<c9|Q!+<tDLO4!$]a,\O!-[h$!$/k~!$/kyCk!$/k&Cj!$/k,6!$$9$ClQ:6!yP$!$/k$Cm!#3[&lQCj!#3[&n!#CE5@u!#8}+dO1Q6Vp!%Gz>!$qX;!#9&nQ@yp+02HOQSCo!~%HCeQ!$v],!}F'p!}F<!$/IA!$zd1!#6S%iO2!$zl&CqQ7`Q@m!#oF$!t7&!#Az4!#550r!$w|7!$/I1Cb!$/I'Cs!$/IA!u%0!%0A0!#4L%O4SCt!ty$!%/l/@`Q!%-6A!#5b=3O4SCu!#5b'Q!%-0,!%,w%CvO4fzQCr!%,w6!$0;1@u!{$&wQCi!$0;0Ci!$0;?@d!#5b%x!#|~$CyO2SCz!#=f+{!#=f2Ch!$0;&C|Q!sE8!$0;%C}QC{!#63%C}!#O/'C}QC}O3eQC|!$0;%Ch!$0;6!y@$!$0;+!tE'!#>K&!uN%3SC~Q:o!u\'O6SD!#7b&C~QC}!}k&D1!}k7e!}k,uO1Q@!|s$!%_-;!%/Z;!}poQ@!t0$IOQSD2!z_E!y~/CxO2SD3O2!zr'D4!zr/!ye>!$0+A!tB8Cz!t7-5!t76!#@E5IQC`O1SD6!~--D7!%6>7!$/t1Cr!$/t'D8!$/tA!u10!%G+08E!%G+&D9!u%$E!~-0HQ!%EAA!~->!s{$:O2SD;!~1+!%E>+!%E,%D<O4f{QD7!%E,6!#@j1D3!{F%D=QCz!$0f0Cz!#s@C<!+&2/!+#/CCSD>!~#4y!#Y4&D>Q;VQCx!$1Z1Cy!sM&!$1Z5@L!$1Z,D?!#r1>=!+%'R!$2L;<!u3&D?O2SD@!s{,fH!#[z$D?!#[zA!{<$!#[z+!uy'!#[z&Cz!#Rg$DAQ;_QCz!#[z<;QD!-[A+;aO5SDB!$2L%DC!sS&DB!$2L$DD!#4K6MO2SDE!#4N%D:O1SDFQ6Ip+!%xc=!%I0:!#4VoQ@Tp+02JOQSDG!}&E!|I%D@!%,b%O4SDH!}2/!{z>!$2@5!%Q<$D<O4SDIf{!#>l5!#3d+SDJO2SDK!|{7SDL!$2@2D7!$2@'DM!$2@:<!xx&D@!xx&N!xT-!$2@[!%`415!$2@3@<!$2@1!%`T%DO!vi$5!#4u/8Q!%^iA!#4u=5O4O2SD!,?k&Q!%^c,!%^R%DQO4O5f|!v#'7!#Yx$DRfx!#Yx'=!#Yx3DLO2SDS!#Yx$DS!$2b,DGQ!x8$!wn7!$2bK!s85!$a4=Z!#9u'1SDT!s3/U!s3,!s$9SDV!#bs%DVO2O3SDWQ8`Q!$2l7!st$!$2l8!tD$!$2l863!t:,X!$2b%DX!t:%YO4SDZ!{v&!vS$!$-L%!$2U:!uu'!$2H5D[O2SD\Q<!1tH1SD]!%XB7!#c$-DWO2SD^!#c$1DKO2QD^!|N$_!#c$/DW!#c$'D`!#c$8!uM$!z:%a!#c$-!sa$Da!sa$b!$1v8!%h`$DQO4SDcf|f0!%f'6!$1v2!$1n&DK!$1n+DYO!$1n+DK!$1n6DdQD]!$1n%DJQD[Q2=!$1n%D!#]s$0QD[O2Q<^O9SDe!$1f'D;Q!#bF7@=O!/ne$!-:K$!&>%<!%ej:!#8-oQ@Ap+02KOQSDf!y{$c!%iu;SDg!#Y/'!'x%$!uN%!#:R$D;!#:J~!#:JWh!|D+!%`e8SDiQ<!'yj~!'yj~!'yj>=zQ7u!#7u$!'F:'7XQ?x!#_l$Dj!&=k-@O!#K=1XQ?!&u>%;TQ=!&?W$DkQ!'Gd:!'Hu%SDlQ7bQ<z!%~I-K!t&6!'gj%DmQ;:Q=x!t,%n!+3\C7Z!%OV4:1O2SDoO2Q<h!uI/?O2SDp!tH4M!tH&qQ>sQ=}O4!%PM4!&#v'!388'DrO2SDsO2!te9!#<ODG!#5;$tO!%Qg8:!1uN&SDuO2Q<o!v^/GO2SDv!u?4i!u?&wQ7dQ!'IQ$O4SD!0bl%O!&uT%!0+6%2O!#7{,1y!'fi$Dsp!'Rr%3?!'W0%Do!''<6Dtp!&Xr>!~<3!'vvCDy!%9^-Du!''5:Ap!'E-%!'vZ,!'Vr+9p+03Cp!'t}%!&uK%!'vs,i!%8F'fBQDr!$0;'p!&&U$!s604!s625!s626!%?d?fBQ:!-0S@3Gp!$|RR!#5I$!&$$&]!'vm3D!%QD;!s-&!'fP~!'fP7!s-&!x}$<!'GV~!'GV@!#6Jv7Q:L!#6J%4!#3n$!#3a'DqQ;TQ<!%TO$D!%TO3<tQ7b!~02J!#3O'DwQ:RQ!++T%D|!#5WC!+2W/!#3F$!#l2@FO4O1SD}O2SD~O2!#7A03>O2SE!#Ka&DmQ?5Q<k!#5i?!3Mb'E1O2SE2!#5i\FO4O2SE3!#5i9D!1tr&SE4O2Q=6O4Q!+31'Dj!'IY+O4SE5!#5K$N!#5K%J!#5K%N!#5K5E2p!#3['!#5K&~!#5K6E!&Y{@!#@\2!&&p:!tR-SE6!#5N-E4!#5N:@p!#5I9!'ej+Bp!#5v&!#4N$!t9$!#5Q'h!%Fq/NQE!#4|02!#541!#5dF!%N:@NQD}!#5W@Fp!#F9X!#5W&\!uX%!#5Z0E!#5&&!#5Z~!#5ZOQ!'u+~!'u+~!'u+0=UQ9!&\s%=T!#3;$!#3--;TQ<!#s-$E8!#5G2=IQ7b!}f%!#5G'I!#5G+jQ9UQ!+&2%E!+PVD!+-K/!#5GFEO4O1SE:O2SE;!#B&23=O2SE!&l2&DwQ?FQ=C!#5G??!#5G'!sb$>!#5G\E!#5G$?!#5G9E!&wA'E@O2Q<eO4Q!+/r'<h!'Ix+O4SE!0o9%M!#5G%I!#3s%M!#5G2Q6qQE!#89$!uu$!#5H%E;!#5H7?p!#NyN!#5H:!3^#3!#5E%@!#5E:!tE$!#5@6!'dU+Ap!#5m&!&w2+M!#5E'g!#4:/MQE=!#4m/1O!#5UT!#5E@MQE!&w$AEp!#R7X!#5E&[!uX%!#5E1!&96S!s-&!'smw8!#5?~!#5?I!#56Z<:Q8A!#56%o!#3&$!~u/;TQ<l!|x%C!#563dQ7bQ!+Mo/2H!~t+<hQ8HQ!+$Q%ED!#56D[!#56Q!0dD$EEO2SEF!#AO&!#56'<O2SE!#ke&DjQ<8Q=_!#56?!0a1&SEHO2SEI!#56\D!#56$J!#56:E!#56'KO2!+?4$!+-++z!'J>+O4SEL!#56$L!#56%H!#3a%L!#567Ip!#3F-2H!#59$F!#597Jp!#~'N!#59:L!#599K!#59:>p!#549!'dU+!#T6$p!&x%/L!#59'f!#4-/LQE!1[i/!+I[7!#5IB!#59@LQE!1uX@3Dp!#`EX!#59&Z!uX%!#591M!#3i%!#59~!#59?p+024!#51~!#51@!#5$Z;=!#^\'>9!~t%!~g/;TQ=3!|j%N!#5$3}Q7b!}G%!#\V'<z!#\E+SEO!#4v:Dl!#4hL!4-s$EPO2SEQ!#@p&!+\}'<h!#aA+!#4[;=!#4['RO2SES!#4[\C!#4[$T!#4[:P!#4['U!+Il&!++0+o!'J;+O4SE!0@M$1K!#4[%!0o'%2K!#4[7!tL$!~h+!%z;$Cf>QEQ!#4^7Tp!$>PN!#4^:K!#4^9U!#4^:=p!#4Y9!#Ov$p!#_~/!sX$3!t6$!#4^'e!#3S/KQE!1Gq/!+WKG!#4n2!#4^@KQE!,AO@3!-f\$p!#mxS!#4^&Y!t5$!#4^2W!#4^~!#4^>p+020!#4V~!#4V7!#4MB!+eZ-<|Q!+biA!}W>B!}W%!,pK&Q=!+D9%=4Q!+a`%EY!}-%!+a`CQ6q!+aa/p!%}^&!'|0$!+aj9EXp!$ZZN!}1;!4<K3!+aVk!t+$!}#+d!{t0JQ<}Q!+`d/!s<&uQ!+_g'!sf%!{52!+OM~!+OM7Q@M!{'~!{'0!zzC!+\<-=NQ!+YzA!zz>A!zz%!,&{&Q!+Yw&=TQ!+YH%E\!zz%!+YHCQ6q!+YI/p!%~m&!'v&$!+YR$Q=R!z{3[p!$lwN!z{;I!#9-8=RQ=RO3Q=YO2SE]!yI~!yI0!'dU~!'dUH!+RP-=iQ!+PCA!y8>@!y8%!'dL&Q!+P@&=oQ!+Oz%E!'|7%!+OzSp!-^r&!'nJ$!+P'$Q=m!'`h2E^p!%ImN!y9;!+O~;Q=mO3Q=rO2SE`!y9~!y9$p+01d!y3y!y&D!+H{,>3Q!+FnA!y&>?!y&%!+;|&Q!+Fk&>9Q!+FM%Eb!y&%!+FMXp!'fq'!+FS$Q>7!&9%%o!y,/ap!%OoM!+FQTQ>7O3Q><O2SEc!y,{p+01`!x}p!xtC!+@2->FQ!+>GA!xt>>!xt%d!xt+!+>D+!+>3%Ee!xt%!+>3]p+02:!+>6$Q>J!xt&np+01j!xw,d!xrKp+!+>7VQ>JO3Q>NO2SEf!xwsp+01\!xog!xfD!+7p,>XQ!+6,A!xf>=!xf%g!xf+!+6&+!+5q%E!/+O$!+5qiQ>\!xf&mp!'Wg+!xi&gp!$-+N!xi;!+5u;Q>\O3Q>`O2SEi!xikp+01X!xa^!xXD!+/X,>jQ!+,mA!xX><!xX%j!xX+!+,j+!+,Y%E!2;#%!+,Yk!xX&lp!'Q%1!x[$jp!#}0N!x[;!+,_0>!'A%gT!x=U!x4D!+#-,>{Q!'}CA!x4>;!x4%l!x4'!'}@,!'}/%Em!x4%!'}/kp!&@y'p!'J,16QElp!#swN!x4;!'}70!'yJ\p+01P!x+L!w{C!'v\-?=Q!'tqA!w{>:!w{%n!w{+!'tn+!'t]%E!26X%!'t]pp!'Bf:QEnp!#jdN!w~;!'te0!'pxTp!#p{$!'3-`!'n2-?NQ?!#SF[9!wm%p!wm+!'lD+!'l3%E!+<S%!'l3up!&f+5QEpp!#asQ1Q!wp9!'l;0!'hNLp!#Or$!'++W!'f0-?\Q!'dhA!w_>8!w_%r!w_+!'de+!'dT%Es!w_%!'dTzp!&d'0QErp!#fOQ!&d[%!wb7!'d\0!'`oDp!#=:$!&|}N!'^Q-?jQ?!#?+[7!wQ%!$Ox'!']-,!'\u%Eu!'\u~!&Se0QEtp!$YlQ!&T=-!wQ5!'\}0!'Y8<p!z&%!&v;E!'Vr-?yQ!'U/A!w@>6!w@%!/,R'!'U+,!'Ts%Ew!'Ts~!'Ts'p+01RQEvp!$^%Q!/Ri3!wC3!'T{0!'Q64f{!w8$!w/1Dg!uP,!'KahDPp!$`NQ!1T;%p!&um'OO!$bh$!uP'!'Kf0!'Gv+fw!&k>+Di!u?-!'BIgD;p!$bbQ!/M]-p+01@OO!$b`<Ex!#Mu$!'B@'wO1Q@YO2SEyO2SEzQ!&hL$Ex!&h8$@QQEy!%00%@M!&hL'!s\%fo!sI$RQ@XfA!&hL%VQ@Wp+02A!sA$SQ@Vfg!s1$Up!'@1,f@f?O!&gy,SE{O4!s$I!$g'~!$g'bQDi!&hE$DFQ3c!$|B$E|O!3G#&DGQ!$pe084Q!$p/6E}!%'D7!&g?-!&hN;B|g032jQBz!0'b~!0'b~!0'b'!0lxTg032GQ10!0In/1\O1O3SE~O2Q5:!0dG+!0>kDGQE~!sS&O7SF0!&Ou'F0!0JYGd!1:e$BkQ4uO1SF1!0UX+4!%<G$!&OJ$F1f1!s?%1!s?&!/s=1!#9S8!1oN%VO!/sT~!/sTX2SF2O6!&o{1BNQ!&,0/Q84QBhQ!&'f3F3!&q<=!sx%!&q5AA!t8$!&gj,5@!&q5un20!su%10211000!s'$p+02f!%1v$!&q^4e!/mj$!%O,$1QQ!/_r$6oQ!/_M;QO2SF4!/_M~!/_MUF4!/_M>!/_=1!/\s'!/XU'F4!&qRE!/W{~!/W{2F4!xy9!/Wu$!x7$eSF5Q75!&uc/!/OS$!uDH!/OS~!/OS2!uD7!&sp6!s+%!&VF&F4O2SF6Q7hO4SF7Q21Q7zO4SF8!/C\57Q!/4/,F9O2SF:!&q78!%A\0F4!/C9'F;!&tCA!s+%8FQF6!/1n$F<Q!/1n%fsQF:!&t#O7MQ!u?$!tu7!%1zBI!%-q817!%1z0!%214!&ku/SF!-e\,SF!-eV3!s$3SF!-ef&F!-ef$F@!%2#/!&l6-F!-ed0!%2B-F=!%2#9!s%/l!tI3A!%26%FA!tI%BO4SFC!yU&!vg$!&9\'8jO1SFDQ8rQ8n!#7p2E!/9FCF@O2SFF!%1`1F:O2QFF!y>$!-eX0F!-eX+F!-eX9!tw$O!{5$!-eX/!sa$FI!sa$J!-$}>8z!z2,K!z2'SFL!&xqIFD!%1X%F:!%1q+FBO3O3SFM!sB,90O3SFN!&y@1FEQ92QFDQF9Q8qQ8m!%1t%FBQ94Q93O9O4Q9=Q!/5O'9@QFL!/3O:!%fe4!uH%!/0Y%!/0:99J!%eGA!s+%9SQF6Q9!v;$O!s|$dO4SFP!/$4D!/#~+:7Q!-ri'!-p^'!st%!-p%>!%Zv::B!ta'!sh-!-lz9:G!%YnG:PQF6Q:UO4SFQQ!-\P@!uY-!-dH+:pQ!-a''!-^'1:v!t&'!t#B!%R_;:}!sh7!-Z78;2!%QOG;9QF6!-BH$FRQ!-EY@!ug-!-SJ+;cQ!-J%'!-G%1;i!t&'!t#B!%H$5!sh&p!tl,S!sk'SFT!-:'9O7SFUQ;y!&Ro<!-Ax9!%GGK<7QF6!&Qz'!-<\'!-<NAFUO2SF!%x?%FV!-<I0!uD<Q<KQ!-9`'!sL$!-8`9<UQ<VQ!-7<@<Y!u/'SFW!u2'SFX!&K$C!-6%$<_O4Q!-5I-!t^%!'C58FYQ<!%:X~!%:X~!%:X+<j!vP$qO4SFZQ21Q!-+pF=:O3Q!-#W~!-#WR!s-$!%/h/!-#K~!-#K~Q1>Q=BQF6Q=FO4SF[!wZ$!,y8E=XO3Q!,sn~!,snYF4!wP~!wPT!wGJ^!wG$bO4SF\!wG$!,myKF4!,my~!,myL!,j2~!,j2~!,j2~!,j2F=w!xi${O4SF]Q21Q!,d3LF4!,d3~!,d3O!,`D~!,`D~!,`D~!,`D5>@QF6Q>AO4SF^!x[$!,[XKF4!,[X~!,[XR!,Wi~!,Wi~!,Wi~>Q>R!xM$SO4SF_!xM$!,R}KF4!,R}~!,R}U!,O6~!,O6~!,O6m>d!x=$eO4SF`!x=$!,JJKF4!,JJ~!,JJV!,F]~!,F]~!,F]\>u!x,$vO4SFaQ21Q!,AqIF4!,Aq~!,AqW!,>+~!,>+~!,>+M?7QF6Q?8O4SFb!wt$!,9@HF4!,9@~!,9@Z!,5S~!,5S~!,5S<?H!wf$IO4SFc!wf$!,0gHF4!,0g~!,0g]!,+z~!,+z~!,+z'?W!wX$XO4SFd!wX$!,%%HF4!,%%~!,%%`!+}<~!+}<v?e!wJ$fO4SFe!wJ$!+yCEF4!+yC~!+yCc!+uV~!+uVe?s!w9$tO4SFfQ21Q!+q:FF4!+q:~!+q:f!+mM~!+mMT@4QF6Q@5O4SFg!w'$!+i[EF4!+i[~!+i[i!+ek~!+ekC@D!vu$EO4SFh!vu$!+ayEF4!+ay~!+ayl!+]q~!+]q2@\!vg$!&Jk%!+Y\FF4!+Y\~!+Y\o!+Ulz@l!vS$mO4SFi!vV$!+QzEF4!+Qz~!+Qzr!+N2i@{!vH$|O4SFjQ21Q!+J@FF4!+J@~!+J@r!+FPLFX!+FPBF4!+FP~!+FPr!+B]8FY!uC,!+B]~!+B]lFkO3Q!+?R'FkO2Q!+>?~!+>?~!+>?8FY!+>?4FTfvQ!+=z?!$KdG!+=s$!$<4,5@!$<+6!+=sb!+=^3F5Q!+<|1!+;1$!$F?H!+;1~!+;11!$F?I!$E{$AOO4SFl!$Cb9O7Q!$E?C!$E-$!+:/%!$E-QANQ!tJ<QF@Q!$Ak+l!$Ak-ARO1SFm!$Ak8n!u=9GQFHQ!$@G:!$=l$AQO4SFo!$@6JmQFMQ!$?g4nQ92!sC$!$?g=A]Q!+6~'A_QFo!+4t:AcQ!+2[1!ty&!+1~$!+1W9AiQAjQ!+037FP!+03D!+/}+AuQ!'~R'!'|H'!$?E$!'{`VAzQ!$?E,!sh'!'zr8!'zXC!$?4$!'yhH!'yZ+B8Q!'vW'!'tM1B<Q!$>J,!'ssVB=!sh6!'rm9!'rSC!$>{$!'q`H!'qR+BKQ!'ms'!'kf1BOQ!$>{,!'k?P!$>j$BEO4SFp!'fO9O7SFqQ!'j[>!'jMbBVQ!$>j,!'h{'!'hmAFqO2SFr!$>j%r!'hm0!uD<QB_Q!'ef'!sL%!'d#8BnQBoQ!'b[:!$>Y$BYO4SFs!$>YC!'am$BuO4QCBQ!'D7'CDQFs!'B<:CGQ!'@<1!tB%!'?Y%!'?:9FtQCNQCOQ!'=n8!'=`W!#H>$!'<p'!'<bAFtO2SFu!w]&u!'<b9!':g-!t-&!':+GC[Q!'8+4!sg&!'7>O!sZ&!'6i$!'6:9!'5xC!#Nr$!'4hH!'4Z+CmQ!',c'!''h'!sq&!'';UCq!#PR&!sh/!'&M8!'&3ICt!#Tz-!'$_H!'$Q+D0Q!&}N'!&{S1D4!t#J!#72;D5!sh6!&z'9!&yiID9!#[I&Q!&o>@!ud-!&x++DCQ!&rg'!&pf1DH!t#J!#7@6h!sZ'SFv!&k,9O7SFwQ!&o[>!&oMbDO!#bS&Q!&f&%O5f|Q!&mKAFwO2SFx!~a&x!&mK0!uD<QDWQ!&jD'!sL%!&iI8D_QD`Q!&g}:!#dK$DQO4SFy!&g}C!&g?$!&fo9!&dz$Fy!&dz<Fz!&dz1!&c4$!u4$!%#R9F!%+%$!$OZ~!$OZ~!$OZ%DkQF6Q!&a#&!&]JFDyO3Q!&XA~!&XA~!&XA~!&XAhD{!wW$!&W#%!&SVFE6O3Q!&N>~!&N>Y!$OT~!$OTzE8QF6Q!&L|&!&ISLF4!&IS~!&ISE!&Eg~!&Eg~!&Eg~!&EgFEC!x_$!&DM%!&@|LF4!&@|~!&@|H!&=8~!&=8~!&=8~!&=85EN!xQ$!&<$%!&8rLF4!&8r~!&8rK!&5-~!&5-~!&5-z!$hi$!&3yLF4!&3y~!&3yN!&21~!&21~!&21g!$i4$!&0|LF4!&0|~!&0|O!&0f~!&0f~!&0fV!$iZ$!&/YL!$iZ1p!&/Y~!&/YB!&/C~!&/C~!&/CG!$hP$!&-6L!$hP6p!&-6~!&-6@!&,x~!&,x~!&,x6!$gF$!&+kL!$gF;p!&+k~!&+k>!&+U~!&+U~1>Q!$f<$!&'HL!$f<F!&'H~!&'H7!&'2~!&'2p!$e4$!&%}L!$e4I!w5&!&%}~!&%}~!&%}m!$d-$!&$pI!$d-Lp!&$p~!&$p~!&$pb!$c$$!&#cI!$c$Qp!&#c~!&#c~!&#cO!$az$!%~VI!$azVp!%~V~!%~V~!%~V<!$`t$!%}II!$`t[p!%}I~!%}I~!%}I%!$_n$!%|<F!$_n`p!%|<~!%|<r!$^h$!%{/F!$^hep!%{/~!%{/SFz!uP,!%{/~!%{/~!u?%!%f:,!%{/~!%{/kF|O3Q!%zm'F|O2Q!%yZ~!%yZ~!%yZ1F{!%yZ'!%yR3Fvf{Q!%y5`Q!%qp;FpfvQ!%qSj!$G6,84!$Lmu!%qSK!sO9i2o3Kpm!t8$oi2p3Khd!s3$pi2q2K!%vj$qi2r2H!+=s$ri2s3Hb!3=r$si2t3RD!s3%!2y'$ti2u2S!3ad$ui2v2H!+>Y$vi2w2RD!s2$w!s+-ui2x3_H!0O0$xi2y3_H!1Zi$y!2G'$!u--12!vW&!uL%i2z2_!3-a$z!sRE{4Hac!2U2${!sT+1!sT3i2|1!%xy$|!}6$f0O6i2}3Ea!u[%}i2~3Hpm!sn$~i303HhdpB0130!tQC!s+$}!sL?212|i312Hr!sx$1!uQJ322FR!sX$2!sR'1!sR<32HI!sR$3!u{=!sR'43H!8q#$34!sSCp+01E!z/-!tV'1!v&>2!s{7!+,B$!sL-3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH0!sLH?!sLH@!sLHA!sLH1!sLHdi352HBpB0135i363He!}[%6i373HA!}b$37i383HA!s_$38i395Hself!s5$9i3:3H!2UE$3:i3;4H!2bJ%3;!t1$Bi3<1P!s7$<i3=2Pm!s2$=i3>4pad!t0%>i3?4pad!t1%?i3@3rst!s3$@i3A4pa!s4&Ai3B3eo!tJ%Bi3C3how!s3$Ci3D4skip!s4$Di3E5star!s]%Ei3F4out!sC%Fi3G3in!s3%Gi3H3nx!sN%Hi3I3Bu!#5Q$Ii3J3s1!tp%Ji3K3s1!to%Ki3L2s9!s2$Li3M2s8!s2$Mi3N2s7!s2$Ni3O2s6!s2$Oi3P2s5!s2$Pi3Q2s4!s2$Qi3R2s3!s2$Ri3S3s2o!s3$Si3T3s!1:P$3Ti3U3s0!s3%Ui3V3ra!s3%Vi3W2!v8&Wi3X2Σ!s2$Xi3Y3Σ!t{%YpB012mi3Z1!wA%Zi3[1s!s1$[i3\1!wt%\i3]2l!s~%]i3^2!vK&^i3_2g!s2%_i3`2s!s2%`i3a1O!s1$ai3b2O!t<%bi3c2rv!s2$!#:5$e!s+$ci3d2g!y=%do").
Qed.

(** From gz_comp's entry (handle [g1] at [A], the result so far [rv1] in s2; the budget so far leaves gz_comp's
    credit and live chunks and gz_error's) to gzclose_w's post: gz_comp(state, Z_FINISH) by [gz_comp_stmtA] (the
    pending input is the state's own, so no caller buffer), the handle's err if it failed, then the buffers and the
    tail ([gw_restA]). *)
Lemma gw_compA : forall (g1 : G) (A rac : Z) (f : option G) (file rv1 CT : Z) (Σ0 Σ1 : rts RT) (st1 : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z),
  rac = 0x8bba8 \/ rac = 0x8bbec -> addr (g_self g1) = A -> A mod 8 = 0 ->
  g_mode g1 = GZ_WRITE -> fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> src_ok g1 -> room_ok g1 -> in_int rv1 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ1 = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ1 (WalkA.pin PMc mo0)
    (gw_atX rac 0x8b090 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw rv1) A (owned f) (owned (Some g1))
       sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ1
        /\ (length (rt_live RT Σ1) + lv_of FGz_comp + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       [] (fun m1 => gzf st1 m1 A (Some g1))) cf ->
  implMA asegs node nstep obsF (gbind gops (gz_comp gops gfuel g1 Z_FINISH) (gw_comp_k rv1)) st1
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hphi HKC HC Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g1 A rac f file rv1 CT Σ0 Σ1 st1 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo Hrac
         EA HA8 Hmw1 Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 Hrv1 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
         HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  assert (Erac : ret_pc (wz rac) = wz rac) by (destruct Hrac as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
  destruct (asta_eq RT Σ1 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & [-> ->]
                   & Hfc & HI & [Bcr Blen] & FR & _ & Hf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  pose proof (af_sp0_range RT AF Σ1 m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 _].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (Hain1 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g1) 0) as [Es|Ns]; [destruct (proj1 Hfresh1 Es) as [Ea _]; lia|].
    destruct (Hsrc1 N0) as [off Eoff].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & _ & _ & _ & Hmem1 & _).
    destruct Hmem1 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom1 Ns N0). unfold in_off in Hroom1. rewrite Eoff in Hroom1. lia. }
  assert (Hcn : cr_compaN C KC phi PHI0 (cr_of FGz_init) g1 <= cr_compa C KC phi PHI0 (cr_of FGz_init) g1).
  { unfold cr_compaN, cr_compa. pose proof (cr_compN_le C KC phi HC HKC g1).
    assert (0 <= g_skip g1) by (unfold gz_ok in Hgok1; repeat match goal with H : _ /\ _ |- _ => destruct H end; lia).
    lia. }
  (* gz_comp(state, Z_FINISH) *)
  pose proof (Hcomp g1 A Z_FINISH 0) as HCo. rewrite Hpc_c in HCo.
  rewrite (gbind_mbind _ _ (gz_comp gops gfuel g1 Z_FINISH)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HCo; [unfold Z_FINISH, Z_BLOCK; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1 | exact Hain1]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hf1| reflexivity]|]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0)|].
    split.
    - intros bs off ua Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
    - split; [| exact Hec1]. intros bs off Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate. }
  { (* the pending input is in the state's own buffer: no caller buffer *)
    cbv beta. destruct (s_src (g_strm g1)) as [off|bs off] eqn:Es; [constructor|].
    constructor; [| constructor]. intros Hn. exfalso.
    destruct (Hsrc1 ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros [g2 r2] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  unfold gw_comp_k. cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after rac _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s st1 st2 m m1 Σ0 Σ1
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g2, r2) ms Erac Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ H => H) HXf3 (fun _ _ _ HR => _) Hpost Haft) as Hat2.
  { cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  apply gw_atR_pin in Hat2. destruct Hat2 as (m2 & b0 & HR2 & Hat2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr02 & Hsz2 & Hxp2 & Hs0r2 & Hdir2
                   & Hs02).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
  destruct (Hok2 g2 eq_refl) as [Hgok2 [Hnz2 Hhi2]]. unfold GZ_STATE_SIZE in Hhi2.
  destruct Hrel2 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof Hmem2 as (_ & _ & _ & Hpm2 & _).
  pose proof Hgok2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpc8 &
                       _).
  assert (Hcs2 : GzContracts.cstr asegs m2 (addr (fst (g_path g2))) (snd (g_path g2))) by exact (conj (proj1 Hpm2) Hpc8).
  pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
  destruct Hwb2 as (Emd2 & Efd2 & _).
  assert (Hb2 : 0 <= cr_back C KC phi g2) by exact (gz_Phi_nonneg C KC phi HC HKC Hphi g2 ltac:(lia) ltac:(lia)).
  rewrite Hfile2 in Hhead2, Hzs2, Hz2, Hat2.
  (* to the test on size *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
           (gw_atP 0x8bc20 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880) (gzw (if r2 =? -1 then g_err g2 else rv1))
              (addr (g_self g2)) (owned f) (owned (Some g2)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m3 => GzContracts.cstr asegs m3 (addr (fst (g_path g2))) (snd (g_path g2))
                         /\ rw_cells asegs m3 (addr (g_self g2) + GZ_OFF_STRM)
                              (zs_head ni (s_ain (g_strm g2)) ti no ao to p1 p2)
                         /\ gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m3 (addr (g_self g2) + GZ_OFF_STRM) g2 ti
                              to))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
  { intros ms' <-.
    apply (gwA_cR g2 rac r2 rv1 (owned f) (owned (Some g2)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 _ nxt inp outp start skip how eof past rst pad0 pad1 _ (fun m' a' => m' = m2 /\ a' = b0) ms
             Hrac Hr02 ltac:(left; reflexivity) ltac:(lia) ltac:(lia) ltac:(unfold in_int; lia)).
    - split.
      + assert (Hbn : 0 <= cr_backN C KC phi g2).
        { assert (Hph : 0 <= gz_phi phi g2) by (apply gz_phi_nonneg; exact Hphi).
          assert (Hid : 0 <= gz_ind g2 <= 1) by (apply gz_ind_range).
          assert (Hs2 : 0 <= s_ain (g_strm g2)) by lia.
          unfold cr_backN, gz_PhiN.
          assert (0 <= C * (s_ain (g_strm g2) + gz_phi phi g2)) by (apply Z.mul_nonneg_nonneg; lia).
          assert (0 <= KC * gz_ind g2) by (apply Z.mul_nonneg_nonneg; lia).
          lia. }
        lia.
      + lia.
    - intros m' a' [-> ->]. split; [exact Eb0|]. split; [exact Hhead2|].
      split; [exact Hcs2|]. split; [exact Hzs2| exact Hz2].
    - exact Hat2. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_restA g2 f file (if r2 =? -1 then g_err g2 else rv1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp
           gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip ni no ti to how eof past rst ao
           pad0 pad1 p1 p2 ltac:(lia) ltac:(lia) Hgok2 ltac:(rewrite Emd2; exact Hmw1) Hmsg2 Hfresh2
           ltac:(destruct (r2 =? -1); unfold in_int; lia) Hfields2 Hdisj2 Hrng2 ltac:(rewrite <- Hfile2; exact HA8)
           Henv0 Htp ltac:(rewrite Efd2; exact Hwr0) Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr
           mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From gz_zero's entry (the seek cleared, the frame pushed) to gzclose_w's post: gz_zero(state, skip) by
    [gz_zero_stmtA], then gz_comp from either of its returns ([gw_compA]).  Clearing the seek moves its zeros from
    the potential to gz_zero's bytes, so gz_zero costs gzflush's share of the credit (PGzflushA's [EPs]). *)
Lemma gw_zeroA : forall (g : G) (f : option G) (file CT : Z) (Σ0 : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z),
  f = Some g -> api_ok f -> gz_room f 0 -> g_mode g = GZ_WRITE -> g_seek g <> 0 -> gz_ok g ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat ->
  CT = cr_flusho C KC phi PHI0 (cr_of FGz_init) f + cr_of FGz_error -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ0 (WalkA.pin PMc mo0)
    (gw_atX 0x8bb90 0x89bac (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880) s2
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ0 s ra s0 s1 s2 s3 s4 s5 s6 s7
       s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g))) cf ->
  implMA asegs node nstep obsF
    (gbind gops (gz_zero gops gfuel g)
       (fun x => match x with
                 | (g1, r1) => gbind gops (gz_comp gops gfuel g1 Z_FINISH)
                                 (gw_comp_k (if r1 =? -1 then g_err g1 else Z_OK))
                 end))
    s (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file CT Σ0 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo -> Hapi Hroom Hmw Hsk0
         Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk ECT Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
  { pose proof (Hroom g eq_refl) as Hr. replace (g_seek g =? 0) with false in Hr
      by (symmetry; apply Z.eqb_neq; exact Hsk0). cbv iota in Hr. lia. }
  pose proof (gw_skipne g Hgok Hsk0) as Hskn.
  pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal0.
  assert (Hskc : gz_skp g = g_skip g).
  { unfold gz_skp. replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsk0). reflexivity. }
  assert (Hzc : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  assert (Hzc2 : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g + cr_alloc C PHI0 (cr_of FGz_init) g + KC
                 <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  destruct (asta_eq RT Σ0 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & ->
                   & Hfc & HI & _ & FR & _ & Hgzf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  (* gz_zero(state, skip) *)
  pose proof (Hzero g (addr (g_self g))) as HZ. rewrite Hpc_z in HZ.
  rewrite (gbind_mbind _ _ (gz_zero gops gfuel g)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HZ; [lia | exact Hmw | exact Hrm | exact Hfresh | exact Hmsg | exact Hout | exact Hsrc | exact Hroom0]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hgzf1| reflexivity]|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0) | exact Hec1]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. lia. }
  { lia. }
  { lia. }
  { lia. }
  intros [g1 r1] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after 0x8bb90 _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s s st2 m m1 Σ0 Σ0
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g1, r1) ms
                ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ o => o) (fun b a => ltac:(pose proof (af_sp0_range RT AF _ _ HART1) as Hsp0r; unfold SEGTOP_A in Hsp0r; unfold ERRNO_IV, TP_A; cbn [outside]; split; [lia | exact I])) _ Hpost Haft) as Hat2.
  { intros m2 a0 Hf HR. cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  pose proof Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & _ & _ &
                      _ & _ & _ & HR2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh1 & Hmsg1 & Hout1) & Hwb1 & Hused1 & Hr01 & Hdir1 & Hxp1 & Hxp1' & Hsz1 & _ &
                   _ & Hs01).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile1 _] Hok1]. cbn in Hfile1.
  destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]]. unfold GZ_STATE_SIZE in Hhi1.
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hwb1 as (Emd1 & Efd1 & (Hsr1 & _)).
  destruct (Hsr1 Hsrc Hroom0) as [Hsrc1 Hroom1].
  (* gz_comp's gz_init part is no more than the entry handle's *)
  assert (Hal1 : cr_alloc C PHI0 (cr_of FGz_init) g1 <= cr_alloc C PHI0 (cr_of FGz_init) g).
  { apply (cr_alloc_le C PHI0 HC HPHI0 (cr_of FGz_init) g g1 Hcri). exact Hsz1. }
  assert (Hcc : cr_compa C KC phi PHI0 (cr_of FGz_init) g1
                <= cr_alloc C PHI0 (cr_of FGz_init) g + cr_back C KC phi g1 + KC).
  { unfold cr_compa. pose proof (cr_comp_le C KC phi HKC g1). lia. }
  assert (Bud1 : rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat) by (split; lia).
  destruct Hr01 as [Er | Er]; subst r1.
  - (* gz_zero done: s2 := 0, gz_comp from 0x8b01c *)
    change (if 0 =? -1 then g_err g1 else Z_OK) with Z_OK.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x8bba8 0x8b090 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR0 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ ms ltac:(lia)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x8bba8 (Some g) file Z_OK CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra
             sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - (* gz_zero failed: s2 := err, gz_comp from 0x8b060 *)
    change (if -1 =? -1 then g_err g1 else Z_OK) with (g_err g1).
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x8bbec 0x8b090 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw (g_err g1)) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0
                s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR1 g1 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1
                s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ ms ltac:(left; reflexivity)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x8bbec (Some g) file (g_err g1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2)
             c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(right; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

Theorem gzclose_w_okA : gzclose_w_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Halign Hzri Hzrd Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z Hpc cfk_of cstack_of cpc_of gunr_munr gbind_mbind gret_mret.
  unfold gzclose_w_stmtAr, call_contract_Ar. intros f file Hroom Hmode Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hwok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  destruct f as [g|].
  2: { (* NULL: Z_STREAM_ERROR *)
       change (gzclose_w gops gfuel None) with (gret gops ((None : option G), Z_STREAM_ERROR)).
       rewrite gret_mret.
       apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
                (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s) cf
                Hms HAp).
       - intros ms <-. exact (gwA_wexit file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hfc HART Hcall).
       - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
         exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
         split; [reflexivity|]. split; [cbv beta; cbn [fst cr_backo cr_flusho]; lia|].
         split; [reflexivity|]. split; [reflexivity|]. split; [lia| exact (live_keep_refl _ _ _)]. }
  pose proof (Hmode g eq_refl) as Hmw.
  destruct Hat as [Hf Ha0]. pose proof Hf as [[Hfile _] Hok]. cbn in Hfile. subst file a0.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi. clear Hok.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal.
  apply Forall_cons_iff in Hal. destruct Hal as [HA8 _].
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  pose proof (Hwok g eq_refl Hmw) as Hwr0.
  unfold gzclose_w.
  replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hmw; reflexivity). cbv iota.
  unfold gz_seek_pending.
  destruct (Z.eq_dec (g_seek g) 0) as [Hsk0|Hsk0].
  - (* no seek pending: gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with false by (rewrite (gw_skip0 g Hgok Hsk0); reflexivity). cbv iota.
    rewrite (gbind_mbind _ _ (gret gops (g, 0))), (gret_mret _ (g, 0)). apply implMA_mret_bind. cbv beta iota zeta.
    change (0 =? -1) with false. cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x8bba8 0x8b090 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK)
                (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11
                (rt_credit RT Σ - (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
                 + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ) + lv_of FGzclose_w)%nat)
                [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      apply (gwA_wN g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ _ Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0).
      pose proof (cr_compa_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) g Hcri). split; lia.
    + intros ms' c' Hat1 HA1.
      apply (gw_compA g (addr (g_self g)) 0x8bba8 (Some g) (addr (g_self g)) Z_OK
               (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error) Σ Σ s PMc (cfg_model cf) c' ra sp
               gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) eq_refl HA8 Hmw Hfresh Hmsg
               Hout Hsrc Hroom0 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil eq_refl Hfk Hcr Hlvr
               Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
  - (* a seek pending: seek = 0; gz_zero(state, skip); gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact (gw_skipne g Hgok Hsk0)).
    cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x8bb90 0x89bac (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
                s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      exact (gwA_wK g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ True Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0 I).
    + intros ms' c' Hat1 HA1.
      apply (gw_zeroA g (Some g) (addr (g_self g)) (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
               Σ PMc (cfg_model cf) c' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo eq_refl Hapi Hroom Hmw
               Hsk0 Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk eq_refl Hcr Hlvr Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
Qed.

End GzCloseW.
