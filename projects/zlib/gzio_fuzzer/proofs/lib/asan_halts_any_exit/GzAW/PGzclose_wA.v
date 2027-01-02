(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ImplMA GzContractsA GzKeepA KitA WalkA RtCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzLeafA GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import KitAW GzCreditA GzWriteContractsA GzWriteCallsA GzDeflCallsA GzSzA.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzclose_wA () := KReplay.lz_vm "#&DPI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!up,4Init9Datatypes6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface3rts!sq_3GzA<GzContractsA5env_A!sy_2Gz;!sx-5ownedK!v/C2I!tAa6GzDefs4gzst!v|a!u627at_file!w+`Lib6ImageA5asegs!y625Logic3and!u1p3gzf!t882eq00C!}6@7Z_to_bv!ysc?GzLib!yv,;errno_cellAC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!u1A;bv_unsignedK!{/ngz_fn0G!xwc2FP4frm!~`lART!sqj7call_ok!uXc4Exec3evtC:!so]4GzAW;PGzclose_wA8GzCloseW7gw_post!#3Z;4prod01C!#3Xg>Z_STREAM_ERROR!w1j8entry_!u;/!#;j52!#8%o4TP_A!~n,5Lists7ListDef6Forall00I!vtA0C4!}O&!sf%4List2InC!s];3fst!sC=snd!z{krt_live!tn74incl!uO<3nat!#=#k9rt_frame!#823Peano2le00!v,<6length!sF23Nat3add!{6b9GzEnvLaws8env_laws!sxl;law_mem_inv!s{l7law_stk!swl=!sw%ack_sep!vmmlaw_perm!twqown_write!twrush!wiqpo!vjm?law!|N%_local!t#l>!t#,refl!u#wtrans!u#wmono!u#wabove!u#qclient!|mp@!s~-!{vd3Lib3Mem7!#4[e3Lib5Frame3!#4Ta!#96,6rt_sp!#:+kSTACK_WIN!#Gv<!#9Pa!#@c-RT_!t?$!svj:U!u5%TOP!u5<6modulo!#A}?1!#JN@D!#JN,_in_rang!#KF<2lt!suA:bv_!tc$us!w;=powC!#Oj7not!#W4:?!s<2>Riscv!#WS+wview!|'g2wa!#PE9x!#A^`!t/'3mr!#UhD1!y\j<af_sp0!xE&!{PjSEGTOP_A!#ED'9micromega;ZifyClasses7rew_iff!z}=of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_leK!#UC:1!t/B6mkapp2!t0+5!t/$8PeanoNa!#EX+!tP=7inj_ad!#SwuA!syuD!syu6!syn9gz_callee05!w9>9is_nonneg!yu<>pow_po!sN'!~484True00!sj<:pow!sf9!}j,:comparison!sp>7!sL%e!#Tg<list02I!zk5:ZM!zv,!s|$!w%$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!#Pb?!sEB1!u2N1!vRB!#h@<!sF%!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI2!slF!{dE3Op203K!vaA!vAG!u#F4!x7<8B!sm&!sH6!|+-CZ!sT$Checker_sou!xl?bool!#sU-!sF81!t@A=!t@0!sR6!{\&4find!#Cc78eq_ind_r!#M2a5GzRel7gzf_re!#R%b!#:j2o!#Yfb!#df%=GZ_STATE_SIZE!#Ddb6MState2MS!#Npimk!#fI_6Common8PropExec7seg_ro!#[I_3GzA4KitA:keep_intro!svh4ke!#T>`!vV,:munch_refl!#N1?3!t=i5!t=$!u1jwmono!#[Dc!tk-w!#Z7b!sr,9stk_car!#i6,!#3_+!#Hx-;!#Jp%_rev!#3k8!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!#KaDap!ysd4Step8rw_cellsI!vqcCells4cell00K!ssn5!#<2H1!v,c3TacA!v+'_split_CB!#pT<!wHf3Tac;mk_CB!tD%!#5sn6v_addi!#Y,@9bv_!#}J%!$27C!#ZoB!$$J%_obligation_1!$1Z@3Sem5alu64K!sN@5Instr5aluop01!$2VH4sext!vno8alu!vp%!xcb8StepFast;sf_evt_step!uwHinstr08K!uwItree02!sSO1!#^CY:fetch_wo!#\O=!#Ct$2!t0Z8is_ecallI!vFM0!y?BDecodeC:d!s-$_any!xHl8sf_congTK!ueY>machine_result01I!snY=!sn'state00!y|N7!sRHmsize04!xDZ<write_to_mem!#6JcMem3le8!x3l@sf_install_store!#5V@6bv_add!v%K6BvBase=Z_to_le_bytesI!#6,C4cor!x7D!sO,1!v+p!u|$8_direc!$,5,!$-R1firstn!sE;5skipn!tel=sf_addr_ztobv!#Og;!#xtc!#8\29b_add!#9Zb!#Bd'D!#oq'!#<4&!ya$!uD67f_equal!sC86eq_sym!#aB;9add_assoc!wGl6!wG$!y~m7sf!#JLg!vu$7zhand!$D5d!ss$5zsiz!sqd!#FX$:!#E;%!swf!tj$>!#F6'bou!$7D`!#En&5dfac!{Dj!#~6%!#3G$_cbytes!#JAn1!#q:7!#k&$1!u9h!#J7,!u:$!$BNd!u6%5c!ykm6!vw%!ygr!$++g!to%8cell_upd!tqh4ztg!#wjB9and_morph!#w2Beq_iff!#PyH5!#eAD7!}9dMem:!$?@$_!#@de3Tac?!}5&tx!#]}$K!szf4ib!#l1$!}663and!#TEh5ib!}$f3Tac9!uz+!#jqE6!$&o8or!$H?3!s@%5False!$'4d!#]4$6inside!ulg4zins!sog=!#bh$!#I-$h!sxg:zin!#6S%!vUi;!#bP$!$9khTac;stk!ug+!#HEC2w!$8Tj8af!$>0$!svj7a!$<}$K!{:;!$1qj=!$?5&tatic!u4kin!$P7$!sui9in_f!v|o@!sw+_shadow!{3i7out!~c$!$Z2w8gwI_ini!$[9y3gwI!u}`!$XZ28ERRNO_IV!s|p9live_ke!#_kO5!sRG;branch_cond!#c>J6bv_eqb!yUc!#\y3!#N`l<sf_!uO&pc!$ac|exi!#KD_!#|T18res!$m%$!$Ce;opp!t?n3gzw!zfc4KitA6gzw_wz!#EJD6!wSy4gw_R!v7b!$$,%6g_self!w+n6src!$%tk6g_mode!ssi8GZ_WRITE!vYnek!xQy6gw_atX!tx_!t'47gw_sp32!uub!$0E$5fp_of!vhjx_hav!xTj3g_x!telnext!#4M<mul!yam!#Vsa!$|]2POS_MAX!tni5x_pos!#3'nin_int!tli4g_fd!wOlwa!tfk8g!#k_&!wKig_h!#FD`!sr,7g_star!thme!~jlg_past!u]lleve!}\j:g_strategy!tmlreset!#3Klkip!#4]<!#FCa!x^1rr!srjs_ain!uxmt!$sFc!ss's_nou!wbks_a!ssl7GZ_READ!sti4zle!wFkb_data!tfjg_!y-d!#@9$8out!#WQc!{d0!y-mg_path!#3Ukagain!#z#;!$Mg:9False!sE$!w6hgz_owned!$]X<add_0!$O#`3GzP6GzCall>disj_all_keeps!%-96;!%0f$_imp!$F5i=disjoint_f!$Kwa!#Rv2!uD'!szn5!v7%!w5aA7GzKeepA9gzf_!sxd!#`:-af!$z9&const!s~k=!s{l!#u:'8ro!$C`d1A6LayoutHg_GOT!#c#%_offset!t,$!t+hOg!t$'memory_dynamic_addres!u9cS!t&$3SHB!t|h@!v&%detect_uar!uzk!sx&!%3x$use_after_return!$%'n2!zuj;af_acc!#:Rc3!#zT%5wr_at!x\iac!#mWj=af!uX$!$yHd!#`#'=acc_zero_byt!#b6<=mod_po!$0i&!#`U49SatDivModCZ_mod!$qn%!$s,&!wYf8bytes_a!#V\<6shiftr!t;g@!t;'_ov_read!$CdY=!se&!$@i$!#K/<div!#>9<div_po!sd=Bdiv_lt_upper!wh%!#e?D5!su<?!ve%_!tE%w!#^;h6gz!$gYe!$hN'_hea!#BYimsg_add!$j9ipad0_14!ssh;GZ_OFF_STRM!tlizs!vWm9gz_fields!y7l!$Lpa!ti0zsta!%EXc!su%<ivs_!#F:&!sxh5gz_f!#q_b!#Ms&b_ptr!%bch6gz_src!%`Zc!#WP+src!xAicomp_liveK!u`p1!#nKx9gw_skipn!#?tc7ZBridgeBinr64!%>,+lit!t%k6zr!su$!#<F;eqb_eq!#:?<eqb_neq!t^_!$u,3v_auipc!#>'A!$M9hF!$Q06_r!$g]Dconca!$e8o7b!un%!$'MM2!%C\Dextrac!%`A>N!$d#L!$ZT%@!$ZO&_to_wor!$N/dMem8load_u64!xFh@!#Q0&!#Bb$a!|@d!#L%$7cell!stf!$,d/!uo$goal!xhN6!tPl?!$`v,lo!#Fm<!$1^09bvmap_!#kVa!$qk5srli!$ouM7!$ouIz!$ouv!tzL!wz%9!tOo5!$^b$!#4-n!$r@%!uHN:!~Wg3sxb!sngAsext!#5F&_byte!$l2M1!$:oS2!${a;4neg!uHh4sx!$,W`!w%+le4!sng@!w%0!s{f!#7R%w!#7R0!w~N3!|brlui!sxpb_lu!#3&N1!~0p!%%:$w!%#mH32!sNFlow!zQa!tr4w!tr%!vBN;!{yhz!#3|iz!#3|2!s|c!#=0/load8!$/@e3!$ns42!$[IE7!w]N3!tnl:sf!$ta$MR!szl7sf_btg!vcd4Exec8evt_don!%]S:x!#Pkz<g!#6%&ni!#Lo`!#g+&7sx32_wz!ss_!#TY':head!#rP%!$C0}R!t'~tP!$Vk}self".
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

(** gzclose_w's result from close's result: Z_ERRNO if it failed, else [rv] ([cw_val] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC2W/PGzCloseW.v). *)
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
    ([cw_or_val] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC2W/PGzCloseW.v, in the form the ASan stepper leaves). *)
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
  ltac2:(KReplay.run1z (kr_t_PGzclose_wA ()) [] "#1,op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g002YQ!tt$3ES1<!tk$!tc&=O1S1>Q1;O2Q11Q12Q!tg%?O1S1@!sc%3jS1A!sD'6!s^%BO1S1CpB1!v/$Dp,2Clp,2StQ!v<$4Lp,2RTO1g005WS1E!sB$p,3ptr!sR&4addrp,3envp,7cl_livep,9cl_frames!sh$f0f3f2f4g006j!sf+DSp,2ISp,7dblocksp,7i!s0%g008;S1Fg008]!sW3O3S1GO1S1HO6S1IfTfRf1O@g009jg00;=S1J!tx1!t8+!t}'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tm5Q1HfWf3f5fMOCg00<JS1Kg00<eS1LQ!tL~!tL$f4f6fXQ1HOBg00>4S1MQ1;fNg00>NS1NQ1:fXO2O3g00?4S1Of7!x1$@PS1Pf5g00@lS1Qg00AIS1R!sU&p,8stack_ofg00B3S1SO1O2O2g00CFS1Tf:!sl$DNS1U!xD%6f:!t3$EYS1V!s9%7f;f[f8O5g00FhS1WQ1Jg00H1S1Xf8f]f\f[fZfVfUfLfKfJfIfHfGfFfEfDfCf;f:f<f9f^g00IOS1YQ1AQ!x[%ZQ10Q1Hg00IoS1[O4S1\f:OHg00KDS1]!t&+YfXfW!t0$TfSfRfQfPfOfNfM!t@8BfAf@f?f>f=g00LTS1^!~X'<!s%'3!s81!sA2<!|]+_O1!s/%`!s/%!s3%a!s3,!s7%bf<OSO3!},%!s+;f0Q!ya~!ya+6f8fZ!ya$Q!y\%QQ!yW%[O2O3Q1Of:O1Q1Pf8Q1QQ!yC%[!yC0Q!y>'Q1Tf=O1Q!y4'9f=O3Q!y/':f>f^f;O5f:Q!#3O];f>f=f?Q1If_f]f<O@Q1K!s]%!x3$@Q1If`f^f=O7Q1K!uK&^!uK%g00M2O2S1cO3Q!}g$NDS1dg00NeS1e!t^%Q10O2S1fQ1fg00OES1gQ1e!z;$!s?$hQ1Y!s4%!u'&g00O\S1i!se+f0O3!|9$P9S1j!s=14S1kg00PVS1l!uH%=O2O3i202pnpB0120Q1I!tm'QeS1mQ1h!v0,f?O1Q!sa'<O2S1n!sS$Q1m!tt%g00R>S1oO2S1p!v^/f?!tb$R]S1q!se+!}u$SnS1rg00THS1sQ1hQ1n!~T$ThS1tQ!s9$!tO1O2!s<$fQ1IO2S1uO2!s$,Q!~Q$Q1Xf=fbfaf`f_!}L$!}<7@f?fAf>fcQ1\f?OHQ1]!sZ+^!~-[Q1bfAOSO3f0!y-&Af@fBQ1Ifbf`f?!y-/aQ!xy&Q1d!uF$fQ1g!ux$k!w'+@O2S1vO3!wc1Q!w^3B!w^-?O2S1w!sN,!wN1!sP$q!sP+O3Q1r!w+%Q1wO2Q!w:6B!w:%!w/2!u<'b!u<FAO2!u9DCO1Q1v!u,;C!u,-@!u,2v!u,9C!u,4!y4,Afffefdfc!xZ$!xJ7DfCfEfBfgQ1\fC!y4%!sZ'!y<\Q1bfE!y4%!v\&d!v\FDO2S1x!v_DF!xr-CO2S1y!vk;F!vk-C!vk2y!vk9F!vk6!u&?E!x`FGO1Q1x!ts;G!ts-D!ts2x!ts9G!ts2!x^,Efjfifhfg!x+$!wt7HfGfIfFfkQ1\fG!x^%!sZ'!xf\Q1bfI!x^'!vJ<GO2S1z!vMDJO1Q1z!vM;J!vM-G!vM2z!vM9J!vM4!tC5K!yk-HO2S1{!tO;K!tO-H!tO2{!tO9K!tO0!wt,Ifnfmflfk!wB$!w27LfKfMfJfoQ1\fK!wt%!sZ'!w|\Q1bfM!wt'!u~2M!u~-J!uT%!u{7N!u{-K!u{2l!s=,!v+8N!v+2!t-7O!t--L!t-9L!t-;O!t--!w2,Mfrfqfpfo!vX$!vH7PfOfQfNfsQ1\fO!w2%!sZ'!w:\Q1bfQ!w2-!u]1Q!u]-N!u]9O!u];R!u]-p,5Hlawsg00U?!#FM3!#D#35!tM$p,6clientO8!#A>$VQ!sa83envO5S1|!sL%Wf!sL@}!sL%Y7!tR@O5S1~!sP%ZN!ss:4S20!sI%[`!uJKO7S21!s[%]7!s[CO6S22!sS%^I!uK?23!sL%_Z!sL<!tO+6S24!sT%a3!sQ&!sK$!sE&3S25!sE%bK!sE96!sE%cd!sE97!sE%e<!sE9!x9&fU!vMB!xi'6S29g00gm!uPD!sZ,7S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2F!}K,Rfwfvfuft!|s$!|c7UfTfVfSfxQ1\fT!}K%!sZ's!}U[Q1bfV!}K'|Q2FQ1KQ1}Q2E!ti,Vf{fzfyfx!t7$!t#7YfXfZfWf|Q1\fX!ti%!sZ'!tq\Q1bfZ!ti'!t`%KQ1~Q2D!ti,Zp+01@f~f}f|!t:$!t&7]f\f^f[p+01AQ1\f\!to$!s`/!tz\Q1bf^!tr'!ti%KQ20Q2C!tr,^p+01Dp+01Cp+01B!tV$!tC$!t37af`fbf_p+01EQ1\f`!t{+!si3!u7`Q1bfb!u/&!t~&KQ21Q2B!u/,bp+01Hp+01Gp+01F!tb$!tI-!t97efdfffcp+01IQ1\fd!u5+!so7!uIhQ1bff!uA'!u8%KQ22Q2A!uA,fp+01Lp+01Kp+01J!tn$!tU,!t98ifhfjfgp+01MQ1\fh!uA+!so7!uUtQ1bfj!uM'!uD%KQ23Q2@!uM,jp+01Pp+01Op+01Np+01M!ta,!t98mflfnfkp+01QQ1\fl!uM+!so7!ua~foQ1bfn!uY'!uP%KQ24Q2?!uY,np+01Tp+01Sp+01Rp+01Qp!tm0!tE@qfpfrfop+01UQ1\fp!ue+!s{7!uy~!uy1Q1bfr!uq'!uh%KQ25Q2>!uq,rp+01Xp+01Wp+01Vp+01Up!ty0!tQLuftfvfsp+01YQ1\ft!u}+!t/7!v9~!v9=Q1bfv!v1'!v$%KQ26Q2=!v1,vp+01\p+01[p+01Zp+01Yp!u,0!t]Q!tI$zfwp+01]Q1\fx!v7+!t57!vK~!vKIQ1bfz!vC'!v:%KQ27Q2<!vC,zp+01`p+01_p+01^p+0!uH%!u9,!tiQ!tI$~f{p+01aQ1\f|!vC+!t57!vW~!vWUQ1bf~!vO'!vF%KQ28Q2;!vO,~p+01dp+01cp+01bp+01ap!uE0!tuU!tR,!ta$@p+01eQ!st%A!v^+!tD7!vr~!vrUQ!tg%C!va'!vX%KQ29Q2:!va+p!u]'hp+01gp+01fp+01ep!uK0!t{U!tX,!tg$!xQ$i!vd&E!vd+!tD7!vx~!vxU!vd&G!vd'9Q2:fap!w@0JQ!s3%jp!uH'GfvO8g00iGS2GQ!sv%JO2f{!#oK&p!v6'!t>$k!sq$O!#Mk%jSS2H!s[&!tb$I!#p\$p+01lO2S2IO4Q1KQ1PQ1Qg00k]S2J!s|+HO2g00lkS2KO2!sd$!#WF%Pg00n<S2!sy%g00nYS2MO2Q2!sH+Q2LQ2IQ1^Q17O1S2N!sr$oiS2OO2Q1MQ10g011;S2PQ2IQ!sF%11[S2QO3!#[_1p!vA'np+01m!u3$!ub+!x`,!x8U!wm,!w|$!vE$o!yo&K!yo+!tD7!wf$ip!z5~!z5N!yo&!#]Z&!x`+!zN$K!x`,nO2!x]-Q!xX-KO2Q!xS'L!x1-!s6$Q!xI$!sl+oO2S2R!xV0R!x-$Q!xI,Q2P!s<,!x?-!tI6L!tI-M!tI2M!tI120O2S2S!tI0S!tI8S!tI1!y`0Mp+022p+021!sz$!uJ$p!xG0!wwU!wT,!wc$Np+023!y`&O!y`'!tD8!yt~!ytU!y`&!#`0'!ws3N!ws-O!ws2P!ws23O2S2T!ws0T!ws8T!ws3!s{-Q!s{24O2S2U!s{0U!s{8U!s{/!xn0Qp+026p+025!sx$!tz$p!wU0!w,U!vb,!vq$Rp+027!xn&S!xn+!tD6!y&~!y&V!xn&U!xn,!wM%S!wM26!wo0!s>,7O2S2V!wW8V!wW1!sa48O2S2W!sa8W!sa,!x80Up+02!sc$9!sh$!tP$!vw0!vOV!v+,!v;$Vp+02;!x8&W!x8+!tD7!xL~!xLU!x8&Y!x8/!w3,:O2!w07!sF+;!sF+QO3g0129!s?&<!x&,Q!sU,<O2S2XO2g012lS2YQ2Xg013HQ1:!$0t$f>!#:4+]!tn&!sc'=!#:4,2Q!u8$!t3+!sK+>!t'$41S2ZQ!$5B%!$?+$2[!s6$9O1S2\O2S2]O2Q10!sf%!v2$f0O2Q2Yf0!st,?!#:-'g014NS2^!uz$Cg014gS2_!tx&`g015dS2`f1O1O3Q1FQ1BO1S2a!$09$16kS2bQ1B!s%$!sg&7ES2c!sg&aQ2`f2O1!vb$8MS2dQ1Bf0O2S2eO3i211bpB012!vB$!$6@$i221apB112!#:V2[p+02@!u5$!v0$!vZ$p!zE/!yuV!yR,!ya$\p+02A!{T&]!{T+!tD7<p+02;p!{r~!{rN!{T&_!{T-!y`$]!y`5AO2Q!y;4_!y;6BO2S2f!#5?&!y9'Q!y4+cQ!y/+!y#%Q!xz1Q!xu+d!xu+Q2e!#~-%!xa-!x\,!{j%f!tn5`!tn6C!#B3+!tk5d!tkLe!tkG!zG0_p+02D!tQ$!vF$!vt$p!y-0!x^U!x;,!xJ$`p+02E!zG&a!zG+!tD7!z[~!z[U!zG&c!#Aw,!wv'D!z77c!xG6F!xG?g!xGLh!xGGg018o!#Ce$,2AFp!wP'!uI$XO5!#=?'g01:CQ2KO2!#D>-bO2S2gO2!sJ$gQ2OO2O2g01;SS2h!#}S3!v8%2O2S2i!#}Y5!tF$O1O2S2jQ1uO2S2k!t%$g01<:S2lQ2iO1S2mQ2LQ2lQ2jO1S2nQ2lQ1uO1S2oO2S2pO2S2qg01<ZS2rQ1o!w6$r!sL$Pg01=?S2sQ2iQ2mg01=aS2tQ10Q2mO2Q2kQ2pg01>;S2u!sa$o!sg'0!#Qg$>aS2v!tK$!s%%Lg01?AS2wQ2jQ2nQ!ss&nO2Q1uQ2o!s7'!ti$xOBO<p+01CO4Q2qQ!vA&tQ1tp,5lv_ofg01?dS2yO1!s8-A7S2z!v7%{!s=-BJS2|!s=%}!s='!$FV%!#GB&LQ2l!sA+2y!#;x$~!s;0z!s;$30O2S31!s@0|!s@%2O2S33!s@/!t2$1S34O2S35Q!w+4Q2sQ2}Q33Q!vd7Q!v_1Q2wQ2{Q31!sSJ!uE0Q2~!w$'~O2!uK0Q30!sA&30O2OB!uN0Q32!sC'2!sC01SO1Q34!sC'4O2O<p,3HlvO4S36Q35!w|%p,6cf!$Q+$1C]S37!ww$fk!wI2l!sN+Q37!vS%8!vh%!sQ-1S39O2S3:!vh8!sh1Q38!tj'8!ug$!sn,Q39!sA'!su$;O<p,5Hfk_dO4S3<Q3:!u2'!s\&2|!u+<!sH-O1S3=!sz&>!tq:!sU-Q3=!tU'=!tp6!te-eO4S3?Q3>!te3z!teD!zs&@!te&A!teB!x}$@!te'@!teAcO4S3BQ3A!te3y!teD!|o%3C!te&D!teByO1Q3C!te'C!teAzO4S3EQ3Dg01E4S3F!yq5G!#A/$!y1$S3HQ3F!~Z33I!sI&2~O2S3J!sI%!u41!#IT&3CO2S3LQ3F!#6]$3M!sb'oO2S3N!t,0!wW&O!sb'0O2S3P!t,0!sI&Q!sI'@O2S3R!sl0!z+&S!sI'2O2S3T!tP$!#9>120O!sC$UO1!td'lQ3U!w[$!tC/!sx&V!sx'=O2S3W!tC/!}9'X!sI'4O2S3Y!sl/!sI'Z!sI'!xL$[!tf+!#:a/27O1O2S3\!th0\O1O2g01EYS3]Q2[Q2\O2S3^Q2Y!sI$[O2S3_!sW'\O2!s?']!#=F&S3`!s/'a!sN'!s\$bg01FAS3cg01F]S3d!t,%f1O3pB0000i232HapB0123S3eQ3bQ3c!si']!#>N/3S3ff1Q2tg01GAg01Gg!t7'O2Q3_eS3gO1S3hQ3`p-!#7J&10g01HHS3ig01HhS3jg01ITg01J@S3k!sF%JiS3l!s1%KRS3mQ3mg01L1S3n!v|%oO2Q!sS$Q!sN$Q3mQ!sA$2!s6'nO2O3O3g01LP!vk$M<S3pQ3jO1O3S3qg01M\S3r!s8$g01N<S3s!s`$s!tF%NZS3tQ10O1f3!s;%Q!s62g01O8S3uQ10f!yv$vf3!sJ'O4O4O4f1!s`9!s65!sk$3O2S3w!sk3O4g01OVS3x!s;$g01P4S3yg01PXS3z!s;'QCS3{g01QbS3|Q3|g01RBS3}g01RbS3~Q!sQ&Q3{Q!sG$Q!sB$SFS40!sB;jS41!u_%TUS42!s1%U8S43!x8$^Q!$m`3!s%=<!s/4!s2%!#TH$44O1S45O1S46O1!s$GS47O2S48g01U[S49!t`$!$c8$=O1S4:!|h$4;!xr$V>S4<Q!sK&3Q!sC'=!vz$VeS4>O7g01WES4?!v'7f5O6O7Q1FQ3|O1Q3y!sK7Q!vg9Q!vb'WiS4@Q10Q4=Q4;O3Q!ta,4O2S4AO4Q4>!t5-!sv?Q48!sf$!s['O8O8g01XL!sY,}O2S4Bg01Xnf0f2!}_%Y`S4Cg01Z@S4DO2S4EQ1MQ!s9%`f!{/$Q4DO3dg01[LQ10Q2Qf1O3O4S4Fi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#K0$9i2:4__p!sP%:!#33-!#a3+47f2O2f1O2f3!#<<$1Qf!s2$S4Gf!#<O%!sK%!$h:1127!s+$8!s+$9!s+$:!#UP%!#Ke'29O2S4H!#]{$2KQ4Hp+02:fFfZO6i2;7__arith!uQ$;i2<7__sat13!s7$<i2=!s7&2!s7$=!s='>6cstr10!s6$>i2?5cstr9!s5$?i2@!s5$8!s5$@i2A!s5$7!s5$Ai2B!s5$6!s5$Bi2C!s5$5!s5$Ci2D!s5$4!s5$Di2E!s5$!t^%Ei2F!s5$!t\%Fi2G!s5$1!s5$Gi2H!s5$!td%Hi2I4cstr!s4$Ii2J6Hfk_z!sD%Ji2K!s6$c!s6%Ki2L!s6$e!s6%Li2M!s6$d!s6%Mi2N4Hlv!s4%Ni2O4Hb!sB&Oi2P2R!s2%P!wv%!#ON%g01[kS4IQ1;!$i@$p+02IO2S4J!s9$!#VQ,d!sA$p+02!wi$Gp+02Fp!#U=/!#TmT!#TJ+hp!#TO%2J!#VQ%fOHS4K!#VT%!tG7Ep!#Vm5f0p!#Vj~!#Vj8!#VQ%hOSO3i2Q2a0!|a$Q!#cD$\IS4!$q$$!$p{y!vh'2IQ1HO@Q1GQ1MQ1ZQ1HQ2dQ1Gf0O2O3S4M!t_%]V!tY3f1O4S4NQ1K!#@c$p+0!#VF$Y!#mt$2Kg01^gS4!}]$ZQ!#fQ%<!s%14!#8v-PO1S4QO2S4R!#X{$!#dk&R1g!~j$R!yu&4Kg01`;S4Sg01aES4!~v$!x_L!zv,JO!w|$!xj~!xj,OO!xl$!tK%Q1bO2S4U!xz&FQ1;O1S4V!y&$g01bOS4WQ1JO1O7O3p+01^Q!y$~!y$&ip+02K!y$+!xk$Q!xR2N!xR/NQ!xM$!wv1!wq&4I!#:3$Q10!~t0hp+02Mp+0!y=&p+02Jp!ww0!wGT!|h-!w3$if0!~q&jOHQ4SQ!y8%!tD7!yL8!$yo%0!y5%!#by~!#by'!y5%nQ!y&%mQ!xz%lQ!xu-i2S4filepB012Sg01ccS4XQ!$$0$kO1p+01`O2g01e3S4Y!s?,O1Q4X!${1]!w}'!w,/!$4A$!vl%J!w:$O@S4Zp+01gO2Q4YQ4Z!tF&U!sk+i!uR$O3S4[p+01_!sO&[O1g01f=Q3iQ1!$zs+!#u3/NO2S4\g01gNS4]!%2s$4^O2Q4\O4Q3pQ1hO1S4_O3S4`!vi$!v$$glS4aQ!s8&!s=%3g01i8!#d~%o!sL$jIS4b!s8'!s=%3g01kU!s:%!wi%m!t[,PO2S4cQ3m!s%|o!#Gi0dO!#G|3e!s95f!s95gfQg01leS4h!#hk%mQ1QQ4cQ2lQ4gO1S4iO2S4jO2!sF21^!w'&kO2S4lO2Q2r!#Cq&PQ10f0i2T1x!zK$T!s9%!#Ge$mPQ1Pf1f0O2O1i2U1y!sJ$U!sP%S4mp!#5o&m!#Xt$!y'%2Q4jQ4lQ2u!#E&,!s%+Q!t@$!t;'!s19Q!yM't!tW&nS4n!te+nQS4oQ1Q!th&4O2i2V1m!sc$Vi2W1!%%&$WQ4c!v=$tQ10Q4cO2Q4iQ4kg01o5S4p!#cN0lQ2l!t];!#gM'lf0O1O2!uv'qQ4gQ4k!t0'!v}$rO<S4sOBO<Q!#k%9lO2O2S4t!#k%9o!#M?$u!#k%$4v!#]]&Q4tO1S4w!#j|%4uO1S4x!#[4$4yO2S4z!#fi84tQ4w!tr'wO2Q4vQ4y!#fzJ4uQ4x!sd'x!#jV+!#jK'LO4Q4zQ!#eS$!#cM$!#al$!#`3$3EQ3DQ3GQ3HQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ!#\;99!vP%{!#ZQ-4{!#Vz$VQ3WQ3XQ3YQ3ZQ!#[<;@!vt%|!si0|!si%^Q3aQ3eQ3fQ3hQ3`!v&&!#Wb%Q!#WX%!#V6&vf1!#V++S4}Q!#U|%!#QYVQ42!s+$AQ!#U6J9!~w3!~}'~O2S50!#RA/!$&c%2S51!#Qi%S52!#RIIA!sn$@Q10Q51!tl&!{G$53O3!#R_'Q4BQ4FpB212!#M&$!#M?$6!|/$7!s+$8!ys'PQ2Lf0Q4~!#P`$S54Q1Pf1Q1Qf2!t%$!#?\/!#PM%!#vv-fO2S55p+02Cf_O!#N3$;!s+$<!s+$=!s2->!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!u:%G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$OO4!%1o$!$/c&!#9U&4jO4Q2bQ3r!$,h$56Q56g01oZS57!sQ&1!%:Z'p+02QO2Q4iO2S58Q3ig020hS59g0225S5:Q4gf0O2Q3pQ59O1O3S5;O4i2X4junk!w-$X!#z2'!tZ'1p+01nQ58!tZ%!tR$Q!tM+2!tM0R!tM&Q5;O4!sv'!#Cs/np+02S!sR$!t~$p+02Pp!#Bd/!#B7T!#Al'!$7t$oQ2Q!#Ct$20!#Ct-!tE7Op+02Np!#D:0!#Ha%2QO2S5!t?$!#JiKp!#D>]O!t[$4!#Cx$23!#Cx$22!#Cx-!$I-,!#Dd$0!wF0S!wF&!wq85!sQ0U!wq8!s\56!s\0V!s\5!xM/!#FC$W!sP$!t3$p+02!wB$!w3,!vZU!#GO+!vF$3!xM,4!xM/!tE7!xa8Q!xB%!#IsKp!xV^!xB%8!xB&7!xB&6!xB2!w7/8!w70X!w7/!#>I925O2O2S5=!#>I828!#7d$>!#>I$5?!#>I'5=O1S5@!#>I%5>O1S5A!#>I$5BO2S5C!#>I85=Q5!#vf&5@O2Q5?Q5B!#>IJ5>Q5A!sd'A!#>I5UO4Q5C!#>I~2B!vP%D!#=^-5D!#>IOI!vt%E!si0EO1S5F!#>L:!#>I3uQ10!#:d$G!#>>'!#>#N4^O2S5HO3S5Ig023B!#<Z%4AQ!#<O,!#<M@!wn$!$Ca$Lf!sy'JQ1Qf!#=A$O3!#<8$!#<2-!y8$KO!#br$!#<'~!#<'E!u3+!tm,YO2S5L!uA$Q1QQ5L!u?&!#W%%!|n/ZO2S5M!sF$!zN$!}<';f0Q3iQ59Q!#;}$3!#;}-O4i2Y1z!v^$Yf1Q2LQ5M!vX&Nf0O!~+-:Q5N!so02!so1!ta6[O2S5O!ta+!#8>'<p+029f0!#6w%Yf7!tG$O!tG&Pf1O6!sT,;!#3R$5PO4g023i!sk'!vG0\O2!sd&Q!tc'Q4gf4!s3+3iQ1oQ4d!s/@pQ1o!uD$!s$$S5Rf1!~=$oQ4gO2O:!v+,<Q5Qg025?S5SQ59!t5+!s4$g025\Q5Rf4!vA0!vC';g026lS5!}v$]g028?S5UQ12Q45O1S5Vg028gS5WQ5V!#G$6<Q4PO1S5X!#Fm,5YO1S5Zg029JS5[Q5VQ5ZO2O3S5\!#A?$;!yu$;f0!#>R&!v\-!vW$]!v_&!s'$_!$</&!uv$;!sZ6]!w8&O2S5`O!$Mk$;Q5`Q5`O3eg02:=S5ag02:eS5b!ua';QS5c!uN$:Q5\O3S5dO3S5eg02<<S5f!sN$!u4$\O3O6!s|'eQ5`Q1;eO3g02=QS5g!#=@+!t\$_!u=$!sd$!x}$p+02!sD$Wp!#AM5p!#;lC!#;I+>p+02;!#=@+<OHS5h!#=@%!tE7[p+02Zp+02Yp!tT+!#=@%!#=fAp!tzX!#=h2!#=@$@!#=@%?!#=@%>!#=@&Q5WQ1?!#i%,!#{Z7!#N'7!s>-5Y!z</i!#N>35j!s95kQ5[Q1?Q5k!zX%lg02>fS5mQ5b!td$>Q2[!sJ$>Q1^Q!si$2O3!sA7i!sA'\O4S5n!uD$!|K$oQ4Sg02?RS5p!yQ$!s+?g02@?!#ho$5qQ2dQ1;!v`%2Q5qO4!s8,QO2S5r!s;2YO2S5s!sv'!sf-I!sf&S5t!sV/]O2S5u!tT1!s\-M!tD4UO2S5v!sQ6E!sQ&O4S5w!sX/_O2S5x!ue7!sd-O!tm+y!s;,WO2S5z!sT6G!sT+{!t8/[O2S5|!t2<K!uC4SO2!sN6C!u@-}O4O4Q4V!wz=!s_-P!t/4XO2S5~!sQ6H!t2+!s:,\O2S60!t+<L!t+4TO2S61!sQ6D!t++O4S62!s?%Q5_!ue,!t2:N!vw'63!s['<O2S64!sR6F!sR+5!tc/ZO2S66!t0<J!s\+7!s;,RO2S68!sT6B!sT+9!$1l&S6:p+02@!#r8&!#:&61aO1S6;O1S6<O1S6=!~P+2S6>p!#406O7Q2tQ1AQ1@O1S6?!tR$@Q5lO2S6@!#9B$6?g02@lS6AQ1JQ4UO2Q6@O3dQ2tQ4Cg02AnS6BO2S6C!$+l&2BNS6DQ5lO1Q6B!sR&1AQ1eg02CNS6EQ10O2S6FO1S6GQ2dQ6FQ1YQ!s?$Q5nQ5oO4O2S6H!tR&Gg02D:S6I!s{&HO3dg02DkS6!#~Q$;g02F=S6Kg02GES6LQ4S!z}=!s+$69Q68!ys%66Q67!x>/^O2S6M!sO'3!s?,VO2S6NQ65!{+1`O2S6OQ62O4S6P!|IB!#4n&5sQ5tO4Q5uQ5wO4S6Q!sw%f!v:$R!s]1yQ64Q!~X$5|Q5}O4S6SO4O4p+02AQ!xN%@!xN&?!#Or,2i2Z1tpB012ZQ5aQ!#>@$^Q5dO3Q5_f0O5Q!#=[$5hQ!y|'!yE:!#:O9!#:F4!#|m-3Q!%rG&!s$=S6T!#:0%6TO2O3S6Ug02HLS6Vg02I8S6W!#9r5!s~$!#:5+1^Q14O1!sF-4!sF,!#CG$46O1S6XQ!#Bv$6X!t:%YO4S6ZQ5oQ4SQ!|w;<Q!|_1[!v@'g02IdS6\!vH%2`Q2LQ5^Q2lQ4fO1S6]O2S6^O1g02JhS6_p+02_O1O3S6`!wn,S6aQ2tQ!}9+6UO2S6b!}9'Q!}4%6>O2Q6bO3dQ!||'Q6DQ6U!|w/!|_5!uS$!|_%c!|_'Q6I!s^&c!|Z%L0S6d!~A$!tb%!uF$g02MJS6eQ1:Q5_Q!#D`'6YO3O3S6fQ4dg02MoS6gQ4d!#Ek+_O2S6hO2Q6`Q1DQ6K!~[%NlS6iQ1DO2S6j!to$iQ1Dg02OUS6k!|~'!|O-!{z'!#Fv+6h!#GE$6lO2O2Q!{l0!tv$6>!sS&5oO2S6mO3!|&'O5f0O4!#p4&Q6KQ6LQ6aO2S6ng02P>S6o!#Ju%>Q5^!#M{,dg02QXS6pQ1BQ4df6O3O2!sF/Q!sA'g02R7S6q!sO,S6r!sT<Q!sO'Q6rO3S6s!sPGsO3O3O2S6t!#LB/!wW$uQ4fQ6tQ6f!wL$!#MM%A!#M&$2dQ59Q6t!vW$!#Me%dO2S6vg02RUS6wQ6f!z~$]Q4]Q1!|<$xO2S6yQ6^g02SlS6z!w]$f!wW,5^!|X$S6{O2S6|!s?&6yO2Q!sS5!y7$!#='$!}5$2Q6|g02TJS6}!yx$V!yr$g02U`S6~!t''O6g02W:S7!#[J$!x}&O1S71Q6{!u%&2LQ4!sU&2S72g02WWS73Q10Q72Q6{g02X3S74!uU$!sO$3O4O6!t&$XVS75Q5]Q6xQ4^Q4f!#\<%6xO2O5O5O<g02YfS76Q6nO1O;g02[7S77Q3r!v{%6uO2!s3+4rg02\DS78!sF,lf0Q2lg02]Of0O1O1S79Q4kO5g02^`!z6&@!#OA/`!#SS&7:f1f3!sQ$`4S7;!$@X&QQ7:!#_b%LQ7:!#`f$2]O2O2O1f!$A#'Q!s|0a!s|+<!sb,<!sb/S7=eQ7=g02a>S7>!tj&B!#54%!sr/b!sr+?Q6]O2O1S7@g02bXS7Ap+02cO1fgg02ceS7Bg02dAS7C!sw+7?f3Q4f!{R=!s/3f:!{R'O2S7Dg02eXS7EQ!t;+O1f5!{Z57D!{Z-7EQ7DO1O2O:O7Q2GQ1JQ!#7f$BQ!u3$fdS7F!sy/O3O2g02h1S7!%:h%2C!u}0c!u}+Hf4!uGQ;!uG/I!tD&dO1f6!u=6I!|A%vQ7BO;!#XS$!u1&C!wc&7H!wN&Q!u9+!$'_$3Q7Hg02iES7J!tr%!sD,3O4Q!{1-7Jf5!sG,e!uv%!{B-Q!{=-!u|/e!u|&f0Q!{A&Q!xb$jTS7K!}[$5!#_$$4k!}4$S7LeQ7LQ4h!zd,!sv/g!vt+M!uK$S7NO2S7O!sT,7M!#4&$7P!$+j5!$%[&PQ4m!sV$Q!~3&2QO2S7QQ7NQ7P!$+;82L!$+;D!sJ$Q!$+;&Q!$+6&Q4oQ2L!$+1+!sT$V!s+$WS7RQ7MQ7M!sZ&7MO2S7SQ6]Q6XQ!$+$M4qQ4fQ6X!#4U&XO2O<S7T!$'e'!~~+!t0$U!~E'M!#wr$7V!~H$S7W!#wA$!sG0k!~f-Xg02k^S7YQ7UQ7W!sO0!t]/kO1S7ZO2S7[!sb$g02lGS7\!s]$UQ2tp-0Q7UO2Q1M!s1%Q7UO3eO3!w}A7VQ7[!wi`!w8+7SQ4iQ7ZQ4sOBQ2]!s%$!x~%!v%$]!#fu&]Q2]O3eS7^O<O6f5O4Q7X!#p7:D!vF%_!#p79GO1O2S7`!#p7$7a!#p7'7_O1S7b!{Y$lQ7`O1S7c!#p7$7dO2S7e!#p787_Q7b!yT'bO2Q7aQ7d!#p7J7`Q7!$3>&7c!#p75dO4Q7e!#p7~2Q!vP%f!#oL-7f!#p7OX!vt%g!si0g!$/Z8!$UW%!#p72!#p,,!$/E9!$]}8!#p[A3Q!#3f'hQ4<Q5I!#p@'!$[S83O6S7iO7S7j!$/#H!s~%!#ql$5I!t@&!#L9%7k!$/#N!$Xj'!#32&5J!$/$%7l!#77-f1!#7+%m!#6k%n!$/75!$XR&!#7h/3>O2S7o!se&p!#3a+Q7ofF!$/P~!$/PLi2[3HB!$VE$[O4Q7OQ4I!#nF%1o!uJ,!#:7-iO2S7q!uM&r!#::%s!$<4'!$iS%!$=@$h!si9h!#:z't!sf&uQ2lQ4dO1S7vO2S7w!#4F%x!sg,7t!wH&yQ1^!#Hn$7zO2S7{!vt%!#6I@wQ7{!#6IcuQ7y!skdtQ7t!#44&tO2S7|!#;H%7TOBQ7vQ7z!#;SRdQ7z!sy'z!#;S$}!#85'7]!#;\%!#;Y$u!#7+%QQ7yO2S7~!#>yF7QQ7u!wK&!sI-6XO1S80O2!v3i!v$%80!v$$O<f0O4Q7~!#=h0rO2S8!#5P$LQ7r!#=h$8!z4%S8!%E{%!sG0!#=h,84Q7YQ81Q83!sJ07ZO2S85!}T&\!sH$1!#=N%81!#=N'!s=$!#=NE82Q85!v1drQ7r!xC'rO2!#=V4!#=9%7O4Q8!$-J;F!uo%6Q1tQ5E!#<x$87!#<x'86O1S88Q2LQ5F!#<p$89O2S8!%%M8Q86Q8!%%B&88O2Q87Q89!$-%KE!t4$!$-%$F!#<p5fO4Q8:!#<p~2S!v/%;!#<,-8;!#<pOZO1O2S8<!si0<!#<p~!#<p+7i!$CiBg02lmS8=g02mTS8>Q!#=1+[O2S8?Q1:O3S8@!#;u&7S8A!$DnI2!zL$k!sv&7zO2S8B!$Et$!sv,!#<mPf1!%<7$!}Y'C!}M'n!t-$!${r2!#<_0!$'m+3@O2S8DO2Q8Dfs!#<L~!#<LL!s+$[i2\4dHa!#<S$\O4Q7xe!yl$BQ!#d?$iO1O2g02n7S8E!s7'6!u}'u!}3$!sU$!#R3'!#{/$2!#<]'S8FeQ8FQ!#[6$2LQ7qQ!#[W%!vt$Q7sQ74Q7q!s9&3O4Q7!$&i$0Q7s!sX&6xO2O3O1Q1F!$ZK$8GQ1A!s1&Hg02oFS8IQ!#=b1kO2S8J!#R9$6!tZ$K!u$6lO1O1S8LO2O1S8MQ8Jg030ZS8NQ2dQ!#\Z%S8O!s4&2QO2!tU$0!t]&0O1Q8GO5S8Pf3f2g031eS8Q!u9&8KQ2LQ8J!sl&R!&C7%!$47&8KQ8MO2S8S!sM&2QO2O3S8TQ1KQ3c!s+&3cO2S8UO2S8VO2f1Q8QQ8TQ8VQ6z!sp,!zS%LQ8R!{f&W!s{'LQ6x!#<n$2S8XQ7!#8E/f!|=%!{c$ZS8Y!tc$Rf1O6!w|&8XQ8WQ74!u=%Q7z!#`/$Q8QQ3cQ8UQ7B!s2&3cQ7BQ7BO4O4S8Z!%$g$32@S8[Q8J!t#$SQ8PO4eO7g033JS8\!uz%!sE$P!$@G%!#Bw6lO2S8!$0Q%8!yT%S8_!x>6m!x>%`!x>%aO2S8b!#<,$!s~+8!#bm$Q8a!zd+c!#;~Ab!sa,80O2S8d!sK/8aO1S8e!#?Td8_Q8d!skd^Q8^!#;P&!{c%!#@I&Q8aQ8e!sB'eO!%ZJ&!s=$O3e!#=X/f3O4Q8c!#C$+!wY2mO2S8f!wY&g!wY&h!#CK'2LQ8g!#fv&8i!#CSI8h!s_&!#CCf8gQ8g!ud'g!v$0O<f5O4Q8i!#CK/!uU/n!#J%&8jO2S8k!yV&8j!#C`%l!yQ&m!#C`%!sG/!#C`-nQ7YQ8kQ8m!sJ0!#C`$o!#C`+kQ8k!#C`&k!#C`+kQ8k!#C`FlQ8o!vNdjQ8j!vN'j!#C`=<O4Q8n!#C`:K!uo%p!#Ys9N!#@3$q!#Cy%r!#Cy+pO1S8s!y~$lQ8qO1S8t!#D%%!sQ$v!#D%9pQ8s!u,'sO2Q8rQ8u!#D%J8qQ8!#Le&8t!#D%5kO4Q8v!#D%fF!#4[13<!#zV%8w!#C8/w!#C8$!#DX;Y!w#%x!s[0x!#DXO`!tF%y!si0y!#DXYg034X!#ZLk5I!#ZA1!#D#D5IQ53!$bj%!%5E'7Q7i!$LBB!s+$!#Cy%g035<S8z!~m&5JQ5J!#9,'5J!~4$f0O!%3h%!#Cz0g035VS8{!#C|+FO2S8|O!%0k$!#Cu5i2]!%2U$!$M2$]!s+$!#D,~!#D,3!s+$\i2^4dHl!#D3$^Q!uu+8^!#93$!#4_%^!#5'$8!#C<$8{O2S8}eQ8}eg0363!$v~28^Q8]O4Q4_O3S8~!sf&3eg037@Q!s7,S90eQ90g038IS91!sm4gQ8f!sm'92p!$CA&MQ8h!#>1+!%Cw$93Q8fQ8Pf1fNg039[S94Q92Q8g!#o?$Q7zf0Q4EO7O:Q4aQ!su&!#q_%MQ2`Q8hO1Q93!%DD$3:jS95!#s^%N!s'$!#r'%8j!#vS&96!tT,o!tT%7fNO6Q!$xb&2N!t-&NQ96Q97!t%&<<S9!$y>%!$El$L!yz$K!#9g$99Q2LQ99!#<A$9:!#36+!#z?$9;Q5KQ8Pf3fCO:!$O0$!t5&OQ2`Q9:O1Q9;!$&@$LQ99O4!sE&P!#xz430!#;-%!#tO23!$/{$3Q1DQ!$J--Mp+032!sG$!se$!ur$p+02kp+02jp+02ap+02`p!$I7M!$Hn+!%+Y$Q!$J-'OOH!$8@A!$7$'61!$?;1dO2S9<!s;2lO2S9=!s\-0!$=,$9>!sL-30O2S9?!t04O!ss2hO2S9@!$8S,~!$BM&9A!su/2O2S9B!u,9!ss+b!$>`&9C!s;,jO2S9D!tQ-6!sJ&E!tV/nO2S9F!t}4M!t}2fO2S9G!sG-N!t}+H!$DLNc!tx+I!s;,kO2S9J!v&-|!t'&!sI,oO2S9K!s}35x!tu2gO2S9L!sG-z!sp&O4S9MQ!$3A1!{0+1O2S9N!|R&OO2S9P!$DTCa!u@+QQ!$DI-5s!s=&R!tg/mO2S9S!u64u!sR&T!sP,eO2S9U!sJ-v!sJ&V!$D''9Wp+02SQ!$9k$RQ4Vf0!$=&S!'0p4<!$w[%S9!$Wg,!s$9S9Y!$=7%9YO2O3S9ZQ6VQ!$=,7!st$!$=,+7z!sA&7z!$<{,2N!$<s%2N!sv%[O4S9\!$<s%!ug'!$Fl5<Q6<O1S9]!tk+2S9^!v6'Q6\f0!#4i%9OQ2lQ4eO1S9_O2S9`O1!#WU%kO1O3S9a!$<n,9bQ!$<n-9ZO2S9!$;t&!$<n'[O2Q9c!$<n29Z!$<n@!uN$O4O2S9dO!$<n,!s^$9d!su$!$<i-f0!$:i%9P!$<a+9[O3O3S9eQ4dQ!$<\$8JO2Q9a!$<O%!$<?,Q!$<:'!s+;9VQ9U!|[%9SQ9T!#41-!vq$f!sO'Q!zi,iO2S9gQ9R!}b033O2S9hQ9M!~uD!#6a%S9iQ9=Q9>O4Q9?Q!#5W+!}a62!#Ms&9jO2!}[29CQ64Q9EO4Q9FQ!#4G$!$>J$T!$>J&[Q!$>?&S!$>?:9bO2S9kQ6oQ1Jf0Q9Of<Q4e!$1yCfI!$1n'9lQ9e!yo$f!%hR$!$1l/9!$@8%vQ6wQ9e!zZ$NQ4]!&E7$9mO2S9nQ9`!$;u%9e!u},9O!|/$S9oO2S9p!s?&9n!$<J'!sS/!vR$Q9PO!&/i$O2Q9pQ6}!y\$V!yV$Q6~!sy'O6!#Z|&;Q71Q9o!te&!#_Z$!sf%S9q!#Zx%9qQ9oQ74!u/$!sE$!$<%%Q75Q9NQ9mQ4^Q4!#V/&9m!$;|&Q76Q9kO1O;f@!#SD+9O!#D^'9O!$9o/9reQ9rQ7>Q1Jf1!~$'jQ9_!#A}$s!#_s+f?Q7BQ7C!sP%9jf=!w|HJ!w|,tQ!$90'lO1O1f>!x'6!$Ad-7EQ9tO!$902f1Q9sQ8LO3O2Q7GQ1Jf2!{&03!{&+uf>!tsHK!ts,v!#]E+f?!tn6vO!$8a6f2!vZ'u!vZ&Q8`O3Q9uQ7J!tS%!#^D+!$8M4?!sG,n!$8MJ35!$8M6Q!$8H$!sK+6!#Ds&4k!y]$S9weQ9w!$8R:37!vZ+x!u?$S9yO2S9z!sT,9x!|2&{O2!#\&I9yQ9!#|9c9x!tI$!{W%xO2S9|Q9_Q2N!#{AReQ2N!sn&!}-$<S9}!$7n3!t0%~!|D'x!#\J$:!$4k%:1!#\J$!sG0!#\J,:2Q7YQ9~Q:1!sJ07ZO2S:3!#\J'9~Q9~!#\J%9~!#\J'!s=$!#\JE:0Q:3!vvi9|!#\B;5O4Q:2!#\B:T!ug%4!#\B9WO1O2S:5!#\B$:6!#\B':4O1S:7!z>$lQ:5O1S:8!#\B$:9O2S:!#yE9:4Q:!$_,$0Q:7O2Q:6Q:!#yEK:5Q:!#z'&:8!#\B424O4Q:!#yE~02a!vP%!#yE/:!#yEPh!vt%!#yE/:<O1S:=!#yHo!$5{_2NO2S:>O3S:?!#x7V!$5l-7m!su&@!$5bK!sU$A!#4{$:B!$5b,:A!$5b~!$5bN!s+$[O4Q9z!$5[C3!{{$C!uF&D!#7C$:E!$5[N38!#8'&:F!sf&GQ7vO2S:H!#5-%I!s_,:F!w9&J!#td$:K!v]%!#4@@HQ:K!#4@b:GQ:J!skdF!u8$!~H%FO2S:L!#8}%9}!$5K'!$4b;:G!#p=':JO2S:M!#;1I:G!vZ&!t_/NO1S:N!#pEd!uJ%!u?%:!u?%!$4b%:M!#:\/:DO2S:!$Nw$LQ:D!#:\%P!xT&Q!#:\$!sG0!#:\-RQ7YQ:OQ:Q!sJ0!#:\$S!#:\':OQ:O!#:\%:O!#:\'!s=$!#:\FPQ:S!v1dDQ:D!xU'D!$4bA:R!#:d:V!uo%T!#:d9Y!#6n$U!#:d%V!#:d+TO1S:WQ!#:d%UO1S:X!#:d%YO2S:Z!#:d9TQ:W!u,'WO2Q:VQ:Y!#:dKUQ:!$QA&:X!#:d56O4Q:Z!#:d~2!&B~$:[!#9y/[O1S:\!#:gMj!vw%]!sl0]O!$5-p!$3rP:?Q!$3g`!$3V':@!$3VPPO2S:^O2Q:!'7l$!#:C~!#:CR!s+$\O4Q:I!$3Q/3!$2q$8E!s2'!$3L&:GQ!$+23!sG$!$3L/:_eQ:_!$3L+:CQ!#Rp$9_O2O2Q:EQ74Q:C!s9&!$3L/:E!sX&9m!$3L%8GQ8HQ!$3733;O2S:`!#Lv$!#;>$a!tk65!tk'S:bQ:`Q!$3/'9mO2S:cQ8O!$3#8:df3f2Q!$2z':a!tg$`!s_&e!$2z1:aQ:bO2S:f!sM&!$5\$S:gQ!$2d+!s3$!$2d+:a!$2d':e!#<~%h!se&2LQ9m!$2d&:i!$2d+8Y!t:$e!$2Q,:iQ:h!vq$`!s[&!$2Q%ZO4O4Q8[Q:`!s[$fQ:dO4eO7Q8\!u$%!s@$dO4Q!#rl4!w2/<O2S:j!#?M%kQ:j!#s+&:lp+02\f;!u,$k!wO&m!wF,!'m}$:nQ:jQ:df0f>Q94Q:lQ:k!#Qt$Q7zf?!#s/,!sx&Q6!s{$`Q:mO1Q:nO3O3Q!#s#']f<!#pj5=!#Ru&!#X7%:o!tV,!&A[$:pf>!#s6-]Q6\f<Q:oQ:p!t0%8Q1Jf=p+02[Q7pQ2LQ7p!uL&q!st,8!st%rQ7oQ:df2f>!#rx,f=!u-$qO1Q:r!#^v$[Q7pO4Q6\f>!u-6?O2S:s!u1/!t8,!%``$!#ru3\p+03!sG$@!sh$p+03>p+03!#E+$p!#s1/np+02mp+02!vz$!#s@+ip+02hp+02gp!#sE/`!v;%!#ru'^!#ruC9IQ9h!#mo0!}X%t!#c@,J!#c@$:u!sL/!ut$v!#cl3K!ss27O2S:w!sG-L!#p[&:x!sN/AO2S:y!#di9f!tO&z!sV,9O2S:{!sJ-g!sJ&|!s|/=O2S:}!sv4S!ts25O2S:!%6t,!#gE%O4S;0!#rPE9B!tJ%;1!sy,:O2S;!%8{,9D!sy&!sI,>O2S;3!ss4F!tk26O2S;!#q',9G!sp&O4S;5!#gc28D!~M%;!s]$7!#r9:9?!u%&8!#r//9@!s=&9!tP/<O2S;:!si4=!sR&;!sP,4O2S;<Q9i!#qv';!}K$bQ!#nf$a!#qvX!'{P-!sG5<!%Al$;>O1S;?!~A$;@!s,%AO1!s$AS;B!#r;%;BO2O3S;C!#r;;!st$!%0B/!tA%D!sI&;D!#rC,!#rY$!s/$!s~%EO4S;F!#rC%!v4'!%084!#r;/;G!vS'!#r;-;6!#P7$;H!#r3&3!%ge$;I!#r3,;J!#r3/;CO2S;K!#r319^O2Q;K!#r32;C!#r3@!u>$O!x[$L!#r3-!s^$;L!#r3<;7!#r3+;EO3O3S;M!#r3+:CO2Q;I!#r3WiQ;!$$S%;:Q;;!z~/@O2S;N!sO&;8!s?,8O2S;OQ;9!}O1BO2S;PQ;5!~XE!#6:$S;QQ:tQ:uO4Q:vQ!#50+!#r35A!#UN&;R!#r33:zQ64Q:|O4Q:}Q!#4&$!#r3$c!#ul&^!#r3'b!#r3:;JO2S;S!#r3';6f;Q4d!#k@:fX!#k5%;TQ;M!yd$f<!#k34;T!#r$,;M!#3r&]!%8g$;UO2S;VQ;H!#qS%;M!ur,;6!#A\$;WO2S;X!s?&;V!#r$'!sS/!#r$$;7O2!#A}%Q;XQ6}!yQ$V!yK$Q6~!sy'!#r$1;!$NK$DQ!#F6$!tC%YO2S;Z!#BR%;ZQ;!$M}$D!sH&!#r',8DQ;UQ4^Q4!%BT$0Q;U!#r'-;SO1O;fO!#U2+;!#dr&!u[$!#r'-;[eQ;[!#r'1;R!}p$O1S;\!#>g%:O1f>!#r'-;Rf<!wt?Y!wt']!#qx'3:O1O1!#v}6;]!#qx0;]!#qx6;\!#@G+!sq$!#r+;B!z{+^f=!tt?Z!tt'_!s~&;!#si8;_!#qy@;^!vP&!tp,;!tp%!sA$J!tT%!s?,!#r,4>!sG,<!#r,KD!#r,FE!#r,,7zO3S;`eQ;`!#r,28|!vQ&a!#7]%bO2S;!&Zj'LQ;!#Jn$S;d!#q{K;bQ;!$Qyc;aQ;a!{O'aO2S;e!#_q,!#q:1!sG%f!{S'a!#]\$;g!#PI$;h!#]\$!sG0!#]\,;iQ7YQ;fQ;h!sJ07ZO2S;j!#]\';fQ;f!#]\%;f!#]\'!s=$!#]\E;gQ;j!v5i;e!#q:?;!$R1$rQ:[!#]=9!&uk$;k!#]=$;l!#3/$:\!y+$lQ;kO1S;m!#]5$;nO2S;o!#]59[!s\$!#\O$\O2Q;lQ;n!#]5J;kQ;!&7-%Q;m!#]55CO4Q;o!#]5~3!&fu$;p!#\G-;p!#psN3!&ev$;q!si0qO1S;r!#ps~!#psJ8BO3S;s!#phe!~h%t!#phK!}4$u!#3h%v!#ph,;u!#ph~!#phW;c!#phDHO2S;w!uF&x!#60%y!#phOG!#:C'z!sf&{!s-&|!#4\%}!s_,;z!w9&~!s-%<0!#phE;|Q<0!#3nc{Q;~!skdzQ;!$~:&;!u6$1!#p]-!#phA;{!#ph';~O2S<!#9vK{!vZ&!sI-7zO1S<3!#phd!uJ%!u?%<3!#:'%f0O4Q<2!#:20xO2S<4!x;&;!$+F%<!$}_$S<6!#:2$!sG0!#:2,<7Q7YQ<4Q<6!sJ07ZO2S<8!#:2'<4Q<4!#:2%<4!#:2'!s=$!#:2E<5Q<8!v1dxQ;!$0>&;x!#phA<7!#ph:e!uo%9Q1tQ:<!#:8$<!%Ls&lQ<9O1S<!#aJ$=!#:8$<<O2S<=!#:88<9Q<;!td&<;O2Q<:Q<<!#pGK<!t4$!#:v$=!#:85EO4Q<=!#:8~32!v/%>!#9M-<>O1S<?!#:;M9O1O2S<@!sl0@!#pG~!#pGC;s!#pGj;tQ!#pGO_O2S<AO2Q<Ap+01S!#pG~!#pG[;}!#pG0@!#pG,@!#pG,;{!#nZ5!#\J$<B!#pJ-<CeQ<C!#pJ+;wQ!#Q:%!$?J$;yQ74Q;w!s9&!#pJ/;y!sX&;U!#pJAJO2S<!#`o$!#:p$<E!tn6C!#\+$O1S<FQ<D!#pJ+;UO2S<GQ:c!#pJ8<H!#pJ0<EQ2LQ<D!s_&I!#pJ1<EQ<FO2S<J!sM&!#rZ$S<K!#pJ,!s3$!#pJ+<E!yd&LQ<I!#<`%L!se&2LQ;U!#UK%S<M!#pJ/<EQ<I!#pJ,<MQ<LQ74!tl%Q!#pJ5<D!s[$JQ<H!#pJ'!u$$!s@$H!#pJCKO2S<!$X6%<OQ<N!#pJ&<Pp+02k!#pJ$<O!wO&Q!wF,D!y6%RQ<NQ<H!#pJ&<PQ<O!#P9$Q7zfN!#pJ,!sx&!#pJ'<QO1Q<R!#pJ0l!#pJ7L!#Q:&!#VV%<S!tV,E!tV%T!#pJ0l!#pJ$<SQ<T!#pJ2j!t&0MO2S<U!ux&V!ud$V!ud&W!t4,F!t4%XQ<UQ<H!#pb7<WO1Q<X!#]M$jQ<V!#pb0:B!#U:3G!#U:%!#pM1kp+03Pp+03Op+03N!tt$p+03Ip+03Hp!#pa/=p+03<p+03!#kW$p!#pp&8p+037p+036p!#pu/o!v>%!#pM'm!#pMC;1Q;P!#kv1!}[$Y!#aZ+;!$^:%<Z!sL/NO2S<[!#b-2;3!ss2!|n$\!sG-4!#nX&<]!sN/PO2S<^!#c'8;!$b^$S<_!sV,HO2S<`!sJ-!$eJ$S<a!s|/LO2S<b!sv4:!ts2DO2S<c!sG-<!ts+d!#pME:y!sv2IO2S<e!sG-{!sv&!sI,!zZ$f!sp4}!sp2EO2S<g!sG-!$g`&O4S<h!#ez;OO2S<i!{`&jO2S<k!#pW::!$bQ%<l!#pW/:w!s=&m!t]/KO2S<n!si4t!sR&o!sP,CO2S<pQ;Q!#pW'<qp+031Q;Gp+030!$cO[!#pW6!#p=$O1S<rO1!s$AS<s!#p?%<s!#8<$t!#p?;!st$!#p?0?O1S<u!sI&<u!$c\-Q!$c\&!%6\$<vO4S<w!#p?%!ut'!$c\5!$c_$;O1S<xO1S<y!t{+2S<z!vK'!#pO-<jQ2l!'9^%S<{!#pT'?O1O3S<|!#pT,<}!#pT/<tO2S<~!#pT1;GO2Q<~!#pT2<t!#pT@!uS$O4O2S=0!#pT-!s^$=0!#pT<<k!#pT+<vO3S=1O3S=2!#pW,sO2Q<|!#pWV;QQ<p!|U%<nQ<o!z~/OO2S=!#zP&<l!s?,GO2S=4Q<m!}\1QO2S=5Q<h!~bD!#6D%S=6Q<YQ<ZO4Q<[Q!#5:+!}[,:^!}N%=7!#pM3<_Q64Q<aO4Q<bQ!#4&$O4p+032!#t-&G!#pM&31!#pM:<}O2S=8!#pM'<jf;Q3n!#ia1fgO3O2S=9Q=2!yR$!#pB6=9!#pB,=2Q<jQ<{!#oZ%=2!uJ,<j!%^6$=:O2S=;Q<k!sK6!#p#$<kO2!|1%2Q=;Q6}!x|$V!xv$Q6~!sq'!#p#1=!t5%iQ!$c%%!%a~$=<!#B+%=<Q=:Q74Q<i!sE&!#o|,!s:%4^Q3!'X8&4^!#o|-=8O1O;f^!#TF+<j!#o|'<j!#o|/==eQ==!#o|1=7!}E,O1S=>!#H6+!#p%0=7f<!wP6h!wP%?!#ov+@O!#ov9=?!#ov0=?!#ov6=>Q<B!#oj;Q!#\M&=@f=!t]6i!t]%A!tZ&A!#o_8=A!#o_@=@!v3/!#AP+!$$`$3Q=@!#od$3n!s?-!#od6!sG+B!#odKS!#odFT!$bk-QO3S=BeQ=B!$bk;U!vU+C!#6|,=DO2S=E!sY,=C!{q&F!#osK=DQ=F!#YXb=C!tI$!{F$=CO2S=G!tu'Q2Q!$buQ3n!ti%O<S=H!#pY3!t,%!$TL&=C!#]M$=J!#PX$=K!#]M$!sG0!#]M,=LQ7YQ=IQ=!sJ17ZO2S=M!#]M'=IQ=I!#]M%=I!#]M'!s=$!#]ME=JQ=M!vsi=G!#pY?=L!#]E%<>!#pY835!yA%N!#]G$=!$og%<?!yy$lQ=NO1S=P!#]G$=!yS$R!#]G9>!s\$!#]G$?O2Q=OQ=Q!#]GJ=NQ=P!y9'P!#]G5RO4Q=R!#]G~3?O2S=SO2S=T!#\\-=TO1S=U!#]JMF!vr%V!sl0V!#]Jq!#p\Y7hO3S=W!$bFf!x|$X!#p\KlO2S=Y!#4V%Z!#p\,=Y!#p\~!#p\W=E!#p\DWO2S=[!uF&\!#6v-]!#paOV!#7c'^!sk/_!#Ue$=`!#4i%a!sd,=!#?L$S=b!#[+$=c!#pfE=`Q=c!#3{c_Q=b!skd^!u8$!~J%!uo$d!#8]-=H!#pkD=_!#pk'=bO2S=e!#:nJ_!v_&!td/QO1S=f!#pkd!uO%!uD-=f!uD$!#pp%=e!#:I0\O2S=g!xE&=\!#:I%h!x^&i!#:I%!sG/!#:I-jQ7YQ=gQ=i!sJ0!#:I$k!#:I+gQ=g!#:I&g!#:I+gQ=g!#:IFhQ=k!v6d\Q=!$&D&=\!#ppA=j!#pp934!uo%lQ1tQ;!%SC%=m!#pp'=lO1S=nQ2LQ;r!#:O%!s'$p!#:O8=lQ=!#HD&=nO2Q=mQ=o!$+&Kq!t4$!#s<$r!#:O5TO4Q=p!#:O~3A!v/%!$'?/=qO!$+&NH!#3s$r!si0rO!#pm~!#pmB=W!#pmj=X!#pmPnO2S=sO2Q=sp+01b!#pm~!#pm[=a!#pm0!,7w$!#pm$F!#pm,=!%gB,<X!#p^-=teQ=t!#p^+=[Q!#Qq%!#M''2Q=]Q74Q=[!s>/!#ph/=]Q=\!#p`?YO2S=!$/e%=v!#:z-wQ!#ph4I!#\E$O1S=xQ=u!#ph+4^O2Q<G!#pe8=y!#pe0=wQ=v!#pZ1=wQ=xO2S=z!s4$u!#rj%S={!#pZ,!s3$!#pZ+=w!#pZ'=v!#<T%|!se'!uO$}!#pR/!tF$!#pR,=}Q=|!v`$u!$FJ-!#pR,=u!s[$zQ=y!#pR'!tx$!s@$y!#pRCZO2S=~!v|%>0Q=~!#pR&>1p+03:!#pR$>0!w>->2!w5,JO1O1S>3Q=~Q=y!#pW&>1Q>0!#Q+$Q7zf]!#pW,!s}&!#pW'>2O1Q>3!#pW/3;!#pW7[!#R,&!#W1->4!t[,K!t[%5!#p\/3;!#p\$>4Q>5!#p\139!t/0\O2S>6!v&&7!un$!#XF,S>8!t9,L!t9%9Q>6Q=y!#pa7>8O1Q>9!#]a$9Q>7!#pa0;!{1-!#V<-M!#V<%1D!&|s$Q5TQ5<Q5U!#\1%2S>:O!&{n/5<!&{K&S>;Q!'fV,!v_$QQ>:!}A$>!$+6$!&l,$!sc%!t#$<O3!%A\35<O2S><!sa'6~!sn+6!&dT$Q5<Q=1O3S>=Q5f!sn$!#]w$!&{R'>=Q5<!&{R$!#s#-!#rH$`p+03_p+03^p+03]p+03Yp+03!sI$!#s@1Lp+03Kp+03!x>$!#sO+Gp+03Fp!#sT/?p+03<Q!#s#&3=!#s#C=6!#d<+RO2S>>!#n`1ZO2S>!%Wi'qQ<Y!#d7$>@!sL/!yK$A!#dc2<[!sR&B!sP,VO2S>C!sJ-\!#qB&>D!sx/`O2S>E!#ec8<^!s~&F!sV,XO2S>!%W;,<`!sJ&HO4S>!%V_+!{N%J!sy4b!sU&K!sP,TO2S>!%V?,<c!sJ&MO4S>N!u'%O!#g_A=5!s[&P!t#,YO2S>Q!t#-e!sJ&RO4S>S!sO,]O2S>T!tz4!$gU%>U!sP,UO2S>V!sJ-g!vu+WO4S>X!#hu2<!%3t$O2O2S>Y!u2:!#x<$S>Z!#sB/=!#x2$S>[!ww/[O2S>\!tz4n!sR&]!sP,SO2S>^!sJ-!#l=$S>_!u#%`!#j4&AQ!#p-$@Q4Vf1!'%QM!s8;=O1S>!,a;1O1S>b!s95c!#sL%>cO2O3S>dQ!'%8-!%W_'1^Q!sd$!#sL/>aO1S>e!sI&>e!sD$<vO4S>f!#s6%!us%!yT;>PQ64Q>RO4Q>TQ>WO4Q>YQ!v7/!$e/4!#s^/>g!vV5!&ww$!#s1'>dO2S>h!#s11<zO2Q>h!#s12>d!#s1@!uN$O4O2S>i!#s1-!s^$>i!su$!&w3%!#o+%!&w%C>_Q>!~F%Q>\Q>!$#4/_O2S>j!sO'Z!s?,WO2S>kQ>[O4S>l!sY/aO2S>mQ>XO4S>n!}kB!#5\%S>oQ6RQ>@O4Q>AQ!#4O+!#}%5!&ee'>p!|b%q!uD1F!x@$HO4Q>JQ>NO4S>r!x='BQ!wv%AQ4Vf!'MW-!&/v%!#9E$f0O5!#;\'g03=LS>s!#;a%!'9=/!&v`,!'95/>tO1S>u!#ze%>u!{?%vO2S>wO!'9354]!su$!+/_$>xO2S>y!#<[+z!#<[6w!#<[$!$I$$;Q>y!#<['>yQ>y!#<[/><!sV'!#<P%w!#<P,>s!#y9+>vO3O3S>{Q5f!s?$V!s9%!#<['{Q>y!#<[5<!xf$p!#<`4Zp!#<`&!$0z6!#<`@!$16+@p+03=!#<[+>!#<['!yv;>o!xs$!ye-S>|Q>qQ!xyC!#5IE<!#5I9!s%->t!x{/}O!#5J3~!s94?0!#5]%?!'|>$?1!#5]/!#5:'1^Q!sd$!'7o,Q!sA-}!sA&>vO4S?2!#5Z0!vK-!v+%!|F2!}$%>yO2S?3!|Q0!vS,!$&U5<Q<xO1S?!'}9'S?5O2S?6!v}5!#5p1?1O2S?7!#5p1>gO2Q?7!#5p2?1!#5p@!ud$O4O2S?8!#5p-!s^$?8!#5pWMQ>!%#L$!v#$KO4Q>EQ>I!#5E-bO2S?9!z<3>?!z<$S?:!z?'!$%/C!#7&%S?;!zz$]O4Q>jQ!#6Z+!#5a5!&sJ'?<O!$%92>PQ6R!#:x/!x3'CQ!wa%BQ4Vf3!#5[6{Q>yf0O5g03>1!#Z_$!+Z}%!~I%@f2Q>pp+01C!#^=:!t_$S?!'Vy93?O!xi$!'Vy%?!'Vy+?=O1S?!'Vy&?>O1S?!'Vy%?BO2S?!'Vy9?=Q?!'Vy&?@O2Q??Q?!'VyK?>Q?!'Vy&?!'Vy52\O4Q?!'Vy~03I!vP%!'Vy/?!'VyO3P!vt%!'Vy/?EO!#^^7Q!#dL-3qQ!'nE6!+F$?4!+F$/4O2f4!+E}2!'nzf;Q!'n51!+2'%2S?F!#_V%Q!+Bd]!'Xg,1O3S?G!t8$;!t$3!si@!s[&!t~$?FQ5HO!'o%+!'o'H!s+$9i2_4__x!'Tu$_!wg01PQ2Lf3!'oE$2!|<%1Qf1f2O2f4!s6%4GQ2Lf4!#K4%!+A$E_f0p+03S!#3W'46O2Q2K!+A:,3RO2S?Hp!'jf&4O!+?a$!'Zz~!'ZzG;Q2^g03?A!|Q/=O2S?I!,fB&!s8&Q?<!uW%!&xY%1f7!#_'$2!$3o'!#6Q,bO2S?!&PT$S?!,4k%f!z+$LO2Q2YQ?LQ?J!}a%MO1S?NQ3cQ?Mf1g03@P!sx6!'#|'?O!su&!sc$P!su&P!+im%Q8zg03@jQ?PO1!s3%B?Q=SQ!sP$!s6$CN!uQ/?O2S?Q!sE$g03D_Q!s3&!s$%!#7>%=!%Qr93B!|Q%R!#7#%SO2S?TQ1PQ=U!#6z&RO1S?U!#6z%VO2S?W!#nZ9T!s\$!#nZ$UO2Q?SQ?V!#6zKRQ?!sd'?U!#6z5_O4Q?W!#6z~3LO2S?XO2S?Y!#6:/Y!#6}OS!vr%Z!si0Z!#6}B!#6z9w!#6=D!&BL]!'}H'?[!sVB1Q8=!&BD/!#6k_!'hu&:>!#7z$!#7j5!uK9!tvI!su+!#6yR!wU,!&D<&f1!}W$!'+p%!$?l%f1Q2N!+P}&!~H&f!$;%%3!sV%3f4!#6}Df0Q2!~l'HO!,50+49O2fF!+0u$!tz%!+#h~!+#hF3O1i2`4Hin'!vH$`Q?NeQ7BO4g03F7!#lb2?KQ?J!#lJ%Q?LO2e!#E+%!#R+$2f4O:!+=>,3<f2O3g03GEp!#PQ&_p!#O^/?p!%Ko&=Q1If3p+01Ef6f5f@f0f!&n,0?IO2S?\!#5I9!+0r$?]!#5I%^!#EJ+\O1S?_!#5N&]O1S?`!#5N%aO2S?b!#EJ9\Q?_!#4h&_O2Q?^Q?a!#5NK]Q?`!sd'`!#5N5]O4Q?b!#5N~3JO2S?cO2S?d!#4c/d!#5NOQ!vw%e!si0e!#5N?!#},2!+4VD!+2yK!#3i&!&P0&!#5B'!~nIS?f!tr&54!~S+4k!#BU$!~-5S?g!'uW,47O2p+03Tp+021!#}$~!#}$M!,Wi&KOBg03HdS?h!|{I!+HH$!#oW%f3O<f0Q!sb%bp!#[2&!sX,!sg$B!sv$!sb,!t%%f4O<!-EI'!sM+Af5!sO$NQ1:Q?O!vX%!td$@O7!sU$!,{1%!sW+!s'+Cf5p+03cg03J>S?i!+5=%GQ1Jf5!#7B%!#3k+?f5!#|S$2H!sG$!t1$Q?O!,>6%!-58:!tX%!-8_C!tm$O1Q=S!-0m9!sG'?Q!sG%?T!#~/%3rQ1pO1S?jQ?Q!sE+!#~H%J!#Co0kQ?k!sF$g03KTS?l!+Mt&4addrQ=SQ=S!w=%O6Q1Of5O1!#D9&!s$1!+0e-!wz%!u8$d!vn$p!xJ'!#v-+!tQ$Sp+03Rp+03Qp!#`[CCp!ww'Dp+03A!#`G+B!+0e$!#YkA[Q>k!#Yk%jQ>!$ib/cO2S?m!sO&?;!#h~&!sI/eO2S?n!#YY9V!#YY%oQ>TQ>UO4S?pQ>mQ>S!#Z?FC!sd&qQ64Q>BO4Q?9Q?:!#Z?=d!#Ir%O2!$ft:!#\N%S?rQ?3!#\Q/!#ZM&F!#ZM%EQ4Vf!+2?1!|`,!w1$Cf7!|`,!tV/!'IJ&!|r%!xU$B!|r4E!sn+!s'$Ff8p+03fQ!|m18!|m4Bf8!|m/!s\$!'Mo/3f!tM'!}#ECO2S?s!}&GEO1!s_/BO2S?t!}9>!sV$q!sV1u!sV&!#?#'tO2!#>|9!#Y=$!-7G$!}]&?jQ?uQ!sk+!}n3!t0$vQ?!$1X%!}i3?tQ?t!}i/8!}i=!wn0F!ws+!s'$Gf9p+03g!wn29!wn4Cf9!wn/!s\$D!wn0g!wnMD!#5oHFO1Q?s!w\>F!w\1!xm$w!w\3s!w\%=V!wF5wQ!sU+!wF3!sr$xQ?x!wF:sQ?s!wF/9!wF9!#6//!|$$ip+03h!vO$p+03fp!#64&ap!$,2&Wp+03Vp+03Up!#6CC!$,7+Hp!~G$!#6/'F!#6/G]Q>!$'b$Q?mQ?!%\_/gO2S?y!#3{3!#6^$S?z!#6a&!sZ/iO2S?{!#4]9Q!s`&|Q>mQ>PO4S?}Q?nQ?p!#6@F!%fj%?~Q64Q>!$m$/fO2S@!'y9&?qQ>AQ>B!tg,!#5'5h!#6[D!%ho$S@1Q?3Q>F!t>/dO2S@!s^'?r!#lO&!#6v+J!#6v%IQ4Vf:!#6v2!}E,!#t`+!s'$If!vc%!}E2<!}E4Ff<!}E/<!sh$!uW0j!}EMGO2S@3!}HGI!#650FO2S@4!}W>I!}W1!sV$5!}W2@4!#65;I!#657@5Q!sk+!}m3!t0$6Q@6!}m9@4Q@4!}m/<!}m;!wA'=!wA4G!-e<$!wA'=!x5$!wA0k!wAMH!#5`HJO1Q@3!w/>J!w/1!x@$7!w/33!w/<J!w/97Q!sk+!w/3!t0$8Q@8!w/:3Q@3!w//=!w/7!#5t/!{q$mp+03l!vc$p+03jp!#5y&!tu$\p+03[p!#~Z/!#60@!#~_+Lp!}E$!#5t'J!#5tGZQ>j!#5t%yQ?z!~b/kO2S@9!#3<3!#6K$S@:!#6N&!sZ/mO2S@!#56:T!s`&<Q?nQ?oO4S@=Q?{Q?!+0[F>A!sd&>Q64Q?!$=s/jO2S@!$=s&?~Q?9Q>o!#5t3=ZO!#5b<!%|&%@@Q?3Q?r!t+/hO2S@!$>S&@1Q>EQ>F!#5b-N!#5b%MQ4Vf>!#5b0!|t&?!|t4Jf@!|t/@!x;$Q2LQ=s!|jKKO2S@B!|mGMO1Q?c!|m>M!|m1JO2S@C!|m+?d!|e:M!|e9CQ!sc+!|e3!t$$DQ@D!|e9?cQ?c!|e/@!|e9!vi0KfA!vi/!$IR$!#4_/o!#4_A?X!vdGNO1Q@B!vd>N!vd1!wf$E!#4S2B!#4S;N!vl9EQ!sk+!vl3!t0$FQ@F!#4S9BQ@B!vl/A!vl5!#4Q/Lp+041p+040!vU$p+03np!#4V&ip!$Il9!#4e@!#Ri+Pp!|4$!#4Q'N!#4QF?;Q?m!#4Q$@9Q@:!}Q/oO2S@G!~'4!#5$$S@H!#5'&!sZ-41O2S@I!~e:!t7%S@JQ?{Q?|O4S@KQ@;Q@=!#4QE?9!sd&LQ64Q?~!tx/nO2S@!+6+&@>Q@0Q?q!#CG>40!#CGDE!t>&NQ?3Q@1!t>/lO2S@O!t>'@Q@2Q?r!#4c-R!#4c%QQ4VfB!#4c1!|k-MfC!|k/D!x@$!tw02!#>LLOO2S@P!|zGQ!#Bg0NO2S@Q!}1>Q!}11!sV$R!}13Q!}1%?e!|s5RQ@R!|s:!sr$SQ@S!|s:QQ@Q!|s/D!|s7!v^'E!{n$!v^03!v^MP!#B+HRO1Q@P!vL>R!vL1!w]$T!vL3P!#4W;R!#4W8TQ!sk+!vb3!t0$UQ@U!vb:PQ@P!vb/E!vb3!#4U/Pp+045p+044!v_$!zD$p!#4Z&mp!#`@4!$Au6!#4i1!#Q7+!u$$Q!#4U+R!#4UGzQ?!%GG%@GQ@H!#3y-3O2S@V!#353!#3s&W!#5/&!sZ/5O2S@X!#3o9!$QD%@YQ@;Q@<O4S@ZQ@IQ@K!#4UE@!'1Z%@[Q64Q@!'1`-42O2S@!$R\&@LQ@?Q?~!#4U?4!#4UC@!%Mo%@]Q?3Q@!$Yg-40O2S@!$SJ&@NQ@AQ@1!#4U-V!#4U%UQ4VfF!#B:2!|a$G!wj$!tc05!|aMSO2S@_!|dGU!#4A0RO2S@`!|s>U!|s1!sV$a!|s3`!|s<U!|s9aQ!sk+!|s$?HQ?H!|d:`Q@`!|d/H!|d5!v<BT!#3wHVO1Q@_!v&>V!v&1!w;$b!v&3_!v&<V!v&9bQ!sk+!#3w2!t0$cQ@c!v9:_Q@_!v9/I!v91!#3u/Tp+049p+048p+047p+046!#3z&41p!#^-4!u'$!#41@!#O8+!t2$U!#3u+V!#3uF@:Q@!#?U$Q@VQ@W!|c/7O2S@d!#3;3!#4L$S@e!#4O&!sZ/9O2S@f!}w9?!%U-$S@gQ@IQ@JO4S@hQ@XQ@Z!#3uF!#]m%@iQ64Q@L!tD/6O2S@!$XO&@[Q@MQ@>!#3u?8!#3uD!#P7&kQ?3Q@N!t>/4O2S@l!t>']Q@OQ@@!#3u-Z!#3u%YQ4VfJ!#AL2!|8?VO2S@m!|;GYO1Q@m!|;>Y!|;1!t$$n!|;3m!|;<Y!|;9nQ!sk+!|;3!t0$oQ@o!|;:mQ@m!|;/L!|;3!u^8Z!#6-0WO2S@p!um>Z!um1!sV$q!um3p!um<Z!um9qQ!sk+!um3!t0$rQ@r!um:pQ@p!um/M!um/!#3$/Xp+04=p+04<p+04!z&$:!#3,'5p!#[:4!#jD6!#3<1!#Mg+!~u$Y!#3$+Z!#3$GHQ@!#f`$Q@dQ@e!{n/;O2S@s!|H4!#L-&t!#3Z&!sZ/=O2S@u!}&:;!s`&v!~u$YO4S@wQ@fQ@h!#3$F!'H$$S@xQ64Q@!$kU-4:O2S@!#ki&@iQ@\Q@L!#3$?<!#3$D!%ds%@zQ?3Q@!$ei-48O2S@!#lM&@kQ@^Q@N!#3$-^!#3$%]Q4VfN!#3$2!{l5\!{l1YO2!{i>]!{i1ZO2S@|!{i2!ss-!sF$}!{x<]!{x9|Q!sz+!{x3!sw$~Q@~!{x:}Q@}!{x/P!{x1!uL:^!uL1[O2SA0!uL=!sF$1!uL<^!uL8A0Q!sz+!uL3!sw$2QA2!uL9A1QA1!uL/Q!uL,!~D0\p+04Ap+04@p+04?p+04>!~I+9p!#Y,4!#fl6!~X2!#KV+`p!ym$!~D+^!~DHWQ@!$'>$Q@sQ@!+qz-4?O2SA!&\g3!~s&SA!~v+!sZ/AO2SA5!|F:I!s`&6!~9$gO4SA7Q@uQ@w!~DG!#g_%A8!~D$i!tD/>O2SA!#h9&@xQ@j!~e$!~D>@!~DE!$a$%A:!~D$k!t>/<O2SA!va+zQ@l!~e$!~D,b!~D&aQ4VfR!~D6!{K4`!{K1]!~F+!{H6^O2SA<!{H<a!{H8!t'-!sf$=QA=!{W:!sF$>QA>!{W:<QA<!{W/T!{W/!u%9_O2SA?!u%<b!u%C!sf$@QA@!u%:!sF$AQAA!u%:?QA?!u%/U!u%'!}X0`p+04Ep+04Dp+04Cp+04B!}]+=p!#V03!#cs7!}l2!#I9+d!wd$!}X,b!}XHeQ@d!}X%A3QA!||0CO2SAB!zx4!$6G%AC!~2'!sZ/EO2SAD!{Z:X!s`&E!}M$vO4SAFQA5QA7!}XG!#df%AG!}X$!&k~-4BO2SA!$rw&A8Q@y!}y$!}X>D!}XEl!t>&I!}X$!#t'-4@O2SA!%-]&A:Q@{!}y$!}X,f!}X&eQ4VfV!}X3!{$6a!yD%!z}8d!z}CbO2SAKQAK!z}:!sF$LQAL!z}9!tU-!sP$MQAM!{4/X!{4,!tK6cO2SANQAN!tK:!sF$OQAO!tKD!sP$PQA!#_R/Y!tK%!|W0dp+04Ip+04Hp+04Gp+04Fp!|\'Ap!#Rj4!#_u5!|k3!#Fh+h!x$%!|W+f!|WHtQ@!'b#$QABQAC!yE/GO2SAQ!yw4!}-%SAR!}1'!sZ/IO2SAS!zY:!%3b%AT!|L$6O4SAUQADQAF!|WG!#Sq%AVQ64QA8!tD/FO2SAW!{?'GQA9!|x$!|W>H!|WE!#TO%AXQ?3QA!#p1-4DO2SA!%5/&AIQA;!|x$!|W,j!|W&iQ4VfZ!|W3!zJ3eO2SAZQAZ!zJ:fO2SA[QA[!zJD!sP$\QA\!zJ/\!zJ'!t%6gO2SA]QA]!t%D!sP$^QA^!t%/!#G4%!{K-hp+04Mp+04Lp+04Kp+04Jp!{P'Ep!#O54!#[K6!{_1!#Co,l!vt%!{K+j!{KGA4QA!&2{%AQQA!'jO-4KO2SA_!xk4!'j{%A`!{}'!sZ/MO2SAa!yM:!'k1%Ab!{@$EO4SAcQASQAU!{KFA!#P<%Ad!{K$G!tD/JO2SA!&28&AVQAH!{l$!{K>L!{KDA;!t>&f!{K$!$~e-4HO2SA!&2^&AXQAJ!{l$!{K,n!{K&mQ4Vf^!{K5!z$1iO2SAhQAh!z$DjO2SAiQAi!z$/`!z$%!s_@kO2SAjQAj!s_/aO1!z_0lp+04Qp+04Pp+04Op+04Np!zd'Ip!#KP4!#W&6!zs1!#@v+!#7@$m!z_,n!z_HCQA!'%>$QA_QA`!wM/OO2SAk!x#4!%Au%Al!{9'SA!&6,-4QO2SA!$Pc9A!%Df$!zT$TO4SAoQAaQAc!z_GH!tF&p!z_$V!tA/NO2SA!%0q&AdQAW!{$$!z_>P!z_E!$2b%Ar!z_$X!t>/LO2SA!#Yg&AfQAY!{$$!z_+42!z_%41Q4Vfb!z_2!y^>mO2SAtQA!$LZ/dO1!%8P/op+04Tp+04Sp+04Rp!ym'!#5S+!#GQ+!#R?6!ym7!#=x+3p+040!y^+41OHSAu!wa=!u{%GQAW!xJ&qQAd!vL/RO2SA!'3:&ApQAe!x,$SA!,D--4T!wO<!%NZ%AxQAsQAf!s[/PO2SA!#\>&ArQAg!wp$SAz!yhG!'1S$SA{!yh$bO4QAnQAo!yM>S!yME!'2t%A|!yM$`O4QAkQAm!y2%SA}p+045!y5&4Q4Vfe!%;VA!&>94!%;V:!&>u944O1SA~O1SB0!%9,'B!%;W-B2!%;h0!s$5SB3!%;z%B3O2O3SB4g03Lkg03MW!%J]5!sx$!%;~8!tH$!sA'2Q!tg%5!%Il/1<Q!ty,O1SB6Q5[QB5QB6!tK%7O4SB8!%<`%!vr'4CQ1;g03NISB9Q1:!%XY&SB:!x9&!t20!vm/!s5/`!uz=;O2SB<!ss6!%<~,B=O2SB>n010!s#$20000SB?!x^5!%=71B4O2SB!,Dr'!%=7%?6O2QB@!%=72B4!%=7@!v;$O!sx$AO!%=7,!s^$BAO3dg03O6Q!%=6LARQA!$R/$!{7$!%KM-4!,M7+A|!#9>&!sF/U!|<2A{QAa!}$0!}cE!#3d%64!#3d$AvQ!#3F+!}`6T!}`;Ax!}O$fO4QAyQ!#3/$!#7[$6f0!y_&Vff!%=A3U!yv%Q!yq+>sO3!&@/%?6Q5cQB5Q1:QB7O3!s?/6mO3!x{-101QB?g03PHQB:Q?5QB;QB=Q5o!{F$!'jv&B;O!-im&B=O2O9O4g03Q^!#7=$!$mG%o!#8\0!#8M1!#8k1!#8\Y!#8a$fep!#?H%!t9%!#@O,!,[e$4LQ>yp!#@Z/!#Py1!#Zf1!#HJ?!#dk$\fafqQ8Qg03S<Q!0Ai~ocks!#;7,feQ>yOCSBBQ1K!s%$Pg03TPQ4RO1SBCQ1[!%3W$1[!-A\%SBD!#LS&ZQ1HQ1HO3SBEQ1OfeO1O2SBFO!%nJ';Q>yg03TmQ1jQ!0>u%\O3SBGO1SBHO3!0?:$p-0Q1i!sG0I!0<a~!0<a&p+042ffQ2QQBIOBQ3cn10112T00021012R00!%S+/BGO2SB!%Ie$!uU&f0O!,e[0BJO2QBHg03V<QBGO1O6Q7BO4Q8QQBDQBF!%FZ:o!v}%K!#[1842!v|%LQ1uO2SBMO!%$6&BKO1SBNQ!%$6$BLO1SBO!%$6$BPO2SBQ!%$68BKQB!'z:&BNO2QBMQBP!%$6JBLQBO!sd'OO!%$633OO4SBRQBQ!%$9~4!%J/$BSO1SBT!%#N+B!%63$BU!%$<J4C!sW%VO1SBW!so-V!s>%XQ!-j@$4QO2Q!-j2'!s4$!-j2$4R!$~F&SBY!s/%!-iJ%!-ir$4Q!-ir+!yF$3!-ii/!se,pB1!sC$!%%Y2f4Q3gO1QBY!%%]3!%GF%!%%b+!%7hTg03WHQ10Q!+p_$8?Q12Q4PO1O3SBZO2Q4<!'vh%>xO2SB[O!+S^FB[Q8=QBZ!%&I&!+SN;!#4%$QBC!t,$Q2YQ>x!#3w%f!+Pc$;i2a!-^7%!sZ%a!s+$!%%v/i2b!sI&!t'%b!sO-!%Dq~!%Dq-BDe!~H$!#5h&!|1$ZQ1HO2f!'Fn%Q1KQ!#6o,QBCQBG!ul%BG!ul&!#6b+BIQ1HO3!#6_'O2O2eg03Wk!#7n35ep+03fQ!},qBTQ!|V8BWQBX!%1A5?fQ!%-|0iO2p!#;b%2c!%-|~!%-|LOg!#WV%Au!#G~3Q4DQB<Q!#FW2p!#FT5O3eOBi2c4Hec!-gz$ci2d4_H1!~B%d!%=~$n20!sq%1012!sz&i2e1H!sK$ei2f3_H9!s3$f!sX=!sS'g3_H!%?F$g!sSEh3_H!%41$h!sS+1!sS;i3_H!%4d$i!sSEj3_H5!s3$j!sSEk3_H!%Q7$k!sSEl3_H!#<B$l!sSEm3_H!#F5$m!sSEn3_H!wn%n!sSEo3_H!s3%o!sSEp2_!x<%p!sR'1!sR62!sR$q2H!zc%qi2r5HART!+`L$rOBi2s3sf!{A%sO!{[%si2t2m!sI%ti2u3Hs!-o^$ui2v2W!{>%vi2w2MU!s2$wi2x3dS!|;%xi2y9diet_hull!s9$yi2z3dHd!s3$zi2{3dH!s@%{i2|3dH!#60$|i2}3zhT!s3$}i2~3zhS!s3$~i304zhL!~%$30i312C!}3$31i323Hmi!s3$2i332H!u;$33OBi342m!u{$3!#7E$u!u0%!u&%!t{%!tn%!tg%!t`%!tY%!tR&354zhS!sj%5i364zhL2!s4$6!tM%!tF%!t@'!s\$t!t:Y!s+$~i374zhL!s~%7!t2;!uF7i383zh!xV$38!t?K35i394zhL!uY%9!t?5i3:3zh!tD%:p!tr&;3zhL!s9$;OB!yL+3<2FR!s<$!#6Y$u!s2-epB0!s2$012X!{D7!#G'$!{D&3=2ST!sX$=!{DB!+hw$!uy+>4KAR!yW$3>i3?4Ken!sB$3?i3@3Kec!s3$@p+02Mf1O!#4&$pi3A5H!-a_&3A!}3=!-Hy/cp!-&X9Ap!-A3&!-ivT!/G'+gp!-rp'!#<c$1e!/I7'!-B`KQ4Jp!/II~!/II8!-qb%gOSO3ep!-D3%1]O6i3B4Hseg!wL$B!#5A$!#4s0!#5G;3C4Hlo!s4$3C!sT?2!sT$D3Rsp!t5$D!xR'E4Htop!sg$E!#:fC3F3Hrt!sS$F!tjEG4Hsp!tj%G!sTC!s+$u!u8C!u1$2i3H3Lcw!t#$Hi3I5Lcse!u9%I!u9EJ6Labov!{<%J!sVEK5Lmon!wW$3K!sUEL6Ltrans!sV$L!sVEM5Lrefl!sU$M!sUEN4Lloc!sT$N!sTEO4Lp!xK&O!sTEP5Lpush!sU$P!xMEQ4Lown!sT$Q!sTER5Lperm!sU$R!sUES5Ls!xC'S!sUET4Lstk!sT$T!sTEU3Lmi!sS$U!z0Ci3V3Hbd!sS$Vi3W3Hcf!s3$W!vnEX3Hc!xG%X!sSEY5Hli!zT&Y!u9EZ3Ht!v<%Z!sSE[5Henv!s5$3[!uhE\5Hcal!u0%\i3]4HAR!#9n$]i3^3Hf!z>%^i3_3Hl!|$%_i3`3He!s@%`i3a3H!/#r$3ai3b2H!vS%b!u~Ec4Henv!sT$ci3d2Σ!s2$di3e2!t:&ei3f1!|o%fi3g1!tC%g!sh$Vi3h2!to&hi3i1F!s1$ii3j2t6!s2$ji3k2t5!s2$ki3l2t4!s2$li3m2t3!s2$mi3n3s11!s3$ni3o3s!#Jj$3oi3p2s9!s2$pi3q2s8!s2$qi3r2s7!s2$ri3s2s!t<%si3t2s!t<%ti3u2s!t<%ui3v2s!t<%vi3w2s2!s2$wi3x2a!sn%xi3y2a!sn%yi3z2a!sn%zi3{2a!sn%{i3|2a!sn%|i3}2a!sn%}i3~2a!u7%~pB012Qi402s!s8$40i412s!uH$41i422t!s\$42i432t!sJ%3i442t!sJ%4i452!z/%45i462g!s2%6i472s!s2%7i482ra!s2$!#M/$So").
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

(** What gzclose_w does once gz_comp has run (plain projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC2W/PGzCloseW's model, cut at its callees): with buffers,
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
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself Hsz Hszr Hdir Hdirr
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m1 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m1 (addr (g_self g) + 64). hb (addr (g_self g) + 64).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2.
  2: { exfalso. apply Hdir.
       try (change 18446744073709551615 with (Z.ones 64) in K2; rewrite Z.land_ones in K2 by lia).
       apply (mod64_int_eq_l _ _ K2); lia. }
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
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
  ltac2:(KReplay.run1z (kr_t_PGzclose_wA ()) [] "#Txqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp%dp%ep%fp'2p'3p'4p'5g008]p,3ptrp,2DSp,2ISO3S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%yg002YQ!tq$3ES1<!th$!t`&=O1S1>Q1;O2S1?Q11Q12Q!tg%@O1S1A!sf%3jS1B!sD'!u7$CO1S1DO1S1EpB1000S1Fp,2Clp,2Stg0!s8$Gg004Lp,2RTO1p-0g005WS1H!sJ$!vu+Clp,4addrp,3envp,7cl_livep,9cl_frames!sk$f1f4f3f5g006jS1I!w`3p,7dblocksp,7i!s0%g018MS1JQ10fVO2O6fTfRf2O@g00<eS1Kg00;=S1L!tc1!sx+!th'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tU5f4f6!ss&g03YFS1M!t:3fWO4O1Q!ty%WO2OBg03ZS!sM4XO4g00@PS1N!v%$@lS1Og00AIS1PQ1:fWO2p,8stack_ofg00B3S1QO1O2O2g00DNS1R!vn%5f9O3g00EYS1S!s9%6f:fYf7O5g00CFS1Tf<O1g00?4S1U!s2&>4S1VQ1Gg03[eS1W!tq4^O4g03]2S1XO3g014NS1YQ!sZ'^AS1Z!sZ4_O4g011[S1[O3O1f:f:Q!yA^<f?f>f@Q!y<I!w<&a!y7$_f]f=!y7%JS1\!t:%f@f?fA!suQbO2O6S1]f`f^f>O7Q1\!u{$;f^g00>NS1^Q1:g00M2O2S1_O3Q1\g00NDS1`g00NeS1a!t>%Q1GO2S1bQ1bg00OES1cQ1aQ1G!s?&dg00IOS1e!s9%!z%+0O\S1f!sj+f0O3!x1$P9S1g!s=14S1hg00PVS1i!vb%>O2O3i202pnpB0120Q1]!tr'QeS1jQ1d!wJ,f@O1Q!sa'=O2S1k!sS$Q1j!ty%g00R>S1lO2S1m!wx/f@!tb$R]S1n!se+!zW$SnS1og00THS1pQ1dQ1k!{&$ThS1qQ!s9$!tO1O2!s<$bQ1]O2!s$/g00FhS1rQ1Lg03_NS1sg00LTS1t!#7Z0<!s/-<!s5'!s226!#6<$uO1!s/%v!s/'w!s/'xO1S1y!s4%!s8%zQ!t8,!sr/!t883Q!t',{!sl,!s$1S1|!#86,!yn$2Q!yi$!xm&Q!#3k5fO4!~h$3pB0000!s+%i212a0!xR$1!sh%Q!v53!s%D<!s%O!#9u%}O1S1~O1S20O1S21O1S22O1S23!uX&24!us;!s$5S25O2S26fR!uu>cO4O1S27!~#Qc!~#$28Q28faf`f_f?fAf@fBf>f>f@fbf[fZfRfQfPfOfNfMfLfKfJfIf=g01M<S29g020hS2:O1Q1FQ1KQ!#9h~ocksfAf0!v#>d!#9c,dO2S2;OBi222m1!xu$2ORg00KDS2<fb!uj&^f]f\f[fZ!y9&27O2fYfXfWfVfUfTfS!uy8HfGfFfEfDfC!{i4<!yW-wO1S2=O1S2>!xG3?fBOSO3f0!#72%BfAfC!x1K2;O6fbf`f@!#7$-aQ!#6n%Q1`Q1b!s%$cQ1dQ1h!#4s'AO2S2@!|9$120!yIQe!yI%A!#5Y+!#4X-C!#6%,@O2S2B!sN,!#5q0!sP$n!sP+O3Q1o!#5O$Q2BO2Q!#5]5C!#5],2A!#5]0!uw,b!uwFB!#3/%!utTf!ut%C!ut9DO1Q2@!uh;D!uh-A!uh2@!uh9D!uh/C!uf1rQ1LQ1sQ1zQ!#6-Vj!#6-6!#6$%26fV!sa>g!#3r$D!vYQg!vY%EQ2EfefdfcfC!|K$FfBfBfDff!}@$!}#7AQ29Q!#3h~!#3h2E!#3h?h!#3h,hO2OB!#3_&Q2<ff!uR&!#3b'!#3Z&DO2!#3m&!#3bHQ2?fF!~|%!xC&d!{@FEO2S2F!{CYi!wh%G!{C9G!~9-DO2S2H!{O;G!{O-D!{O2H!{O9G!{O/G!~74!ue<F!~#[j!ub%I!ub9HO1Q2F!uV;H!uV-E!uV2F!uV9H!uV/I!}}nn!}}AZ!sa>k!}}%J!vWQk!vW%KQ2KfifhfgfG!zn$JfFfFfHfj!{c$!{J7E!}}~!}}8I!}}@l!}}-lO2S2L!~$1j!uU&!~0+!~$'JO2!#>w2!~0AQ2?fJ!~$'!{1<HO2S2M!{4S2LO6!{&9KO1Q2M!{&;K!{&-H!{&2M!{&9K!#KL-!yIOmO2O6!~02!t{2L!#3c,IO2S2N!u/;L!u/-I!u/2N!u/9L!u/[n!u//!}adr!}aA^!sa>o!}a%O!u5Qo!}a%PQ2PfmflfkfK!zO$NfJfJfLfn!{D$!{'7I!}a~!}a8M!}a@p!}a-p!#<`2n!uR&!}f+!}^'OO2!#<{2!}fAQ2?fN!}^'!z_2N!z_-K!z5%!z\7O!z\-L!z\1!sd'L!yc%!ze5O!ze[q!ze1!tf7P!tf-M!tf9M!tf;P!tf[r!tf,!|Kdv!|KAb!sa>s!|K%Q!u3Qs!|K%RQ2RfqfpfofO!y<$RfNfNfPfr!z1$!yp7M!|K~!|K8Q!|K@t!|K-t!|K3r!uR&!|S+!|K'QO2!#;F2!|SAQ2?fR!|K-!z>1R!z>-O!z>9P!z>;S!z>[u!z>,p,5Hlawsg00U?!wX4!#eU35!u,$p,6clientO8!#aR$VQ!sa83envO5S2S!sL%Wf!sL@T!sL%Y7!tR@O5S2U!sP%ZN!ss:4S2V!sI%[`!uJKO7S2W!s[%]7!s[CO6S2X!sS%^I!uK@Y!sL%_Z!sL<!tO+6S2Z!sT%a3!sQ&!sK$!sE&3S2[!sE%bK!sE9\!sE%cd!sE9]!sE%e<!sE9^!sE%fU!vMB!xi'6S2_g00gm!uPD!sZ,7S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2l!#6+c{!#6+@g!sa>x!#6+$m!|yQx!#6+$nQ2nfvfuftfT!~w$WfSfSfUfwfpfo!#3S7R!#6+~!#6+6V!#6+?y!#6+,y!#6+2w!uR&s!#66&!#6+&mO2!#?n4!#66>Q2?fW!#6+%2SQ2lQ1\Q2TQ2k!xjcp+01@!xmAk!uv>|!xm%o!xmQ|!xm%pQ2pfzfyfxfX!u^$[fWfWfYf{!vS$!v:7V!xm~!xm8Z!xm@}!xm-}!xm3{!uR&!xu+!xm'oO2!#<84!xu?Q2?f[!xm'!xd%\Q2UQ2j!xmgD!xmAo!sdAA!xp%q!xpP!s_%!xs$rQ2rf~f}f|f\!ud$_f[f[f]!zW$!v\$!vC7Z!xv~!xv8^!xv?p+01B!xy,!s5%!x|1!uE%!u^%!y/+!y#'qO2!#312!y/AQ2?f_!y#'!xv%\Q2VQ2i!y#gH!y#As!sdAE!y#%s!y#TE!y#%tQ2tp+01C!ve$!y@$f`!um$cf_f_fa!zr$!ve$!vL7^!y0~!y08b!y0CF!y01F!y06D!ug2!yD0!y<'sO2!#3X2!yDAQ2?fc!y<'!y3%\Q2WQ2h!y<gL!y<Aw!sdAI!y<%u!y<TI!y<%vQ2vp+01G!vq$p+01Efd!um$gfcfcfep+01H!vk-!vR7b!yB~!yB8f!yBCJ!yB1J!yB6H!um2p!yV;!yN'uO2!#4#2!yVAQ2?fg!yN'!yE%\Q2XQ2g!yNgP!yNA{!sdAM!yN%w!yNTM!yN%xQ2xp+01K!v}$p+01Ifh!um$kfgfgfip+01L!vw,!vR8f!yN~!yN8j!yNCN!yN1N!yN6L!um2p!yb;!yN'wO2p!#4E=!ybAQ2?fk!yZ'!yQ%\Q2YQ2f!yZgT!yZ@!tu$!sgAQ!y]%y!y]TQ!y]%zQ2zp+01Op+01Np+01Mfl!up$ofkfkfmp+01Pp!w-0!vX7j!y`~!y`8n!y`CR!y`1R!y`6P!up2p!yt;!y`'y!y`%!#4cF!ytAQ2?fo!yl'!yc%\Q2ZQ2e!ylgX!ylDD!sgAU!yl%{!ylTU!yl%|Q2|p+01!wO%p+01Qfp!up$sfofofqp+01Tp!w:0!vdCn!yx~!yx8r!yxCV!yx1V!yx6T!u|2p!z4;!yx'{!yx%!#55Fp!z4LQ2?fs!z+'!y{%\Q2[Q2d!z+g\!z+DH!sgAY!z+%}!z+TY!z+%~Q2~p+01Wp+01Vp+01Uft!up$wfsfsfup+01Xp!wF0!vpOr!z8~!z88v!z8CZ!z81Z!z86!uf$!v0-p!zL;!z8'}!z8%!#5eFp!zLXQ2?fw!zD'!z;%\Q2\Q2c!zDg`!zDDL!sgA]!zD$30!zDT]!zD$31Q31p+01[p+01Zp+01Yfx!up${fwfwfyp+01\p!wR0!v|Qfv!zG~!zG8z!zGC^!zG1^!zG6!ui$!v3-p!z[;!zG&30!zG%!#64Fp!z[dQ2?f{!zS'!zJ%\Q2]Q2b!zSgd!zSDP!sgAa!zS%2!zSTa!zS%3Q33p+01_p+01^p+01]f|f~f}!uy%{f{!s1%`p!wa0!w3Qfz!zV~!zV8~!zVCb!zV1b!zV6!ui$!v6-p!zj;!zV'2!zV%!#6RFp!zjmQ2?p+01@!zb'!zY%\Q2^Q2a!zbgh!zbDT!sgAe!zb%4!zbT!$M%$35Q35p+01cp+01bp+01ap!}\'!v#,!v6$@!s'+!s:$dp!x#0!wQQf~!zt~!zt7p+01C!zwCf!zw1f!zw6!ul$!vK2!{38!zw'4!zw%!#7&Fp!{3m!zw&D!zw'!zn%\Q2_Q2`!zwgl!zwDX!sgAi!zw%6!zwT!$Ig$37Q37p+01gp+01fp+01ep!}}'!v#,!v6$D!s'+!s:$hp!x#0!wQUC!zz~!zz;G!zzCj!zz1j!zz6!uo$!vN2!{68!zz'6!zz%!#7NFp!{6m!zz&H!zz'_Q2`!#kv$!{V,K!yMTlO2O!zV$jp!v%'HfvO8g00iGS38Q!tV&!ui%AQ!$q9%p!y['!sD$k!tO$O5!$'U$jSS39!s^&!u@$JQ1PQ1:!t=&S3:O4Q1\Q1NQ1Og00k]S3;!s|+IO2g00lkS3<!tB%J!$;N%Ng00n<S3=!s;$g00nYS3>O2Q3:!sH'Q3=Q3!$g=$7O1S3?!sr$oiS3@O2!}}$Gg011;S3AQ3:Q3?O2Q1[O3!$:vhp+022!~^D^!znA!$DL$3B!x7T!$DO$3CQ3Cp+01m!w4$!wc+Kp!ym0!y|$J!s'+!s:$np!{m0!{?UI!~^~!~^;M!~^B20!~^020!~^6!uo$!vN2!{t$ip!~|1!~^'B!zW%!#3/<p!~|w!~^&!$FS&!|q+Op!#ZJ$!|q'nO2!|n-Q!|i-LO2Q!|d'M!|B-!s6$Q!|Z$!sl+oO2S3D!|g0D!|?%!|Z,Q3A!s<+!|U/!tI6M!tI-N!tI2N!tI120O2S3E!tI0E!tI8E!tI1!}vg6!}vDb!sgA3!}v%F!}vS23!}v%GQ3Gp+021!v$$!wP$!xS+!x{,!y2$N!s'+Pp+02!vz$!z{,!zMUM!}v~!}v;Q!}vC4!}v14!}v5!uo$!vN3!~28!}v'F!zF%!~=3p!~2~01S!}v&!$G~'!|13O!|1-P!|12Q!|123O2S3H!|10H!|18H!|13!s{-R!s{24O2S3I!s{0I!s{8I!s{/!}+g:!}+Df!sgA7!}+%J!}+T7!}+%KQ3Kp+025!u~$!w$$p!#7-&!x1,!x@$R!s'+Tp+0!tl%!z1,!y[UQ!}+~!}+;U!}+C8!}+18!}+66!vN5!}@9!}+'J!{A%!#<WFp!}@m!}+&V!}+,!{c%T!{c26!|,0!s>,7O2S3L!{m8L!{m1!sa48O2S3M!sa8M!sa,!|Ng>!|NDj!sgA;!|N%N!|NT;!|N%OQ3Op+029!un$!vV$p!#5^&!wS,!wb$V!s'+Xp+02:!yS0!x}VU!|N~!|N;Y!|NC<!|N1<!|N6:!vN5!|b9!|N'NO!#;/Kp!|bm!|N&Z!|N/!{I,:O2!{F7!sF+;!sF'1[O3g0129!s?&<!|@+1[!sU,<O2S3PO2g012lS3QQ3Pg013HQ1:!{F$2f>!#Fv+!tx$!sc-=!#Fv-!~j$\!t3,!sK'>!t'$41S3R!%1^&4O1O1S3S!s6$9O1S3TO2S3UO2Q1G!sf%!v2$f0O2Q3Qf0!st,?!#Fp,!%D%$Eg014gS3V!ts&ag015dS3Wf1O1O3g008;S3XQ1DO1S3Y!%@7$16kS3ZQ1D!s%$!sl&7ES3[!sl&bQ3Wf2O1O3!yj$Df0O2S3\O3i231b!yo$3O2O2!%Kl$i241apB1124!#=5hD!#3eB2!{uB!$KM$3]!#3eS!$KM$3^Q3^!w6$!x1$!x[$!ze+!zt,`!zt+\!s:'2@p!|t0!|FU[!#3e~!#3e9_!#3eB!$L=02!$L=5!uo%!vN1!s?%;p!#4'0!#3e&]!#3e$!#46<p!#4'v!#3e%`!#G;,!}q$^!}q5AO2Q!}L4`!}L6BO2S3_!}O3Q!}J+dQ!}E'Q!}8%Q!}31Q!}-+e!}-,3\!{e$!|w0!|r,!#>:$_!tn5a!tn6C!#3<4!tk,e!tkLf!tkG!~]gH!~]D4!sgA!$Q'$3`!~]T!$Q'$3aQ3a!vW$!xL$!xz$p!#:X&!yb,!yq$`!s'+bp+02Dp!{b0!{4U_!~]~!~];c!~]C!$Qj02!$Qj5!uo%!vN1!~q9!~]'`!~]%!~|3p!~q~01e!~]&d!~]-!|4'D!~M7d!|]6FO2S3b!|`=h!|`Li!|`Gg03`k!tF$g01;SS3c!$uU3!x3$O2O2S3d!$u[5!uu$O1O2S3e!$uaUp!}I$2O6O2S3fO2S3gO2Q1Ng01<:S3hQ3dO1S3iQ3=Q3hQ3eO1S3j!s1$fO1S3kO2S3lO2S3mg01<ZS3nQ1l!w,$oQ3h!sp%=?S3oQ3dQ3ig01=aS3pQ1GQ3iO2Q3gQ3lg01>;S3q!sa$l!sg'G!#k$$>aS3r!t@$!s%%=g01?AS3sQ3eQ3jQ!ss&jO2Q3fQ3k!s7'kO2OBO<p!$`@$Q3mQ!v|&qQ1qp,5lv_ofg01?dS3tO1!s8-A7S3u!vr%v!s=-BJS3w!s=%x!s='Q!%a]$!#X1&=Q3h!sA+3t!#D;$y!s;0u!s;%zO2S3{!s@0w!s@%|O2S3}!s@/!t2$1S3~O2S40Q!w%4Q3oQ3xQ3}Q!va7Q!v\1Q3sQ3vQ3{!sSJ!uE0Q3y!v}'yO2!uK0Q3z!sA'zO2OB!uN0Q3|!sC'|!sC01QO1Q3~!sC'~O2O<p,3HlvO4S41Q40!w|%p,6cf!%es$1C]S42!ww$!s8$!wI/h!sN+Q42!vS$43!vh%!sQ-1S44O2S45!vh8!sh1Q43!tj&43!ug$!sn,Q44!sA'!su$6O<p,5Hfk_dO4S47Q45!u2'!s\&3w!u+<!sH-O1S48!sz&9!tq:!sU-Q48!tU'8!tp6!te-eO4S4:Q49!te3u!teD!zs%4;!te&<!teBuO1Q4;!te';!teAcO4S4=Q4<!te3t!teD!|o%4>!te&?!teBtO1Q4>!te'>!teAzO4S4@Q4?g01E4S4A!#6\YNO2S4BO6O2S4CO1!#El$Q3hQ4!%Vt$4A!#3724D!sK'yO2S4E!sI%!ui1F!sI&4>O2S4G!sl0!ws&H!sl'zO2S4I!sl0!sI&J!sl';O2S4K!sl/!|8'L!sl'~O2S4M!sl/!sI'N!sl'!wK$O!sI$!}<3P!sJ'3O2S4Q!t~0!{Z&R!t8'|O2S4SQ!w8&!#;O-22O2O2S4T!vf0T!vf,!{},O1S4U!tC'8O2S4V!sx+!#<+/27O1O2S4W!sz0WO1O2g01EYS4XQ3SQ3TO2S4YQ3Q!sI$SO2S4Z!sW'TO2!s?'U!#=w&S4[!s/'!#WA&!s\%]g01FAS4^g01F]S4_!t,%f1!#G:&i252HapB0125S4`Q4]Q4^!si'U!#?#/5S4af1Q3pg01GAg01Gg!t7'O2Q4ZeS4bO1S4cQ4[Q!#<B,HHS4dg01HhS4eg01ITS4fg01J@S4g!sI%JiS4h!s1%KRS4iQ!s%$g01L1S4j!w#%kO1S4lO2S4mQ!s^$Q!sY$Q4kO2S4n!s:1iQ!s]$2S4o!s9'jO2O3O3S4pO3g01LPS4qO2Q29Q4e!#X0$1M\S4r!s5$g01N<S4s!s`$s!th%NZS4tQ1GO1f3!s;+O8S4uQ1Gf!yB$vf3Q!sJ&O4O4f1Q!si-Q!sd2Q!s_%!zc$w!s_2!s40g01OVS4x!s7$g01P4S4yg01PXS4z!s;'QCS4{g01QbS4|Q4|g01RBS4}g01SFS4~Q!sQ&Q4{Q!sG$Q!sB%jS50!uA%U8S51!w|$[O2S52g01V>S53g01U[S54!sA$!%g9$=O1S55O1S56O2S57!tr$VeS58O7Q3XQ4|O1Q4y!tB7Q!tY9Q!tT$Q57Q!t?$WiS59!s7$!tE%4O2S5:!s4&55O2S5;O3O4Q!t@cg01TUS5<!s~$!ut%t!&&A$5=O2S5>!s<-!%pp@9O1S5?O1S5@O!%j?05A!s,%BO2S5CO3Q53Q5;!u34!v6@>!s[$:!s[&O8O8O8g01XL!s[,}O2S5Dg01Xnf0f2!}_%Y`S5Eg01Z@S5FO2S5GQ1VQ!s9%`f0f2O2Q5FO3dg01[L!xl%f1O3O4S5Hi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!%na$9i2:4__x2!s4$:i2;4__x!#Ka$;Q!#D1'1NQ1[!|K$5IQ1Nf3Q1Of1!s7%J!#Fj'5=Q5BO2f3!s8%5=f3!#4I,!s+/129!s+$:!s+$;f0p+02:!&&O,!#<m$!#NB'\O2fK!#P'$,7Hstk_rtO6i2<7__arith!uQ$<i2=7__sat13!s7$=i2>!s7&2!s7$>!s='?6cstr10!s6$?i2@5cstr9!s5$@i2A!s5$8!s5$Ai2B!s5$7!s5$Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$!t^%Fi2G!s5$!t\%Gi2H!s5$1!s5$Hi2I!s5$!td%Ii2J4cstr!s4$Ji2K6Hfk_z!sD%Ki2L!s6$c!s6%Li2M!s6$e!s6%Mi2N!s6$d!s6%Ni2O4Hlv!s4%Oi2P4Hb!sB&PO!#jz&!w7$!#Ta&=Q3bg01gNS5K!|{&LO2S5!%N{$5MO3g018o!#<x$,2AFp!#Xt&hp+01^O5!#tc'g01:CS5NQ3<O2!$#{-dO2S5O!yF&OQ3@!t&$!#RR9eO!z/$P!#RR9hO1O2S5Q!#BtYJO2O6S5RO2S5SO2S5T!#E4&Q5PO1S5U!#RP%5QO1S5V!s1$SO1S5WO2S5XO2S5Y!#NH85PQ5U!#E;%5UO2Q5TQ5X!#NYJ5QQ5V!sd'VO2Q5SQ5W!s7'W!#R2+DO4Q5YQ!#M:$!#K4$!#IS$!#Gr$4@Q4?Q!#F4[PO2S5ZO6O2S5[!#AP-5[!#BL$DQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ4RQ!#CS94!xP%\!t,0\!t,%UQ!#C6;9!xh%]!s]0]!s]%YQ4\Q4`Q4aQ4cQ4[p-0!w3,4dQ4eQ4fQ4pQ!#?N0S5^Q!#?L%!#>\0!#>h8v!#>L0!s201!saAw!sa=O4Q!#?6%!#;{9g01RbS5_!#=YU!#<:13!s%L<!s/43!&,e,5`O1S5aO1S5bO1S5cO1S5d!#<Y0!s$7S5eO2S5f!#?1&<Q!sk%gO2S5h!#<|%!#?>$bO2S5i!#<R%g01WES5j!ua7f5O6S5k!#@{b!#@p$iQ!tU+:!#>SPf!#>S3Q5DQ5HpB212!#9<$!#9Q$8!#=%$!#<y$!#<q$i2Q4__p!#=C$Q!zz0!$+?'5ef2O2f1!#<h+1Of!s2$S5lf!#S&%!sK%!#<u@!s+$Q!#|t%!#7J'2;O2S5m!#|q$3<Q5mp+02<fFf[O!u4%<i2R!#<U$3!#;=$Ri2S!s7&!#;?$S!s=%!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!vL%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2T2R!#:~$T!uw%!#99%fwp!#gP/iQ5Rp+02Hp+02Fp!#gb&UO8Q1`Q1dQ1dg035<S5n!vz$g!wF%f0O3S5o!sm$!w<&!#@<&IO2Q1f!sM/pO2O2i2U2iv!x8$Ug03b@S5q!#7%&!#kU$5RO3O3p+01c!#l{~!#l{-!u~$!$14AK!#l~0KO2OBQ1\g01\IS5r!tv$!tq~k!tlAL!tl1LO2O@Q1!&$V$BQ10O1S5!#:e,MO2S5t!s6%f0O2S5uO3!uD%]VS5v!t13f1O4S5wQ1\!#T~$!t[ANO4O1S5x!#UT$3=Q5xg01^gS5yO2Q3RQ!$+6$21O1S5zO2S5{!#wT$!$&9&V1g!}=$V!#vXfP!t\%|!#v[?<!sjA!%;z$5!%#OK5tO6S5~Q5~!yB$p+02J!{{$p!#q[&!#qj+l!z@+!zE&+02Lp+02Ep!#sj&!$#:7p!#s<=1g!#vQ~!#vQ9kf0Q5xQ4B!#v#3!uE$!u|1!#3p$Gp!#3u%!uc&!#HD%5!%#9$!#vZGp!#vOl!#v#%l!#v#%!~3~!~3&m!vN&!}a'5sQ5ZQ!}B&Q!|~L!%<y$60!|~+60Q!|y$!|f%S61!#^[/V!#Px$PQ3p!t@%!#w}&!~V5!sN$!$7W$!#`V$5|!~3,|!t3/!sh?QO4Q61!~&g!%8m$62!~&@A!sjAR!sj%3!#IrSRO2O6S64Q6!yc$Pp+02Op+02N!yY'!yh,!yw$!#}9$m!s:+Qp!{h0!{:T1l!~4~!~4:20!$%_BS!#9q0S!$%_5!uo$!vN12Mp!~w6!~^&63!~^%!#3&7p!~w|!~^%21!~^'v!ue:!}MJT!z#%5!}M,5!|@/!|c,62!sI,2!sI,!|?gY!$2uCE!sgAV!u;%!$uAS2V!|<%7Q6!w7$T!vZ$p+02Rp!#7'&!wA,!wP$1!s'+!s:$Up!yA0!xkU0!|<~!|<;4!|<CW!vn%8!vG,W!|?6!ur$!vQ2!|S8!|?'!$uD$!#<WLp!|Sh!|?&5!$id&!{4%8!{4'!v$AXO4O1!{T,f5!}#:YO4f6!sB:Z!$Jk%!#sP%g03cKS69g03dXS6:!sY7[O4S6;O1S6<!tv%6<!#Ei,0O1S6=O2S6>!}Z'!t'-ebS6?Q!sd%@!#L^$6@g03foS6AQ3Sg03gLS6B!tF<CO2S6D!t$0g03TPS6Eg03hYS6FO1g03ilS6G!t7&H!t7&HQ6F!s`&g03k8S6IQ!&ih4!t9+JO1Q1\Q6Ig03lJS6K!sP:!sM%!u['Q6C!v4&CQ!uy4t!&q%$6Lg03mUS6M!tK<N!u&&N!#YMA2!#XU86O!tH'!u5$nbS6P!u5@6Ig0401S6Q!u\Hg041=S6R!u6<S!u{&S!#7R,!t2$2KS6T!tYE3WS6U!sME4dS6V!sME62S6W!sME7CS6X!uvK8QS6Y!uv<Z!uv&Z!uv-!#j;%Z!s[:Q5EQ1Gg049^S6[Q6ZQ1[O2Q1[!xq$4O1n010!s#$20000!#Fa$!u-$:;S6\!u-K;GS6]!sM,g04<SS6^!u@<_O3S6`!uE&`!~H&5!~@$a!~@54=`S6b!sm,Q!sf%c!{5&cQ!}s1!s^,>mS6d!s^4e!tF&eQ!t;'!&t&%Q6Jg04@:S6fO3O1!t'$!se0!uG8\O4O3Q6AQ3SQ!#3k8\O4S6g!#SQ+O!$BM-GQ6C!$d7$1!s6%g04AHS6!$$\$4BSS6i!s{%g04C`S6j!tS;2O2Q6A!x`%Q6[!#459\O4Q6fO2S6k!xr'Q3S!xu1Q!t|$3!t|%Q1\g04DkS6l!y{;!u>&h!s+$!t|,F9S6m!t|Ik!#89%!zQ5!tZ3Q1`!#bD+3QQ1[f0O2S6n!$FZ%tQ5@O1O2O2i2W1cpB012WS6oQ!&t~'4rQ1GO1g04GES6p!{J;3S6q!{v%3Q!uR'qO2!ze$!|1%HRS6r!|1<O2!s$Q!#E/f_!#E/CK!sgA\!#A?$!%{'S2\!#E/$tQ6tp+02Zp+02Yp+02Xp!#@+&!#@;+;p!#@;&7!s:+[p!#B;/!#AeT6!#E/~!#E/9:!#E/B]O!#NE/]!#E+5!uo$!vN2Wp+02Vp!#EJ0!#E+&s!#E+$!#EU<p!#EJv!#E+%;!$P~&!#@%'9Q!#CY8!%Y7$6u!#6l%u!#@H4[Q6?!sc:^O4S6vO1S6w!#84%w!#6a?!sV$xO2S6y!t316EQ6FO1Q6GQ!sv%z!sv&z!#C?+Q!#C:;!s}${!#=d&Q!#C58^!#C54!#e;%6x!uk46LQ!#C$8!t9$|!tk&|Q!#BK-Q!#BF8!tF+6IQ!#BA8!th6R!tJ<}!u&&}!#B</Q!#B78!tJ0U!sHDV!sHDW!sHDX!uXJY!uX<~!uX&~!#AvI^!#Av&Q6[Q6~!#AqHQ!#Al8!tw6!#Ag,!#?A9^O4S70O3S71!u1%71Q!#AW4Q!#AR/!sV%!sI$NQ72Q!{w1!sY+d!sY43!t1&3!#AM4{Q!#AHO_O4S74O3S75!}k@!sN$6O2S77!#AQ:x!#AQ/!#?I1Q!#AB8_!#ABK!tO$8!#AE$79!#AE<76!#?i0!#A@8^!#A@9Q!#A;8!tu479!#A;<!tP3!#A;$!#@d5Q!#@_8^O!wV$:!#@_17:!#@_+Q!#@Z8^!#@ZX!#83F!wE$;O1S7<!zm&<Q77O!#7f:!sQ%=!sQ&=!#7f078!#7LA_!}7476!{X&6!#7LL!u%$>!tQ&>!#7LF_!#7LC_!#7LI!tJ$?!u&&?!#7LF_!#7LC_!#7LC_!#7LC_!#7LC_!#7LI!uX$@!uX&@!#7LI_!#7L-7@!#7L__!#7L@!#5'$A!to&A!#72D!sV$B!yE&B!{C2!zF+!#hZ%75!#6x3!#4K$!#6xL`!#QBC`O4S7CO!#QB:76!#6oU`!#6oK`!#Q3&7D!#6l=C!#6lF_!#6lP!tr47D!#6l=C!#6l`_!#6l$E!#6l2E!#6lC_!#6lT!#PFfcO!#PFBO!sgA`O4O1S7!%N:T`O2O6S7GQ7Gp+02^p+02]p+02\p!#i`&!#KK+!#KH$!s'+!s:$_p!#MK/!#LuT:!#PF~!#PF9>!#PFBa!#47$!vD'a!#PF5!uo$!vN2!#PZ7!#PF%7!%N:$!#Pe3p!#PZ~2@!#PF%?!#PF3!#>T:!%{&$7!#k#%7H!#4}?a!~5%!#>p9!t/9b!t/%I!t/&I!#OoFbO4S7J!#?IAb!#944B!ss<K!#8C%K!#?cL!s^$L!u,&L!#?cFb!#?cCb!#?cI!tJ$M!u&&M!#?cFb!#?cCb!#?cCb!#?cCb!#?cCb!#?cI!uX$N!uX&N!#?cIb!#?c/N!#?c_b!#?c@!#>08!u+$OO3S7P!u1&P!#?}D!sV$Q!y_&Q!|o&7K!|X1!sa+d!sa4R!t9&R!#@?4J!#@?PcO4S7SO3S7T!~F@!sN$UO2S7V!#@H:K!#@HUc!#@HK!tO$W!#@K%X!#@K=U!#@KFb!#@KP!tu47X!#@K=U!#@K`b!#@K$Y!#@K2Y!#@KCb!#@KV!#7]K!'YQ$7Z!zu&Z!#Of1W!#7CAc!|l47U!{,&U!#7%L!xu$[!tQ&[!#7%Fc!#7%Cc!#7%I!tJ$\!u&&\!#7%Fc!#7%Cc!#7%Cc!#7%Cc!#7%Cc!#7%I!uX$]!uX&]!#7%Ic!#7%/]!#7%_c!#7%@!#4X$^!to&^!#6gD!sV$_!yE&_Q7VO!#6_57!$|?%7T!#6M4W!#6MPd!#OfCdO4S7`O!#Of;U!#6DUd!#6DKd!#Of'a!#6A=`!#6AFc!#6AP!tr47a!#6A=`!#6A`c!#6A$b!#6A2b!#6ACc!#6AR!#OdfgO!#OdBS!sgAd!#7A$c!#OdSd!#Od$dQ7dp+02bp+02ap+02`p!#t6&!#Ji+Cp!#Oi&?!s:+cp!#Li/!t\$!#L;O>!#Od~!#Od9B!#OdBe!#45$!vD'e!#Od5!uo$!vN2!#Ox7!#Od&c!#Od$!#y_Fp!#Oxl!#Od%C!#Od/!#>%C!&D1$7e!#67%e!#N`FfO4S7f!#>CAf!#8-4B!ss<g!#7=%g!#>]L!s^$h!u,&h!#>]Ff!#>]Cf!#>]I!tJ$i!u&&i!#>]Ff!#>]Cf!#>]Cf!#>]Cf!#>]Cf!#>]I!uX$j!uX&j!#>]If!#>]/j!#>]_f!#>]@!#=&8!u+$kO3S7l!u1&l!#>wD!sV$m!y_&m!#N`&g!#8B&!#?#0!#N`0!sa$n!t9&n!#?94f!#?9PgO4S7oO3S7p!#???!sN$qO2S7r!#?B:g!#?BUg!#?BK!tO$s!#?E%t!#?E=q!#?EFf!#?EP!tu47t!#?E=q!#?E`f!#?E$u!#?E2u!#?ECf!#?ET!{u$7s!#6WAg!|$47q!zA&q!#6=L!x1$v!{\&v!#6=Fg!#6=Cg!#6=I!tJ$w!u&&w!#6=Fg!#6=Cg!#6=Cg!#6=Cg!#6=Cg!#6=I!uX$!$3`%7x!#6=Ig!#6=/x!#6=_g!#6=@!#3l$y!to&y!#5{D!sV$!$76%7zQ7rO!#5s57p!sw&p!#5a4s!#5aPh!#MtChO4S7!vv$!#5X8q!#5XUh!#5XKh!#Mt'|!#5U={!#5UFg!#5UP!tr47|!#5U={!#5U`g!#5U$}!#5U2}!#5UCg!#5UP!#MrfkO!#MrBW!sgAhO4O1S7~!#MrShO2O6S80Q8!s5$fp+02ep+02dp!#qb&!#Hw+Gp!#Mw&C!s:+gp!#Jw/!#JITB!#Mr~!#Mr9F!#MrBi!#43$!vD'i!#Mr5!uo$!vN2!#N-7!#Mr&~!#Mr$!#w3Fp!#N-l!#Mr%G!#Mr%!#M0;i!#98-!#=T7j!#7?4B!sN:S8!$?1%81!#=nL!s^$!sQ$NQ82!#=nFj!#=nCj!#=nI!tJ$!$@&%83!#=nFj!#=nCj!#=nCj!#=nCj!#=nCj!#=nI!uX$4!uX&4!#=nIj!#=n-84!#=n_j!#=n@!#<;8!u+$5O3S8!$<5%86!#>0C!sV%7!y_&7!#<y%8!#7y%!s^'!#M,7!sa%!$o'%88!#>J31!wk;!#>aPkO4S89O3S8:!#>g?!sN$;O2S8<!#>j981!#>jUk!#>jK!tO$=!#>m$8>!#>m<8;!#>mFj!#>mP!tu48>!#>m<!tP3!#>mRjO4O3S8?!#>m18?!#>mCj!#>mR!#6a=k!|248;!zK&;!#6GL!w|$!$tR%8@!#6GFk!#6GCk!#6GI!tJ$!$@J%8A!#6GFk!#6GCk!#6GCk!#6GCk!#6GCk!#6GI!uX$B!uX&B!#6GIk!#6G/B!#6G_k!#6G@!#3_$!$wq%8C!#6,D!sV$D!yE&DQ8<O!#5}58:!sw&:!#5k3!#3#$!#5TLl!#M7ClO4S8EO!#M7:8;!#5KUl!#5KKl!#M7&8F!#5H=E!#5HFk!#5HP!tr48F!#5H=E!#5H`k!#5H$G!#5H2G!#5HCk!#5HN!#M5foO!#M5B!%6MAlO4O1S8H!#M5Sl!#M5$IQ8Ip+02jp+02ip+02hp!#o3&!#H:+Kp!#M:&G!s:+kp!#J:/!#IdTF!#M5~!#M59J!#M5Bm!#41$!vD'm!#M55!uo$!vN2!#MI7!#M5%8H!#M5$!#t\Fp!#MIl!#M5%K!#M5+!#=08m!#6s4!#4i7nO4S8J!#6&%J!#=JL!s^$K!#7'%K!#=JFn!#=JCn!#=JI!tJ$L!u&&L!#=JFn!#=JCn!#=JCn!#=JCn!#=JCn!#=JI!uX$!$E-%8M!#=JIn!#=J/M!#=J_n!#=J@!#;o8!u+$NO3S8O!u1&O!#=dD!sV$P!y_&P!#Lk&J!#73&!#Lk>!sa$Q!t9&Q!#LkIn!#LkRoO4S8RO3S8S!#>C?!sN$TO2S8U!#>F:J!#>FUo!#>FK!tO$V!#>I%W!#>I=T!#>IFn!#>IP!tu48W!#>I=T!#>I`n!#>I$X!#>I2X!#>ICn!#>IP!#E#-!$:-%8T!#5{L!wX$Y!{B&Y!#5{Fo!#5{Co!#5{I!tJ$!%:z%8Z!#5{Fo!#5{Co!#5{Co!#5{Co!#5{Co!#5{I!uX$[!uX&[!#5{Io!#5{/[!#5{_o!#5{@!#3;$!$Eq%8\!#5aD!sV$]!yE&]Q8UO!#5Y58!%C6%8S!#LG4V!#50O30!#LGB30O4S8^O!#LG;T!#5#T!tD$!#5#G30!#LG'_!#4|=^!#4|Fo!#4|O!tr58_!#4|=^!#4|`o!#4|$`!#4|2`!#4|Co!#4|L!#LEe33O!#LEB_!sgA0O4O1S8a!#LER30!#LE$bQ8bp+02np+02mp+02lp!#m^&!#GJ+Op!#LJ&K!s:+op!#IJ/!#HtTJ!#LE~!#LE9N!#LEA31!#4/$!vD'1!#LE5!uo$!vN2!#LY7!#LE&a!#LE$!#s/Fp!#LYl!#LE%O!$j-3B!un:S8c!#5^%c!#<~K32O4S8d!#6_%d!#<~E32!#<~B!sH,1!#<~?!tJ%!%M;%8e!#<~E!tJ1U!sHDV!sHDW!sHDX!uXJY!uX<f!uX&f!#<~H32!#<~/f!#<~^!tw7!#K{C!u+%gO3S8h!u1&h!#=@D!sV$i!y_&i!#<1?!t-$j!#7'&!#L=>!s{$k!tS&k!#L=H!v^$!#>3O3O4S8lO3S8m!u-@!sN$nO2S8o!#><:j!#><U3!#><K!tO$p!#>?%q!#>?=n!#>?E!vF$!#>?M!tu48q!#>?=n!#>?_!zv$3S8r!#>?2r!#>?B32!#>?N!#5uC!w8$s!{<&s!#5uF3!#5uC3!#5uI!tJ$t!{c&t!#5uF3!#5uC3!#5uC3!#5uC3!#5uC3!#5uI!uX$!%Nv%8u!#5uI3!#5u/u!#5u_3!#5u@!~s%v!to&v!#5[D!sV$!%PW%8wQ8oO!#5958m!sw&m!#Ku4p!#4hP4!#KuC4O4S8xO!#Ku;n!#4_U4!#4_K4!#Ku'y!#4\=x!#4\F3!#4\P!tr48y!#4\=x!#4\`3!#4\$z!#4\2z!#4\C3!#4\J!#Ksf7O!#KsBc!sgA4O4O1S8!+B=S34!#Ks$|Q8|p+032p+031p+030p!#lD&!#Fx+Sp!#Kx&O!s:'33p!#Hx/!#HJTN!#Ks~!#Ks9R!#KsB5!#4,$!vD'5!#Ks4!uo$!vN3!#L/7!#Ks&!+Bg$!#qmGp!#L/l!#Ks%S!$f=0!#<D:5O4S8}!#5}%}!#<DF6!#<DC6!#<DI6O4S8!%Z?%8~!#<DF6!#<DC6!#<DC6!#<DC6!#<DC6!#<DI6O4S9!&=d%90!#<DI6!#<D-90!#<D_6!#<D@!#:i8!u+$1O3S92!u1&2!#<^C!sV%!&T_%9!#;O@!t-$4!#6K&!#K;=!s{%!%MA%95!#K;I6!#K;R7O4S96O3S97!u-@!sN$8O2S99!#=Z994!#=ZU7!#=ZK!tO$:!#=]$9;!#=]<98!#=]F6!#=]P!tu49;!#=]<!tP3!#=]R6O4O3S9<!#=]19<!#=]C6!#=]L!#5;=7!#5;C7!#5;I!wz$=!{%&=!#5;F7!#5;C7!#5;C7!#5;C7!#5;C7!#5;I!uX$>!uX&>!#5;I7!#5;/>!#5;_7!#5;@!~9%!%_'%9?!#4yD!sV$!$C8%9@Q99O!#4W597!sw&7!#4E3!}Y%!#4-L8!#JYC8O4S9AO!#JY:98!#3}U8!#3}K8!#JY&9B!#3z=A!#3zF7!#3zP!tr49B!#3z=A!#3z`7!#3z$C!#3z2C!#3zC7!#3zH!#JWf;O!#JWBg!sgA8O4O1S9D!#JWS8O2O6S9EQ9Ep+036p+035p+034p!#jV&!#E\+Wp!#J\&S!s:'37p!#G\/!#G-TR!#JW~!#JW9V!#JWB9!#4'$!vD'9!#JW57!vN5!#Jk8!#JW%9D!#JW$!#p#Fp!#Jkl!#JW%W!$<k,P!uh>!#;b=:!#;bI:O4S9F!#6F%F!#;bF:!#;bC:!#;bC:!#;bC:!#;bC:!#;bI!uX$G!uX&G!#;bI:!#;b/G!#;b_:!#;b@!#:/8!u+$HO3S9I!u1&I!#;|D!sV$!'5T%9J!#:m?!t-$!%VyF!s{%!$AC%9L!#IwI:!#IwR;O4S9MO3S9N!u-@!sN$OO2S9P!#<x:!%W8U3;!#<xK!tO$Q!#<{%R!#<{=O!#<{F:!#<{P!tu49R!#<{=O!#<{`:!#<{$S!#<{2S!#<{C:!#<{J!#4o=;!#4oI!wV$!$<%%9T!#4oF;!#4oC;!#4oC;!#4oC;!#4oC;!#4oI!uX$!%Y'%9U!#4oI;!#4o/U!#4o_;!#4o@!}m%V!to&V!#4UD!sV$W!#4U%WQ9PO!#IS6!%g:%9N!#IS4Q!#3bP<!#ISC<O4S9XO!#IS;O!#3YU<!#3YK<!#IS'Y!#3V=X!#3VF;!#3VP!tr49Y!#3V=X!#3V`;!#3V$Z!#3V2Z!#3VC;!#3VF!#IQf?O!#IQB!'+i@!vo$1S9[!#IQS<!#IQ$\Q9\p+03:p+039p+038p!#h4&!#DV+[p!#IV&W!s:'3;p!#FV-!#F$UV!#IQ~!#IQ9Z!#IQB=!#4%$!vD'=!#IQ5;!vN5!#Ie8!#IQ&[O2p!#m]Ip!#Iel!#IQ%[!#IQ,Q!uh>!#;>C>O4S9!%f3%9]!#;>F>!#;>C>!#;>C>!#;>C>!#;>C>!#;>I!uX$!%ft%9^!#;>I>!#;>/^!#;>_>!#;>@!#9c8!u+$_O3S9!&dW%9`!#;XD!sV$a!#;X%a!#:I?!t-$b!#5I&!#I/>!s{$!$@S%9c!#I/I>!#I/R?O4S9dO3S9e!u-@!sN$fO2S9g!#<T:b!#<TU?!#<TK!tO$h!#<W%i!#<W=f!#<WF>!#<WP!tu49i!#<W=f!#<W`>!#<W$j!#<W2j!#<WC>!#<WH!#4KC!w2$!$?P%9k!#4KF?!#4KC?!#4KC?!#4KC?!#4KC?!#4KI!uX$!%\H%9l!#4KI?!#4K/l!#4K_?!#4K@!}I%!$5r%9m!#41D!sV$n!#41%nQ9gO!#Hc6!$J~%9!&q;4!|i%!#3>L@!#HcC@O4S9oO!#Hc;f!#35U@!#35K@!#Hc'p!#32=o!#32F?!#32P!tr49p!#32=o!#32`?!#32$!&pA29q!#32C?!#32D!#HafCO!#HaB!,r0@!vm$1S9r!#HaS@!#Ha$sQ9sp+03>p+03=p+03<p!#f>&!#Cf+_p!#Hf&[!s:'3?p!#Ef-!#E8UZ!#Ha~!#Ha9!,rxB3AO!#Ha/A!#Ha5?!vN5!#Hu8!#Ha&r!#Ha$!#kgFp!#Hul!#Ha%_!$[Z3R!un:S9!$J_%9!$J_GB!#:rCB!#:rCB!#:rCB!#:rCB!#:rIBO4S9!$J_%9!$J_JB!#:r/!$J_`BO!#H?U!u+$vO3S9!%gm%9w!#;4D!sV$x!#;4%x!#9}?!t-$yO!#A1/!#H?8!s{$z!tS&z!#H?IB!#H?RCO4S9{O3S9|!u-@!sN$}O2S9~!#<0:y!#<0UC!#<0KCO4S:0!#<3$:1!#<3=}!#<3FB!#<3P!tu4:1!#<3=}!#<3`BO4O3S:2!#<31:2!#<3CB!#<3F!#3i=C!#3iCC!#3iCC!#3iCC!#3iCC!#3iI!y&$!%[]%:3!#3iIC!#3i-:3!#3i_C!#3i@!|g$:!%Zt%:4!#3OD!sV$5!#3O$:5Q9~O!#G]6!'ZG%9|!~s4!|/%!~\MD!#G]CDO4S:6O!#G];}!~SVD!~SLD!#G]&:7!~P=:!&w?F!xe$!~PN!tr4:7!~P=:!&w?`!y]$3S:8!~P38!~PDC!~PC!#G[fGO!#G[A33!sgADO4O1S:9!#G[SDO2O6S::Q::p+03Bp+03Ap+03@p!#dH&!#B`+cp!#G`&_!s:'3Cp!#D`/!#D2T^!#G[~!#G[9!-5KB3EO!#G[/E!#G[5C!vN5!#Go8!#G[%:9!#G[$!#iqFp!#Gol!#G[%c!#i>,T!uh>!#:8=F!#:8CF!#:8CF!#:8CF!#:8IFO4S:!%aR%:;!#:8IF!#:8/;!#:8_FO!#F{U!u+$<O3S:!$Kf%:=!#:RC!sV%!'%D%:>!#9C?!t-$!+}K-!#F{:!s{%!&~C%:@!#F{IF!#F{RGO4S:AO3S:B!u-@!sN$CO2S:D!#;N9:?!#;NUG!#;NK!tO$E!#;Q%!%^5=:!&{|F!vF$!#;QM!tu4:!%^5=:!&{|`!zv$3S:!%^52:!%^5C!{X%O!#;Q?!#3E=G!#3ECG!#3ECG!#3ECG!#3EI!x^$H!{e&H!#3EIG!#3E/H!#3E_G!#3E@!|C%!$>J%:!$>JD!sV%!$>J%:JQ:!'Yb6Q:!%k}%:B!#FW4E!~8QH!#FWCHO4S:KO!#FW::C!~/VH!~/LH!#FW'L!~+>K!~+GG!~+Q!tr4:L!~+>K!~+aG!~+%M!~+3M!~+DG!~+A!#FUfK!#FUC7!sgAH!#FU$!,BTS3H!#FU$OQ:Op+03Fp+03Ep+03Dp!#b<&!#AZ+gp!#FZ&c!s:'3Gp!#CZ/!#C+Tb!#FU~!#FU9!-N^B3I!#FU0I!#FU5!uo$!vN1!#Fi8!#FU&!,BT$!#geGp!#Fil!#FU%g!#FU,U!uh>!#9l=J!#9lCJ!#9lCJ!#9lIJO4S:!'#$%:P!#9lIJ!#9l/P!#9l_J!#F3V!u+$QO3S:!'#x%:R!#:-D!sV$S!#:-%!%co?!t-%T!#3}&!#F3>!s{$!$GA%:U!#F3IJ!#F3RKO4S:VO3S:W!u-@!sN$XO2S:Y!#;&:!%WvVK!#;&K!tO$Z!#;,%[!#;,=!$DzGJ!#;,P!tu4:[!#;,=!$DzaJ!#;,$\!#;,2\!#;,CJ!#;,B!~y>K!~yDK!~yDK!~yJ!x:$!$=v%:!&}'I3K!~y0!&}'_!tw7!#Eg/!{w$!$=5%:!&}'D!sV%!&}'%:_Q:YO!#Eg6W!sw&W!#Eg4Z!}lQL!#EgCLO4S:!&}'<:X!}cVL!}cLL!#Eg'!&}'=:!&}'F!xe$!}`N!tr4:!&}'=:!&}'`!y]$3S:!&}'2:!&}'C!#D\'!}^:!#EedO!#EeC;!sgAL!#Ee$!&|oS3L!#Ee$dQ:dp+03Jp+03Ip+03Hp!#`F&!#@j+kp!#Ej&g!s:'3Kp!#Bj/!#B<S2f!#Ee~!#Ee9!-fuB3M!#Ee0M!#Ee5!uo$!vN1!#Ey8!#Ee&!&|o$!#eoGp!#Eyl!#Ee%k!#Ee,V!uh>!#9H=N!#9HCN!#9HINO4S:!$=W%:e!#9HIN!#9H/e!#9H_N!#ECV!u+$fO3S:!&~W%:g!#9bD!sV$!&~O%:h!#8S?!t-$i!#3[&!#EC>!s{$!&{N%:j!#ECIN!#ECROO4S:kO3S:l!u-@!sN$mO2S:n!#:^:i!#:^UO!#:^K!tO$o!#:a%!$AZ=:m!#:aFN!#:aP!tu4:!$AZ=!tP3!#:aRN!#:a$!$AZ2:!$AZDN!#:a@!~U>O!~UDO!~UJ!wn$r!zu&r!~UJO!~U0r!~U`O!#DwA!{S$s!to&s!~;E!sV$t!~;&tQ:nO!#Dw6!$NZ%:l!#Dw4o!}HQP!#DwCPO4S:uO!#Dw;m!}?VP!}?LP!#Dw'v!}<>u!}<GO!}<Q!tr4:v!}<>u!}<aO!}<%w!}<3w!}<DO!}<=!#DufS!#DuC?!sgA!+o{$:x!#DuSP!#Du$yQ:yp+03Np+03Mp+03Lp!#^f&!#?z+o!#Dz'k!s:'3Op!#Az/!#ALS2j!#Du~!#Du9!-~2B3Q!#Du0Q!#Du5!uo$!vN1!#E18!#Du&x!#Du$!#d7Fp!#E1l!#Du%o!#Du,W!uh>!#8|=R!#8|IRO4S:!$FB%:z!#8|IR!#8|/z!#8|_R!#DSV!u+${O3S:!$<X%:|!#9>D!sV$!%^v%:}!#8/?!t-$~!#39&!#DS>{O3S;!%[u%;0!#DSIR!#DSRSO4S;1O3S;2!u-@!sN$3O2S;4!#:::~!#::US!#::K!tO$5!#:=$;6!#:=<;3!#:=FR!#:=P!tu4;6!#:=<!tP3!#:=RRO4O3S;7!#:=1;7!#:=CR!#:=>!~1>S!~1J!wJ$!&w%%;8!~1JS!~1/;8!~1`S!~1A!{/%9!to&9!}oD!sV%:!}o%;:Q;4!}M7;2!sw&2!};4!zO%!||MT!#D/CTO4S;;O!#D/:;3!|sVT!|sLT!#D/&;<!|p>!&yHF!xe$!|pN!tr4;<!|p>!&yH`!y]$3S;=!|p3=!|pDS!|p;!#D,fW!#D,CC!sgA!+z9$;>!#D,STO2O6S;?Q;?p+03Rp+03Qp+03Pp!#]-%!#?2,3!#D2'o!s:+!tM$!#A2+!#@\S2n!#D,~!#D,832!#D,BU!#D,0U!#D,5!sN$!vN2!#DA7!#D,%;>!#D,$!#bWFp!#DAl!#D,$33!#D,,X!uh>!#8XCVO4S;!$C&%;!+BGI3V!#8X/!+BG_3V!#CcV!u+$AO3S;!$9d%;B!#8rD!sV$C!#8r%C!#7c?!t-$D!~o'!#Cc=!s{%E!tS&E!#CcIV!#CcRWO4S;FO3S;G!u-@!sN$HO2S;I!#9n:D!#9nUW!#9nK!tO$J!#9q%K!#9q=H!#9qFV!#9qP!tu4;K!#9q=H!#9q`V!#9q$L!#9q2L!#9qCV!#9q<!}eD!v~$!&ps%;!&psI3W!}e0!&ps_!#:y$!}e=!zc%!%M~%;N!}KE!sV$!,dJ%;OQ;I!}%7;!%_R%;G!#C?4!+3mP3X!#C?CXO4S;PO!#C?;H!|OVX!|OLX!#C?'Q!|L>P!|LGW!|LQ!tr4;Q!|L>P!|LaW!|L%R!|L3R!|LDW!|L9!#C=f[!#C=CG!sgAX!#C=$S!#C=SX!#C=$TQ;Tp+03Vp+03Up+03!s5$4p!#>B/7p!#[]&3!s:+Wp!#@B/!#?lT2!#C=~!#C=96!#C=BY!#C=0Y!#C=5!uo$!vN2!sb$!#CQ2!#C=&S!#C=$!#`wFp!#CQl!#C=%7!%,-3Y!un:S;!$?j%;!%`,JZ!#84-!s~9ZO!'P,_3Z!#C2VZO4S;VO3S;!$7/%;W!#8eD!sV$X!#8e%X!#7V?!t-$YO!#C2E!s{$!&yU%;Z!#C2IZ!#C2R[O4S;[O3S;\!u-@!sN$]O2S;^!#9a:Y!#9aU[!#9aK!tO$_!#9d%`!#9d=]!#9dFZ!#9dP!tu4;`!#9d=]!#9d`Z!#9d$a!#9d2a!#9dCZ!#9d:!}BA[!}BE[!}Bb[!#BgA!z@$b!{S&b!}$E!sV$!,;O%;cQ;^!|^7;!&~X%;\!#Bg4_!|5Q!,;3C3\O4S;dO!#Bg;]!|+V!,:|K3!,:|';e!|%>d!|%G[!|%Q!tr4;e!|%>d!|%a!,:>$;f!|%3f!|%D!,:97!#Bef!,9qC3!,9q@!v_$1S;g!#BeS!,9q$;hQ;h!~[$p+03Yp+03Xp!#Z-&!#=j+;p!#Bj&7!s:+[p!#?j/!#?<T!,9q~!,9q93!,9qB3!,9q03!,9q5!uo%!vN2!#By7!#Be&g!#Be$!#_WFp!#Byl!#Be%!,9q'!#7i=]!#7iD]!#7ia!,2$V3^O4S;iO3S;!$>v%;j!#8'D!sV$k!#8'%k!#6t?!t-$lO!#B,E!s{$!%[U%;m!#B,I^!#B,R_O4S;nO3S;o!u-@!sN$pO2S;q!#9#:l!#9#U!,2aK!tO%r!#9&%s!#9&=p!#9&F!,2aP!tu5;s!#9&=p!#9&`!,2a$;t!#9&2t!#9&C!,2a7!|2@!,&fA!y0%!%Po%;u!{pE!sV$!+9O%;vQ;q!{N7;o!sw&o!#@u4r!z}Q!,&fC3`O4S;wO!#@u;p!ztV!,&fK3!,&f';x!zq>w!zqG!,&fP!tr5;x!zq>w!zqa!,&f$;y!zq3y!zqD!,&f5!#@sf!,&FC3!,&F@!v]$1S;z!#@sS!,&F$;{Q;{!}I$p+03]p+03\p!#Wd&!#;x+!#;u$!s'+!s:$_p!#=x/!#=JT!,&F~!,&F93!,&FB3!,&F03a!#@s5!uo$!vN2!#A/7!#@s&z!#@s$!#]5Fp!#A/l!#@s%?!#xq,\!uh>!#?ePbO4S;|O3S;!,OL%;}!#6sD!sV$~!#6s%~!#5d?bO4S<0O!#?eE|O3S<!+41%<1!#?eIb!#?eRcO4S<2O3S<!#7l@!sN$4O2S<5!#7o9<0!#7oU!+z5K!tO%6!#7r$<!%S/=<4!#7rF!+z5P!tu5<!%S/=!tP3!#7rR!+z5$<!%S/2<!%S/D!+z55!{f=!xd%!$9:%<!$9:D!sV%!$9:%<:Q<5!{&7<!%]@%<!,R{4!x+%!zYM!+rAC3dO4S<!$9:<<!&tFV!+rAK3!+rA'<!$9:=<!$9:G!+rAP!tr5<!$9:=<!$9:a!+rA$<!$9:2<!$9:D!+rA3!#??f!+qyC3S!sgA!+qy$<!$92T!+qy$<?Q<?!|{$p+03ap+03`p!#T>&!#:D+Cp!#?D&?!s:+cp!#<D/!t\$!#;nO!+qy~!+qy93!+qyB3!+qy03!+qy5!uo%!vN2!#?S7!#??%<!$92%!#YgFp!#?Sl!#??%C!#ts3!#>uDe!|3%!$8w%<@!#6LC!sm9fO4S<AO3S<!,Ri%<!%Tb@!sV$CO!#?4D!s{%D!tm&D!#?4If!#?4RgO4S<EO3S<F!u-@!sN$GO2S<H!#7b:!%KaV!+jaK!tO%I!#7e%J!#7e=G!#7eF!+jaP!tu5<J!#7e=G!#7e`!+ja$<K!#7e2K!#7eC!+ja3!{4=!xb%!,H?%<LQ<H!zP7<!&o[%<F!#>Z4I!z#Q!+c#C3hO4S<MO!#>Z;G!yvV!+c#K3!+c#'<N!ys>M!ysG!+c#P!tr5<N!ys>M!ysa!+c#$<O!ys3O!ysD!+c#1!#>Xf!+b_C3!+b_@!vY$1S<P!#>XS!+b_$<QQ<Q!|G$p+03ep+03dp!#Q{&!#9]+Gp!#>]&C!s:+gp!#;]/!#;/T!+b_~!+b_93!+b_B3!+b_03!+b_5!uo%!vN2!#>l7!#>X&P!#>X$!#WLFp!#>ll!#>X%G!#>X3!#=iDi!|1%R!#5r%R!#4c?i!}s%!#=cA!t79!+UT$<!+#1%<S!#=zI!+[?R!|u$3S<!,Q<?3kO4S<U!#6|;!s[9jO!#NoV!+[PK!tc%!+5c%<!+5c=<!,QPF3!+[PP!tu5<!+5c=<!,QP`!xz'!+5c2<!+5cC3!+[P1!#=Y3!&xE%<!,HP4<!+-$Q!+SIC3lO4S<Y!y[<<!,HPU3!+SIK3!+SI'<Z!yA>Y!yAG!+SIP!tr5<Z!yA>Y!yAa!~,&[!yA3[!yAD!+SI/!#=Wf!+S%C3!+S%@!vW$1S<\!#=WS!+S%$<]Q<]!{k$p+03ip+03hp!#P;&!#8\+Kp!#=\&G!s:+kp!#:\/!#:-T!+S%~!+S%93!+S%B3!+S%03!+S%5!uo%!vN2!#=k7!#=W&\!#=W$!#UdFp!#=kl!#=W%K!#=W,!#<IMm!|2%!%Yp%<^!#<IIm!#<IRn!#5iCnO4S<_!#5i<_!#5iU!+JlK3o!#5i'!$G5=!u/9oO4S<a!#6'F!+K'P!u45<!$GO=!tP3!#6'R!+K'$<!%YP2<!%YPD!+K'/!wz1a!wzU4!+AgK4!+Ag'<c!wzR40O4S<!$CHG!+B%P!u45<c!wz>!$CHa!+B%$<e!wz3e!wzD!+B%,!#:}e4!+AaC3!+Aa@!vU$1S<f!#:}R4!+Aa$<gQ<g!zJ$p+03mp+03lp!#L`&!#6&+Op!#;&&K!s:+op!#8&/!#7TT!+Aa~!+Aa93!+AaB4!+Aa041!#:}5!uo$!vN2!#;97!#:}&f!#:}$!#R1Fp!#;9l!#:}%!+Aa'!#M~?41!#M~V42!#3yK!+9v%2!#3vR!t0%!#3sB4!+7]P4!+9TK43!u-'!#4:;!u-93!u-3!#4QQ!uo$3S<h!#4Q2h!#4QB4!+8;,!vO=!+,PP4!+/DK44!vOZ4!vOc!+--$<i!vO3i!vOD!+--'!#7xf!+,fC3!+,f@!v#$1S<j!#7xS4!#7x$kQ<k!xu$p+041p+040p!#G%&!~},Sp!#7}&O!s:'43p!#4}/!#4OT!+,f~!+,f93!+,fB4!+,f04!+,f5!uo$!vN3!#847!#7x&j!#7x$!#LRFp!#84l!#7x%!+,f&!~795!~7Q6!~7L6!~7Z6!~7c!'z`$<l!~73l!~7D!'z`'!tEW!'o'$<m!tE3m!tED!~a&!#3Tf!'ncC3!'nc@4!'nc$<n!#3TS!'nc$<oQ<o!vi$!yr$p+044p!#?X&!zY,!zh$S!s'+U!u|$!|Y1!|'U!'nc~!'nc93!'ncB4!'nc04!'nc5!uo%!vN1!#3h8!#3T&n!#3T$!#E%Fp!#3hl!#3T%!'nc&!|,S9O4O3!|&2!saJ:!sa$!|TC!'b\%!t/W;!t/H!'^N%!}[e?!|r%pO2S<q!}a>!'Vs@4!'Vs$<!'58S4!'Vs$<sQ<s!vW$!we$p+048p!#9A&!xf,!xu$W!s'+Y!v$$p!zf/!z8V!'Vs~!'Vs93!'VsB4!'Vs04!'Vs5!uo%!vN1!}u9!}a'!'58$!#>jGp!}um!}a&!'Vs&!{uS=!{uH!'S,%!2Z9:!tO%!#:$$120Q1V!tD$bO1S<tf1!zsTAO2S<uO6S<vO3!t<'!3$o0!xF:B!|6%wQ5yO4!tm/]O2O3S<x!#?Q$p+03BQ1VQ<tQ29!tx&!1piS4?!|k%zO3!sr&!sjV@O2S<{O6S<|O3g04I`S<}!sr&<t!vf%p-0f0Q4^g035VS<~i2X1ln10112X!#B@$2!#BJ$0i2Y1e!wL$Yg02ceS=0Q<vf0O6Q<~g04J<S=1Q<xf0O2i2Z2H!/nk$Zi2[1H!s^$[f0O!/rX$[Q1bQ<t!wF;!3,2,1!#Ur$g!s814S=2!wI/`O2O3!y[Ab!y[,f1!vt+4dQ1bf3f!se$!v}RGO2S=3!2a9$!ss-4f3!ssV!&\Q$=4O3g02W:S=5!wo$t!wo+Q<tf0f5f0i2\1p!wh212\12X!wc%!tU&5f4!tUVIO2S=6O6!xE$!uL$f4g04J[S=7!spG!sj%6O3Q!u7%!xU%!u7%1bf0f7f1!u2E6f5!u2VJO2O6f1!u/%1bf6Q1e!yM+!~3:JO4!~-$!x2%1bf7!s[FKO4S=8!s^&!$z:%bf8!s`FLO4S=9!s`&g01[kS=:!v:$!saDMO4S=;!#4'%b!wb&9Q!w]MNO6O3S=<!|+&!|O1jO2S==!|RClO2S=>!|U'S=?f;!#6CQ!%zI$!u;$!so%112Z!s+$!0J%%!t%$\!uU&8!uUNMO6!wS$=<Q=:Q<t!saNOO6!#4;G!wlFP!yf&S=@!#4g2Q!s9$!#90/k!#4eDmO2S=A!#4h0!w6NR!w6-A!w63012X!ulhOO4S=B!uo&C!uo5C!uo$!yv-=?!weNP!xH$1i2]2H!0Bv$]i2^2H!#9A$^f:f0!0'?%]!s8$Zf9!s8+Z!#9o-2!s00!sd&0f2!0Pf%12^!sf%!sZ%!v>%i2_1x!s1$_f3f2f1f0O4n2002!#4q$0002014112_!s7+!yc$!{#$0Q<|!wxR!0}R$=D!#?M3\!#Wu+!x%&<zO1f0Q3pQ<tQ<|O2!uQ'!t?2Q<p!st4ZO2O3g01ccS=EQ1Up+03_O1p+03RO2g01e3S=F!s?,O1Q=E!#H2~!#H2-^p+03`Q=DQ<uOBS=Gp!%Oy$Q=FQ=G!tY&!3HU[p!#F_&!#Fs+!,7YS4BO!1Y~$4@p+04>!u+$O@S=Hp!#F/$!ty$H!ty&R!tF+!uP$bO3S=Ip!%Uc$!sO$IO1g01f=Q4d!x#0!11r,4BO2S=JQ5LO2Q=JO4Q29Q1dO1S=KO3S=Lp+03c!x%$glS=MQ!s8&!s=%3g01i!1[c%3d!sL$jIS=N!s8'!s=%3g01kU!s:&e!ty$!tN,DO2S=OQ!0X5&!s%slO1S=P!/an'=Q!s1,R!s1,SO!/b?2=T!s95Up!0s6%leS=V!0tz$3bQ1OQ=OQ3hQ=UO1S=WO2S=!%Q/$!sF/5=O2S=YO2Q3n!wM&1NQ1Gf!},%_!s4%!0T3$mPQ1N!~r$2O1i2`1y!sJ$`!sP%S=Zp!#M|&b!0Ev$!xm%2Q=XQ=YQ3q!t/'!s%/O!t;0!s19O!y7'p!tW&nS=[!te+nQS=\!0QI$0O2O4O2i2a1m!sc$ai2b1!3MQ$bQ=!v0%pQ1GQ=OO2Q=WQ5=g01o5S=]!0HV0hQ3h!t];l!0n\&hf0O1O2!uv'^Q=UQ5=!0Hj&!vx$_O<S=`OBO<!0LF93aO2O2S=a!0LF83dO1O2S=b!0I-X4F!#H8$cO2S=dO2S=!-Vp%3hQ=aO1S=f!0LF%=bO1S=g!s1$!|v$hO2S=iO2S=j!0LF8=aQ=f!vm'fO2Q=eQ=i!0LFJ=bQ=g!sd'gO2Q=dQ=h!s7'hO!0LF&3@O4Q=j!0LFy4!&b<$=kO2S=lO1!$9Q%3hQ=lO!0LFi40!xP%m!t,0mO!0LFA45!xh%n!s]0n!s]%XQ3SQ5zO2S=oQ!0hF'5!&?s%1!,SG$!#<,$S=p!s/'q!0ga%!0h1$5z!0h1+!{%$5S=r!0h'/!sk,!0h'%=s!tI'!{C$t!tI-=!tI+6a!tI,u!s/'v!tI1=!tI5w!tI0!sk,!tI'x!tI&6!tI$y!tI,6!tI->!tI,z!s/'{!tI06!tI6|!tI1>!tI3}!0PW4f4Q4!|@$~Q=zf7!s3%>0Q=uf:!s3&1Q=p!{e&!0Pg%Q!0Pb1vf1!0OU+S>2!0OVA!0O:G:Q!0cE'!0Mb$!1Ds%2S>!0eb&S>4!0L'I:!sn$9Q1GQ>3Q5>!0fM'!0L4H!~^'NQ3=f0!0aU$!tX$5Q1Nf1Q1Of!#^o$!w70!0K\%f!10T+4cO2S>6p+04Ap+02]O!0Jw$<i2c!0K0$4!#Yu$ci2d!0KA%!0`M$di2e!s7&!tt%e!s+$!0KR$!0K^%i2f!sI&!0`T$!0dy$ei2g!s=&!uP%g!sw'h!s=&!0af$!0b[$c!s+$!0LK~!0LK,O4!3SM$!1K3&!#@K&=XO4Q3ZQ4r!1I8$>7Q>7g01oZS>!#AD&fQ1O!vv,EO2Q=WO2S>9Q4dQ2:g0225S>:Q=Uf0O!%pJ'O3S>;O4i2i4junk!xL$i!#xB&!tU+fp+03cQ>9!tU%!tM$Q!tH+g!tH0F!tH&Q>;O4!sv'!#m>P=8!#w\@4!';#@4!';#$><Q=4Q=4!tc$!v2$p+04Dp!#DV&!#gp+gp!#E8'!s:'4Gp!#G;&?p!#tDNp!#iB&!':I~!':I93!':IB4!2e8$>=Q=6!#l<+g01`;S>>g01aES>?!uu+!vT14Cp+04Bp!}b&!v;&!#lI%>!1gh$4>p+04=p+04!#m8Pp!#m,NOOp+03i!tI&2?O2S>@p+03hQ3XQ1;O1S>A!xG$g01bOS>BQ1LO1O7!#ln$!{<'h!x[$!z{0G!z{&!{N8j!sQ0I!{N8!s\5k!s\0J!s\5!|&RB!|&B!&}D'=9O1S>CQ=kQ=k!tJ$!u,$p+04H!uu+!#pq+!vy$g!s'+ip+04Kp!xj0!x<T3!&|O~!&|O93!&|O,=;!#tq-!&|80>>Q!{Q%!u[$!v:1!{e9!{Q'C!{Q%!{p3p!{ew!{Q%mQ!{F%lQ!{>%kQ!{91!z-/m!z-0L!z-/!#Ko/==O2S>D!#Kc9m!#??$E!#HKYOO!1DW$>FO2S>G!#K`'>DO1S>H!#K`%>EO1S>I!s1$FO1S>JO2S>KO2S>L!#K`8>DQ>H!#Ji%>HO2Q>GQ>K!#K`J>EQ>I!sd'IO2Q>FQ>J!s7'J!#K`+IO4Q>L!#K`zUO2S>M!v>%N!#Iz->N!#K`k9O2O2S>O!t,0OO1S>P!#KcA>!xh%Q!s`0QO1S>RO2Q=oQ=qQ=rQ=sQ=tQ=vQ=wQ=xQ=yQ={Q=|Q!#Gy6Q=~Q=zQ>0Q=uQ!#Gd'!#Ga3u!#um$2S>S!#GV+!#G?H1!s/$LO2S>TO3S>Ug023BS>V!0lU&:!#Fb-!#F`@!yU$V!yX$=f0!s|&WQ1Of0!#FQ$!#hM$9!#FE-lO2S>X!#c>%<!s+$!#Dg$d!s+$!#Er5!s+$f!sD-g!sV-!#EQ~!#EQ9!ui+!uK,MO2S>Y!#`8$1OQ>Y!uu&Q=!#Iv$!#3m,NO2S>Z!#P:$1G!#4;'40f0!#EU$Q!#EP$3!#EP-O4i2j1z!w<$jf1Q3=Q>Z!w6&[f0O6!#5'+oQ>[!so02!so1!ta6OO2S>\!ta+!#>4&41p+03nf0!#<m%jf7!tG$\!tG&]f1O6!sT,0!#6}%]O4g023i!sk'!vG0PO2!sd&!'vu+=Uf4!s3+4dQ1lQ=Q!s/?29Q1l!uD$!s$$S>_f1Q3p!sD$UO2O:!vt,1Q>^g025?S>`Q!/`R,!s4$g025\Q>_f4!vA0!vC';g026lS>ap+04Qg028?S>bQ12!0w?$>cg028gS>dQ>!$b|$!0F]12!#c#,>eO1S>fg029JS>gQ>cQ>fO2O3S>h!#Jb$!#@S&0!#<&%!vT/RO2S>i!vW&jO2S>k!#n~%!1M_$;!sZ6Q!w0&O2S>lO!1-]$;Q>lQ>lO3eg02:=S>mg02:eS>n!uY';QS>o!uF$:Q>hO3S>pO3S>qg02<<S>r!sN$!u4$hO3!#|f%;Q>qQ>lQ1;eO3g02=QS>s!$:Jc!&^eC4!&^e@4!&^e$>t!#9kS!&^e$>uQ>u!wC$!uj$!z{$!{M'!#?g,3!#?g'o!s:+!#~7$p!#Ag&!#J'7p!#A9=3!&^e~!&^e94!&^eB4!0eU$>vQ>M!#DJ+S>w!#DJ%!#ys$p!vJ0Op+04Np+04Mp!v1+!#DJ&tO2S>xp!#E$Ip!#DubO!t[$5!#DM$44!#DM$43!#DM&Q>dQ1@!}}$<!1'h<!0R$7!s>->e!~R/y!#nf3>z!s95{Q>gQ1@Q>{!~n%|g02>fS>}Q>n!td$>Q3S!sJ$>Q1tQ!si$2O3!sA7y!sA'hO4S>~!uD$5O1S?0Q>>g02?RS?1Q1;Q!s+@g02@?!#P&$?2!{}$!vt$6O2Q?2O4!s8,FO2S?3!s;2MO2S?4!sv'!sf->!sf&S?5!sV/QO2S?6!tT1!s\-B!tD4JO2S?7!sQ6:!sQ&O4S?8!sX/SO2S?9!ue7!sd-D!tm+:!s;,KO2S?!sT7<!sT+<!t8/OO2S?=!t2<@!uC4HO2!sN68!u@->O4O4Q>A!wz=!s_-E!t/4LO2S??!sQ6=!t2+!s:,PO2S?@!t+<A!t+4IO2S?A!sQ69!t++O4S?B!s?%Q>k!ue,!t2:C!vw+C!s['x!vB8;!sO+D!t`/NO2S?E!t,<?!s\+F!s;,GO2S?G!sT67!sT+H!uA%O4S?Ip+045!#4t%!#>541<Q2>O1S?JO1S?KO1S?L!~M+2S?Mp!#4,6O7Q3pQ1BQ1AO1S?N!tR$AQ>|O2S?O!#=U$?Ng02@lS?PQ1LQ>!yc$OO3dQ3pQ5Eg02AnS?!|]$RQ!1Lj%2BNS?SQ>|O1Q?Q!sR&1BQ1ag02CNS?TQ1!ut$UO1S?VQ1JQ?UQ1eQ!s?$Q>~Q?0O4O2S?W!tR&Vg02D:S?X!s{&WO3dg02DkS?YQ1;!#3E$F=S?Zg02GES?[Q>>!zz=!s+%HQ?G!yp%?EQ?F!x>/RO2S?\!sO'CQ?;Q?D!zt1TO2S?]Q?BO4S?^!|9B!#4^&?4Q?5O4Q?6Q?8O4S?_!sw%f0O2S?`!s]1!~p&!#:X&vO2O2Q!~X$?=Q?>O4S?aO4O4p+046Q!xQ%5!xQ&4!#W#,2i2k1tpB012kQ>mQ!#BV$RQ>pO3Q>kf0O5Q!#Aq$>wQ!z#'!yH:!#:O9!#:F4!sD%!4HM;O1S?b!#9y%?bO2O3S?cg02HLS?dg02I8S?e!#9c51u!#9~/!$v+&!sF,4!sF,!#GF$5bO1S?fQ!#F}$?!#F}$?gO4S?hQ?0!y>$!|k:<Q!|S1i!v1'g02IdS?j!v9%3WQ3=Q>jQ3hQ=TO1S?kO2S?lO1g02JhS?mp+04SO1O3S?n!w_,S?oQ3pQ!},+?cO2S?p!},'Q!}$%?MO2Q?pO3dQ!|p'Q?SQ?c!|k/!|S5!uS$!|S%q!|S'Q?X!s^&q!|N%L0S?r!xg$!tb%!uF$g02MJS?s!z3$kQ!#Hg'?gO3S?tO3S?uQ=Qg02MoS?vQ=Q!#Iu+SO2S?wO2Q?nQ1FQ?Z!~R%NlS?xQ1FO2S?y!tr$xQ1Fg02OUS?z!{V'!|S/_!{b03=Q?w!#KO$?!&\g$!{`0!ty$?!0tG&?!|Z$|O3!{v'O5f!v$$!{h$_Q?ZQ?[Q?oO2S?}g02P>S?~!#Nw%3Q>j!#Q},Qg02QXS@0Q1DQ=Qf6O3O2!sF/Q!sA'g02R7S@1!sO,S@2!sT<Q!sO'Q@2O3S@3!sPG!#Q-$2S@4!#PD/3O3S@5Q=TQ@4Q?u!wL$!#QO%B!#ID%JQ2:Q@!$o/$!#Qg%QO2S@6g02RUS@7Q?u!{%$iQ5K!0q#$@8O2S@9Q?lg02SlS@:!w]$u!wW,>j!|[$S@;O2S@!2+^&@9O2Q!sS5!y7$!#<w%f!tV$@<g02TJS@=!y{$c!yu$g02U`S@>!t''O6Q=5Q1G!xx+O1S@?Q@;!t|&3=Q5L!sx&S@@g02WWS@AQ1GQ@@Q@;g02X3S@B!uP$!sO$3O4O6O6g02XVS@CQ>iQ@8Q5LQ=T!#bE%@8O2O5O5O<g02YfS@DQ?}O1O;g02[7S@EQ4r!vv%@5O2!s3+=_g02\DS@F!s9+?{f0Q3hg02]Of0O1O1S@GQ5=O5g02^`!z1&5!#SF/T!#WP&@Hf1f3!sQ$`4S@IQ!%As'@!03C%3=Q@H!#gb$3UO2O2O1!%Xv-!s|/U!s|+!1a'+@J!sb/S@KeQ@Kg02a>S@L!tj&7!#52%!sr/V!sr+MQ?kO2O1S@Ng02bXS@Op+04WO1p+02\Q=0g02dAS@P!su+@Mf3Q=T!{K=!s/3f:!{K'O2S@Qg02eXS@RQ!t9+O1f5!{S6Q!{S-@RQ@!4f@$:O7Q38Q1LQ!#7b$7Q!u1$fdS@S!sy/O3O2g02h1S@T!u2&8!u{0W!u{+Uf4!uGQ;!uG/V!tD&XO1f6!u=6!/w9$@6Q=0O;!#\N$!u1&8!wa&@U!wL&Q!u9+X!u9%Q@Ug02iES@W!tr%!sD,3O4Q!{//Wf5!sG,Y!uv%!{@-Q!{;-!u|/Y!u|&f0Q!{?&!xb%jTS@X!sP0Z!sP&Q5=!}<$S@YeQ@YQ=V!zl,!sV/[!v~+Z!uU$S@[O2S@!{B-@Z!#4,%]!$A7?=ZQ1[!sY$!$2/$!sm$^Q@[Q@]!$@e83=!$@eD!sJ$Q!$@e&Q!$@`&Q=\Q3=!$@[+!sT$!1xL$bS@_Q@ZQ@Z!#3m&ZO2S@`Q?kQ?fQ!$@RM=^Q=TQ?!$=U&?fO2O<S@a!$@7'!#3-'!t0$b!~M'Z!$,E$@c!~P$S@d!$+q$!sG/!$8X$!~n&eg02k^S@fQ@bQ@d!sO0!t]-5=O1S@gO2S@h!sb$g02lGS@i!s]$bQ3pp-0Q@bO2Q1V!s1%Q@bO3eO3!w}A@cQ@h!wi`!w8+@`Q=WQ@gQ=`OBQ3U!s%$!$D6$!v%$j!#jz&UQ3UO3eS@kO<O6f5O4Q@e!#w;%>O!#w084<O1O2S@l!#ssY^!#w0%@mO2S@!,3a%>P!{x$hQ@lO1S@o!s1$mO1S@pO2S@qO2S@r!#w$9O!sd$!#v1$PO2Q@nQ@q!#w$J@lQ@o!za'oO2Q@mQ@p!s7'p!#w$+XO4Q@r!#w$zd!v3's!#u<-@s!#v}kH!{K%t!t,0tO!$C_BM!xZ%u!s]0u!s]$!#vw:!#vk-!#w'/cQ=zQ=~Q4[!#vw-!1aa%!#vz2!#vp-!$?H8!1gsW2Q53Q>U!#vu'!1ee83O6S@vO7S@w!$?dI!s~$!#xL$>U!#xL%!#7U$xO3S@y!$?rN!1dl'!#5/&>W!$?s%@z!#94-f1!#9%%{!t9&|!$@&5!1dT&!#9e/5;O2S@}!se&~!#5^+Q@}fO!$@@&!s+$!#y'~!#y'ui2l3HB!#{<$lO4Q@\Q=:!#t~%1l!v$,!#<j-]O2SA!#|E%A1!#<m$A2!$S9'!23~%!$TE$V!si9\!#=U&A3!sf&4Q3hQ=QO1SA5O2SA6!#6y$A7!sg,A3!w~%A8Q6!sb$9!wJ%!#8t?A6QA9!#8tbA4QA8!skd3QA!2DO&A3O2SA:!#=s%@aOBQA5Q6L!#=~RQQ6L!sy&6LO2O<SA;!#:`'@j!#>/%!{i$A4!#90$1[QA8O2SA<!#ALF@^QA4!wC&!sI-?fO1SA!{l$!v3g!v$%A=!v$$O<f0O4QA!#@;0A1O2SA>!x|&A1!#@;$A?!y=&@!#@;$!sG/!#@;-AAQ@fQA>QA@!sJ0@gO2SAB!~&&i!sH$>!#?y%A>!#?y'!s=$!#?yEA?QAB!v1d1QA1!y>'1!$]a$!#@%0!#?d%7O4QAA!$\j94;!uo%CQ1qQ>!2%qY4`!#<U%ADO2SAE!#P&%hQACO1SAFQ3=Q>R!s7$DO1SAGO2SAHO2SAI!#?b8ACQAF!uR'FO2QAEQAH!$7dKQ!t<$!#@H$RO2QADQA!#H2&AG!#?b+ZO4QAI!#?bzf!v3'J!#=|-AJ!#?bkJ!x%%K!t,0K!#?bCOO!|2$L!s]0L!#?b~!#?bb@v!$WKBg02lmSAMg02mTSANQ!2$j'3SO2SAOQ1:O3SAP!$XN&AQO7SAR!#?mI<Q1GQ@y!sy&!#9L$S!$YY$!sy+!#?jQf1!1B%$!#4$&T!#3t%@|!t-$!2Hd2!#?\/1!2yL+5=O2SAUO2QAUp+031!#?L~!#?L~212P!s+$li2m4dHa!$Zm$mO4QA7!2be$DQ!#ix$]O1O2g02n7SAV!s7'6!#7T&4Q3h!sU&!#Wp']!#k@$!#?]'SAWeQAWQ!#`q$3=QA0Q!#a:%kO2O2QA2Q@BQA0!s9&3O4Q@I!#OD%A2!sX&@8O2O3O1Q3X!$tG$AXQ1B!s1&Yg02oFSAZQ!#@b1_O2SA[!#Wl$!#@b$\!u$6`O1O1SA]O2O1SA^QA[g030ZSA!#iG$!#b=$SA`!s4&1[O2!tU$G!t]&GO1QAXO5SAaf3f2g031eSAb!u9'\!u9$[!sl&cO3Q1\!$=o+A\QA^O2SAd!sM&1[O2O3SAeQ1\Q4^!s+&4!sJ$fO2SAgO2f1QAbQAeQAgQ@:!sp,!{4%=QAc!|G&h!s{&3=Q@!#C%$O2SAi!#ex&!#;M%f0!sA$!|D$kSAj!tc$cf1O6!w|&AiQAh!wl$[!sn&3O4O6QAbQ4^QAfQ=0!s2&4^Q=0Q=0O4O4SAk!2N&$32@SAlQA[!t#$dQAaO4eO7g033JSAm!uz%!sE$a!$L~%!#Ew6`O2SAn!#Ez%o!x>&p!x>6a!x>%q!x>%rO2SAs!#?5$!#F6+oQ?fO2QAr!zd+t!#?-As!sa,A!~g$u!sK/ArO1SAv!#B\epQAu!skdoQA!#Uh&Ao!{c$!#CQ&QArQAv!sB'v!$=E%G!s=%O3e!#@`/f3O4QAt!#F0+!wY2aO2SA!#rC%Ax!wY&y!#FS'3=QAx!#lY&Az!#F[Jy!s_&!#FKgxQAx!ud'x!v$0O<f5O4QAz!#FS/!uU/b!#M%'{O2SA|!#5M&{!#Fh%}!yQ&~!#Fh%!sG-!#Fh-B0Q@fQA|QA~!sJ0@gO2SB1!#Fh+|QA|!#Fh&|!#Fh+|QA|!#FhF}QB1!vNd{QA{!vN'{!#Fh=<O4QB0!#Fh:@!uo%2!#_e9CO1O2SB3!#CtYe!#Ct%B4O2SB5!#G%'B2O1SB6!zd$hQB3O1SB7!s1$4O1SB8O2SB9O2SB:!#G18B2QB!#l@$GQB6O2QB5QB9!#G1JB3QB7!sd'7O2QB4QB!2lK&B8!#G1+_O4QB:!#G1zk!v;';!#EK-B;!#G1RA!#6U15!$K'$2SB<!t#0<!t#%!#G`;P!xy%=!s[0=!#G`CU!t:%>!s]0>!#G`~!#G`3g034XSB?!#`Ik>U!#`I0!#G/E>UQ5>!2FI1O7Q@v!$Y#B!s+$!#G%&5n!#57%>WQ>W!#;O'>WQ5=O2f0O!2Ej%!#F}1<~!#Fz+CO2SB@O!2X[$!#Fpki2n!2Z{$!#^,$n!s+$!#G$~!#G$3!s+$mi2o4dHl!#G-$o!vN,Ao!#<-$!#7Z%o!#7~$A!+TF$<~O2SBAeQBAeg0363!%;h2AoQAnO4Q=KO3SBB!sf&3eg037@Q!s7,SBCeQBCg038ISBD!sm4xQAw!sm+Ep!$Kf&BQAy!#A++bO1O1SBFQAwQAaf1fNg039[SBGQBEQAx!#wm$Q6Lf0Q5GO7O:Q=MQ!su&!#z?%BQ3WQAyO1QBFO3O3g03:jSBH!#|>%C!s'$!#zc%A{!$#1&BI!tT,c!tT%JfNO6Q!%=Y&4C!t-&CQBIQBJ!t%&<<SBK!sH&Dp+04A!zS$6!#<b$BLQ3=QB!#JE$SBM!t2,d!t2%NQ>6QAaf3fCO:!$[c$!t5&DQ3WQBMO1QBN!$2q$AQBLO4!sE&E!$%X5d!#{3&!#}/2!$M}$3Q1FQ!$Viej!$ViCV!sgAgO4O1SBO!#8eS!5M<$BPQBP!uM$!uk$p+04cp!xH'!$Rb+Fp!yz+!s:+fp+04_p+04^!tv%+04Up+04Tp!$TBHA!$Vi~!$Vi9E!$ViB!&hZ$BQ!vG,!5N80!$D}A!$Cr'A!$Ku1YO2SBR!s;2`O2SBS!s\-6!$Ij$BT!sL/dO2SBU!t03!sE+UO!$M12]O2SBV!s}-4!$O9&BW!sN/fO2SBX!u79!sK+W!$KO&BY!s;,^O2SBZ!t0-=!sJ&[!t-/bO2SB\!v949!t}2[O2SB]!sG-;!t}+^!$Q8NX!tx+_!s;,_O2SB`!t'-@!t'&!sI,cO2SBa!tu4]!tu2\O2SBb!sG-?!sp&O4SBc!sN%!$d;5eO2SBd!#4q%!s3$fO!$Q@BV!u@+g!s~0B!/4^$!tQ,E!sM&h!tw/aO2SBi!uF4\!sR&j!sP,ZO2SBk!sJ-7!sJ&l!$Q&'Bmp+04HQ!$Fv$GQ>Af0!$I~S!5c44<Q19!#7\$nO1!s$ASBo!$JB%BoO2O3SBpQ?dQ!$J87!st$!$J8+6L!sA&6L!s`%q!$J1%3?!$J%%3?!s?%rO4SBs!$J%%!uj'!$Sn5<Q?KO1SBt!tn+2SBu!v9'Q?jf0!#9C%BeQ3hQ=SO1SBvO2SBwO1!#_&%_O1O3SBx!$I|,ByQ!$I|-BpO2SBzO!$I|1iO2QBz!$I|2Bp!$I|@!uN$O4O2SB{O!$I|,!s^$B{!su$!$Iw-f0!$Gt%Bf!$Io+BrO3O3SB|Q=QQ!$Ig$A[O2QBx!$IZ%!$IJ,Q!$IE+!s+:BlQBk!|n%BiQBj!z}/!|2$}!sO'gQBZQBh!}h1gO2SB~QBc!~{D!#6q%SC0QBSQBTO4QBUQ!#5]+!}g6f!#U;&C1!||/!t]%Y!}F1!$?H$B[O4QB\Q!#4]$!$KX$I!$KX&iQ!$KM&H!$KM:ByO2SC2Q?~Q1Lf0QBef<Q=S!$?6CfI!$?''C3QB|!yr$f!%Qw$!$?%/C!3wF$@6Q@7QB|!z]$dQ5K!448$C4O2SC5QBw!$I'%B|!v5,Be!|2$SC6O2SC!-44&C5!$IX'!sS/!vb$QBfO!3eo$O2QC7Q@=!y_$c!yY$Q@>!sy'!$IN-@?QC6!te&!#g2$!sf%SC8!#bP%C8QC6Q@B!u/$!sE$!$I<%Q@CQBdQC4Q5LQ=S!#Se%C4!$I7&Q@DQC2O1O;f@!#Zt+B!%SN&!uX$!$G&-C9eQC9Q@LQ1Lf1!~'&C1QBvO2O1SC:!#gK+f?Q=0Q@P!sP%C1f=!w|HJ!w|,;Q!$FE'`O1O1f>!x'6;O!$FE/C;O!$FE2f1QC:QA]O3O2Q@TQ1Lf2!{:0g!{:+<f>!tsHK!ts,=!#du+f?!tn6=O!$Ev6f2!vZ'<!vZ&QAqO3QC<Q@W!tS%!#et+!$Eb4?!sG,b!$EbKi!$Eb6Q!$E]1j!$E],3?O3SC>eQC>!$E];k!vZ+?!u?$SC@O2SCA!sT,C?!|2&BO2!#cZIC@QC!$#lcC?!tI$!{W%!tO$CQBvQ3?!$,yRSQ3!sn'!}-$<SCD!$Dy3!t0%E!|D&C?!#cz$CF!#cz$CG!#cz$!sG/!#cz-CHQ@fQCEQCG!sJ0@gO2SCI!#cz'CEQCE!#cz%CE!#cz'!s=$!#czECFQCI!vviCC!#cr;5O4QCH!#cr:I!ug%J!#cr9LO1O2SCK!#`]Y!5aa%SC!zQ$M!#cr'CJO1SC!#o6$hQCKO1SCO!s1$LO1SCPO2SCQO2SCR!#cr8CJQCN!yc'NO2QCMQCQ!#crJCKQC!%er&COO2QCLQC!$EX&CP!#cr+hO4QCR!#cry54!v;'S!#a]-CSO!$'}jX!xJ%!3K7/CTO1SCU!#cFA]!xe%V!s`0VO1SCW!$+'~!$+'I!$C[_!#5S$XO3SCY!$&oV!$CI-@{!su&Z!$C?KKO2SC!#}k$SC\!#3|+SC]QC[!$CB~!$CB~!$CB$!s+$lO4QCA!$C;DmO2SC^!v#&_!#:K%`!$C;F>X!s\&a!s\&bQA5O2SC!$V#%Cd!sU,Ca!wh&e!$#:$Cf!#7c$!#7>@cQCf!#7>cbQCe!skda!u8$!#4G$aO2SCg!#;{%CD!$C%'!$B@;Cb!#zk'CeO2SCh!#>/Jb!vZ&!t_/?O1SCi!#zsd!uJ%!u?%Ci!u?$!$B@%Ch!#=Z0_O2SCj!x;&C_!#=Z%k!xT&l!#=Z%!sG-!#=Z/mQ@fQCjQCl!sJ0!#=Z$n!#=Z+jQCj!#=Z&j!#=Z+jQCj!#=ZFkQCn!v1d!s%$!xU&_!$B@ACm!#=b:K!uo%o!#=b9N!#7{$p!#:MY0!#:M&qO2SCr!#=b+oO1SC!$,7$hQCpO1SCt!s1$qO1SCuO2SC!}]$w!#=b9oQCs!us'sO2QCrQCv!#=bKpQCt!sd'tO2QCqQCu!s7'u!#=b+jO4QCw!#=bz6O2O6SCxO2SCy!#;|/y!#=ekZ!xM%z!t,0zO1SC{!#=eA_!xh%|!s`0|O!$Bg~!$BgJ!$APPCYQ!$AE`!$A4'CZ!$A4PMO2SC}O2QC}p+03A!#=>~!#=>~!#=>+!s+$mO4QCd!$A+0f!y/$!$A#$f!$A#,CbQ!$9e4f!#b6$!#=I'SC~eQC~!$A#+C^Q!#Xs$B!%2,$C`Q@BQC^!s9&!$A#/C`!sX&C4!$A#%AXQAYQ!$@j4oO2SD!$[9$!#>C$D1!tk6i!tk'SD2QD0Q!$@b'C4O2SD3QA`!$@Z8D4f3f2Q!$@U'D1Q3=QD0!s_&5!$@U1D1QD2O2SD6!sM&!$C7$SD7Q!$@?+!s3$!$@?+D1!$@?'D5!#@'$D8!se&3=QC4!$@?&D9!$@?+Aj!t:$5!$@+,D9QD8Q@B!tl%!$@+,kO4O4QAlQD0!s[$6QD4O4eO7QAm!u$%!s@$4O4Q!#}L4!#F1-0O2SD:!#BR$D;QD:!#}d&D<p+04Qf;!u,$;!wO&=!wF,!3k0$D>QD:QD4f0f>QBGQD<QD;!#Ww$Q6Lf?!#}g,!sx&Q?jf;Q3WQD=O1QD>O3O3Q!#}_'Rf<!#{J451!#Xx&!#^:%D?!tV,k!tV%@f>!#}n-RQ?jf<QD?QD@!t0%KQ1Lf=p+04P!t&0!wM$A!ux&B!ud$B!ud&C!t4,l!t4%DQDAQD4f2f>!#}p,f=!uF$CO1QDD!#e9$PQDBO4Q?jf>!uF63!uF1!t5,m!{;$!#}ji59!#}jCe!sgA6O4O1SDEQCxQCxp+054!u5$!vV$p!#|F&!#|U+Up!#|U&Q!s:'55p+04n!uS$p!#}u4bp+04ap+04`p!#}\/]p+04\p!vi$!#}4~!#}48T!#}4A57!v8%F!#>d+7!#}4M!#xf-hO2SDG!#x11oO2SDH!#mT,S!#mT$DI!sL-53O2SDJ!#n$3U!ss2lO2SDK!sG-b!#zu&DL!su/5O2SDM!#n}9X!tO&N!s~,mO2SDO!sJ-Z!sJ&P!s|/1O2SDQ!sv4\!ts2jO2SDR!sG-k!ts+S!#|jEB~!tJ&T!sy,nO2SDU!sJ-`!sy&!tk,!~[$V!ss4a!tk2kO2SDW!sG-!#}%$!tm%X!sN%!#qw454O2SD!%iH$SDZO2SD[!#|`:B}!u6&\!st0DE!#rX-2QBV!sM&]!u</0O2SD^!sy4i!sR&!z'-iO2SD`QC0!#|E'D!}3$WQ!#y2$V!#|EX<!#|H,!sG5<!%Y7$DbO1SD!$6E$D!$5@$D!%[1,!s$9SDf!#|b%D!%Fj$Dg!#|b;!st$!%Gt/!tA%h!sI&Dh!sh%i!#|j%!#}'$!s/$!s?%jO4SDk!#|j%!v7'!#|j2<Q!#|b/Dl!vV'!#|b-DZ!#W]$Dm!#|Z'mO1O3SD!%GX-D!%GX0DgO2SD!%GX2BuO2QD!%GX3Dg!#|Z@!u>$O!z@$!%GX/!s^$Dq!#|Z<D[!#|Z+DjO3O3SDr!#|Z+C^O2QDn!#|ZVC0QD!}9%QD^QD_!{%/!tw$s!sO&D\QDOQD]!}b16O2SDtQDX!~kD!#6M%SDuQDHQDIO4QDJQ!#5C+!}a65!#pj&DvO!#|Z2!#5J&!}J'!1{g$DPO4QDQQ!#4M$!#|Z$X!$$>&u!#|Z'W!#|Z:DoO2SDw!#|Z'DZf;Q=Q!#ug:fX!#u\%DxQDr!yg$f<!#uZ4DxO!#|O+Dr!zJ$YQ5K!%PG$DyO2SDzQDm!#{z%Dr!v&,D!#ML$SD{O2SD!#|;&Dz!#|O'!sS/!#|O$D[O2!#FI%QD|Q@=!yT$c!yN$Q@>!sy'!#|O1D{!te&!#JZ$!tC%}O2SD!#Jy&D~QD{Q@B!u2$L!#Fv'!#|R$DYQDyQ5LQ=Q!#Ua%Dy!#|R-DwO1O;fO!#\[+DZ!#|R'DZ!#|R/E0eQE0!#|R1Dv!}s$O1SE1!#Bv%nO1f>!#|R-Dvf<!wt?Y!wt&E2!#|G+nO1O1!$%L6E2!#|G0E2!#|G6E!#DV,!$3r$!#|S956!{3'E3f=!tt?Z!tt'4!s~&o!#~88E4!#|H@E3!vP&!tp,o!tp%QE3Q@W!tT%!s?,!#|T4>!sG+50!#|TJ58!#|TE59!#|T,6LO3SE5eQE5!#|T:5:!v[+6!#7j$E7O2SE8!sT,E6!zr%E9!#|TKE7QE!%+GcE6QE!$Zc&E6O2SE:!#gL,!#{k1!sG%;!{]&E6!#e7$E<!#Tw$E=!#e7$!sG/!#e7-E>Q@fQE;QE=!sJ0@gO2SE?!#e7'E;QE;!#e7%E;!#e7'!s=$!#e7EE<QE?!v5iE:!#{k?E>!#e/%CT!#dp9[O1O2SE@!#a[Y=!#dp%EAO2SE!+As%C!4'3&E@O1SEC!s1$AO1SEDO2SEEO2SEF!#dh9T!sd$!#cq$UO2QEBQEE!#dhJE@QEC!yA'CO2QEAQED!s7'D!#dh'47O4QEF!#dhzC!v3'G!#b|-EG!#dekg!zl%H!t,0HO1SEI!#deAl!x]%!%&4/EJO1SEK!#{L~!#{L~UQASO3SEL!#{Ae!#57$M!#{AKZO2SEN!#67%O!%?Z,EN!#{>~!#{>~!#{>1E8!#{>C5<O2SEP!u|&Q!#95%R!#{>C@~!sQ&S!s-&T!#7L%U!sJ0!wZ%V!s-&W!#{3EETQEW!#6^cSQEV!skc@~Q@!4^K&@~O2SEX!#{$-!#{3AES!#{3'EVO2SEY!#<fJS!vZ&!sI-6LO1SEZ!#{3d!uJ%!u?%EZ!#<s%f0O4QEY!#<z0QO2SE[!x;&EQ!#<z%\!xT&]!#<z%!sG-!#<z/^Q@fQE[QE]!sJ0!#<z$_!#<z+[QE[!#<z&[!#<z+[QE[!#<zF\QE_!yBdQQE!#Hd&EQ!#{3AE^!#=&&zQ1qQCV!#9\Y?!#9\&`O2SE!/p`%C{Q3=QCWQ3hQE`O1SEbO2SEcO2SEd!#<a9z!s\$!#<a${O2QEaQEc!#zKKV!t<$!sd%WO2QE`QE!&yv%QEb!#<a+9O4QEd!#<az!4x[$EeO2SEf!#:{/f!#<dki!zV%g!t,0gO1SEh!#<dAn!#<d$i!s`0i!#zK~!#zKyEL!#zKjEMQ!#zKO\O2SEjO2QEjp+03P!#zK~!#zK~!#zK5EU!#zK/54!#zK+!s2$!#zK&ESQ!#x^3!sG$!#zK/EkeQEk!#zK+EPQ!#Vo$A!+s>$ERQ@BQEP!s9&!#zK/ER!sX&Dy!#zK@5>O2SEl!#Pp$!#=S$m!tk67!tk'SEnQEl!#zK+DyO2SEoQD3!#zK8Ep!#zK0Em!tg$l!s_&q!#zK1EmQEnO2SEr!sM&!#|[$SEs!#zK,!s3$!#zK+Em!z?&=QEq!#?C%t!se&3=QDy!#[$%SEu!#zK/EmQEq!#zK,EuQEt!vq$l!s[&!#zK2El!s[$rQEp!#zK'!u$$!s@$p!#zKC?O2SEv!#B=%wQEv!#zK&Exp+04`!#zK$Ew!wO&!$y9+58O1O1SEzQEvQEp!#zK&ExQEw!#Un$Q6LfN!#zK,!sx&!#zK'EyO1QEz!#zK0a!#zK7@!#Vo&!#\3&{!tV,!$gQ$E|!#zK0a!#zK$E{QE|!#zK2_!t&0AO2SE!%`i%E~!ud$!#Dj%F0!t4,:!t4$F1QE}QEp!#zK7F0O1QF1!#c&$_QE~!#zK<B!uF1!t5,;!t5%2!#zNk!55YC5!55Y@5!55Y$F3QEeQEep+05C!u8$!vY$p!#y`&!#yo+dp!#yo&`!s:'5Dp+05=p+05<p!#{7351p+050p+04op!#zv/lp+04k!vl%!#zN~!#zN8!54{B5F!v8%4!#>g+F!#zNM!#vT,57O2SF5!#uw05>O2SF6!#kH,H!#kH$F7!sL/BO2SF8!#kt3J!ss2;O2SF9!sG-W!#xY&F:!sN/DO2SF!#lq:M!tO&<!sV,<O2SF=!sJ-O!sJ&>!s|/@O2SF?!sv4Q!ts29O2SF@!sG-!#yS&SFA!#zNEDt!sv2=O2SFB!sG-!#}\$!sI/AO2SFC!sp4V!sp2:O2SFD!sG-!$mP$!tj%E!sN%!$j5,@!#3T$FFO2SFG!#z>:Ds!vJ&H!sg0F3!#z>0DK!sM&!$$6/?O2SF!$$63D^!sR&K!sP,8O2SFLQDu!#z>'FMp+04fQ!#vf$e!$w][!#z>6!#y|$O1SFNO1!s$ASFO!#y~%FOO2O3SFP!#y~;!st$!#y~0cO1SFQ!sI&FQO!&Br,[!#y{%!%R<%FRO4SFS!#y{%!ut'!#y{2!u;'?JO1SFTO1SFU!t{+2SFV!vK'!#z3-FFQ3h!4zJ&FW!#z8&54O1O3SFX!#z8,FY!#z8/FPO2SFZ!#z81DlO2QFZ!#z82FP!#z8@!uS$O4O2SF[!#z8-!s^$F[!#z8<FG!#z8+FRO3SF\O3SF]!#z;+DYO2QFX!#z;VDuQFL!|X%FJQFK!z~/CO2SF!$&>&FHQF=QFI!}R1EO2SF_QFE!~XD!#6:%SF`QF6QF7O4QF8Q!#50+!#z;5D!#nQ&Fa!#z;3!#57&!}G'!#q`$F>O4QF?Q!#4:$!#z;$g!#}w&l!#z;'f!#z;:FYO2SFb!#z;'FFf;Q4j!#sO1fgO3O2SFcQF]!y_$!#z06Fc!#z0,F]QFFQFW!#yH%F]!ud,FF!&4>$FdO2SFeQFG!sK6!#ym$FGO2!|>%2QFeQ@=!y1$c!y'$Q@>!sq'!#ym1Fd!#5F%!#I|$!sf%SFf!#F=%FfQFdQ@B!#5h$!+Eu$!$w>+!s:$5LQ4!5B5&5L!#yj-FbO1O;f^!#[:+FF!#yj'FF!#yj/FgeQFg!#yj1Fa!}R,O1SFh!#BB%5!#yo2Faf<!wP6h!wP%i!#yd'55O!#yd9Fi!#yd0FiO!#yd5Fh!#Co+!sq$!#yd;E!z\+jf=!ti6i!ti%k!ss&6!#yY8Fk!#yY@Fj!v?/!tj,6!tj%QFj!#y^$4j!s?-!#y^6!sG+7!#y^KG!#y^FH!#y^,1[O3SFleQFl!#y^;I!vU+m!#7=-nO2SFo!sY,Fm!{}&p!#ycKFnQFp!#`XbFmQFm!{R&FmO2SFq!tu'Q1[!$w>Q4j!ti%O<SFr!#zI3!t,%s!|<'m!#dM$Ft!#Tu$Fu!#dM$!sG/!#dM-FvQ@fQFsQFu!sJ0@gO2SFw!#dM'FsQFs!#dM%Fs!#dM'!s=$!#dMEFtQFw!vsiFq!#zI?Fv!#dE%EH!#zI9!yA&x!#aYYL!#d^%FyO2SF!2qK%EI!z_$hQFxO1SF{!s1$yO1SF|O2SF}O2SF~!#df8EH!sd$!#co$IO2QFzQF!5N1KFxQF!#eL&F{O2QFyQF!5M'&F|!#df+FO4QF~!#dfzR!v3&G0!#bz-G0!#dcj5!t'$1O2SG2!t00!#]H$!#dc=5;!x]$G3!s]03O1SG4!$vo~!$vo~UQ52O3SG5!#zIe1[O2SG6!#zIKiO2SG7!#6z$G8!#zI,G7!#zI~!#zI~!#zI1Fo!#zI8C\!#9`,G9!&:cN5J!#:M&G:!sk/;!#\l$G!$2v%G=!sd,G:!wa&!%EL$SG?!#zPEG<QG!$20cG;QG>!skd:QG:!#45%G:O2SG@!#;G-Fr!#zUDG;!#zU'G>O2SGA!#=XIG;!v_'!sI-[O1SGB!#zUd!uO%!uD-GB!uD$!#zZ%GA!$vg0\O2SGC!xE&C\!#=3$GD!x^&!6D/%GCQC]O2SGFQ@fQGCQGEQ!s[/@gO2SGG!#<{'GCQGC!#<{%GC!#<{'!s=$!#<{EGDQGG!$vWc\!{w$!#wW$\!#zJAGF!#='&gQ1qQEJ!#9]YN!#9]&HO2SG!3nV%EhQ3=QEKQ3hQGHO1SGJO2SGKO2SG!'J89Eg!s\$!#<b$hO2QGIQG!'J8KEJ!t<$!sd%KO2QGHQG!'J8&G!'J8+4HO4QG!'J8z5T!v''M!#:y/M!#<bk8O2O2SG!'K</GNO1SGO!#<bA=!#55$P!s`0!7k]$!#zG~!#zGtG5!#zGjG6!#zGPkO2SGQO2QGQ!%x&$!#zG~!#zG~!#zG4G=!#zG0!%y9$!#zG$;!#zG,G;Q!#xZ'F2!#z;-GReQGR!$u`,[Q!%OU%!#RC'2QG9Q@BQC[!s>/!#zE/G9QC\!#z=6C!#s&%GS!#=C-TQ!#z84!8@o$2O1SGUQC}!#z8+5LO2QEo!#z58GV!#z50GTQGS!#z&1GTQG!ua$!%Lk$}!#|:%SGX!#z&,!s3$!#z&+GT!#z&'GS!#>u%Y!se'}O2SGZ!#yz/!tF$!#yz,GZQGY!vS$}!$UO-!#yz,C}!s[$WQGV!#yz'!tx$!s@$V!#yzCNO2SG!%<R%G\QG[!#yz&G]p+04o!#yz$G!#BH/^!w5,?O1O1SG_QG[QGV!#z#&G]QG\!#V7$Q6Lf]!#z#,!s}&!#z#'G^O1QG_!#z#/50!#z#7O!#W8&!#\H-G`!t[,@!t[%a!#z+/50!#z+$G`QGa!#z+2n!t/0PO2SGb!v&&c!un$c!un/d!t9,!5\D$GeQGbQGV!#z17GdO1QGe!#bx$nQGc!#z1<Q!uP6!t:,B!#[Y%1F!'Oi$Q>a!#ytF!'K2$GfO2SGgQ>b!#b0%2SGhO!'OB4!srA!'H6$GiO2SGj!'OM&SGk!t_&!#cV'GfQG!'PJ$!sB&GQG!5Ai$V!sN+f0O2SGlQ!so+!#ba$;QGg!#j]$!s1$QGgO3e!sz&1[O2g04KiSGmQG!%'-%!#dr0!sc$!tJ&@>!tW+6!'5%$QGgQF\O3SGnQ>rQGg!#e5&!'P='G!sJ$1;eO3!#~9f!-jw$Go!#~<?DQGi!#?KSUO2O6SGpQGpp+05!t<$R!y[$p!#}f&!#}u+4p!#}u%!s'%!s:$Tp+05Mp+05!|,$Dp!$#=35@p+05?p+05>p!#~|/;!}s%!#~O~!#~O753!#~OB!5+E$Gq!vG,VO2SGr!#~RKF`!#od+GO2SGs!#y~1NO2SGt!#o_,!#}~$SGu!sL/!|o$v!#p33!#xj%Gw!sP,KO2SGx!sJ-9!#|`&Gy!sx/TO2SGz!#q39_!s~&{!sV,LO2SG|!sJ-B!sJ&}!s|/PO2SG~!sv4C!sR%H0!sP,IO2SH1!sJ-!%vg$SH!s'$3!u$$H!%wrJ5F!%uX&H5!s;,MO2SH!$&M,F!%{u%H!$&M/QO2SH!$&M3F8!sR&9!sP,JO2SH:!sJ-D!vy'H;O4SH!#sj0!#70-S!#70%O2O2SH=!w<:;!tA&>!sn&GjO2SH!'L@,F!%{}%H@!u7/OO2SHA!st4!%ye$SHB!sP,HO2SHC!sJ-!#wq$SHD!u<%E!#u[%56QFVp+055Q>Af1!'V7M!s8755O1SHFO1O1SHG!#~k,HHO!#~~2HI!#~~%HIO2O3SHJQ!'Ut-!%wG'1tQ!sd$!#~~/!t7%K!sI&HK!sh%LQFRO4SHM!'BW&!ut$!yq;H5QH?Q!y8$H8QH;O4QH=Q!v8/!$#K2<Q!$#;/HN!vW5!'La$!#~f'H!y_$O!#~f1FVO2QHO!#~f2HJ!#~f@!uN$O4O2SHP!#~f-!s^$HP!su$!'Ku%!#zT%!'KkCHDQH!}h%QHAQHB!z'/SO2SH!%,>&H>QG|QH@O4SHR!sL/UO2SHSQH<O4SHT!}{B!#5i%SHUQ?`QGuO4QGvQ!#4\+!|^6!':P'HV!|a%W!s{0!#4f&!s`&Gq!sK%XQG}O4QG~QH3O4SHY!xC'7Q!w|%6Q>Af2!'L4-pB!'L/+QGjQF\O3QGjf0O5!#Al'g03=LSHZ!#AC%!'jC-24O1SH[O1SH\!$-?%H\!zU%]O2SH^!#Ai5Q5K!yn$!$H8%SH_!#AP'H`!#AP21[QH!-n`$H`!#@~%H_!#@~'H_QH_O3e!#@d2!{%&[O2SHaO2SHb!sl'@>!sy+!#@r&HZ!$+~+H]O3O3SHcQ>r!s?$c!s9%!#@}&HcQH_!#@}l!5BtC5EQG!7~NKGrO6SHdQHdp!#@>&!#@u+!#@f+3p!%;U%!#A+$!#A1+Up+05!y>$M!tI$p!#@uR!5BG~!5BG95!5BGB5!5BG$He!|@$0!s8%2SHf!#@p3!}~;HUQHX!}m0SHgQHWQ!|nC!#9EE<!#9E5!s%2H[!#95-h!#9H4i!s95j!#9[&j!}B%k!#9[/!#98'1tQ!sd$!#9[,[!sA-h!sA&H]O4SHl!#9U0!vK-!v+%!#4N7H_O2SHm!#4F/!vS,!#9`2!#9c$TO1SH!&4t'SHoO2SHp!v}5!#9k2kO2SHq!#9k1HNO2QHq!#9k3k!#9kAl!#9k'r!#9k/kO1QHr!#9kW2QH1!#9k$G~QH0O4Q!#Eu'G{QH6!vC$!#9[-VO2SHs!zJ3Gt!zJ0!$8wC!#;0%SHt!#9&/He!#6T$BO4QHQQ!#:}+!#:+5UO2SHu!#:/%!%4G4H5Q?`!#?9/!xQ'8Q!x#%7Q>Af3!#9n5HcQH_f0O5g03>1!#f/$!6%s%!#4G$5f2QHVp+01C!%bq951!#;C$w!$%\8!$[D$SH!$%\&HdO2SHyO2SH!$%%%3hQHwO1SH{Q!$%1$HxO1SH|!s1$yO1SH}O2SH~O2SI!6P'9HwQH!$$K&H{O2QHzQH~!#kMJHxQH!$$x&H|O2QHyQH}!s7'}!#kM+PO4QI0!#kMz!-{[$I1O2SI!$$&/I!$$&%!#kPe!&c=$I!$$R/I3O!$%1BE!x2$I4!s]0!$`e$!+6Ym!s%+!6$|4v!6$F+!6@_2!s6&4!6@o/4O2f4!6$I-O4O4SI5!+Wxf!6?{'<!6?{$I6O1SI7O2SI8!+X;2!6#p%2SI9!&~k&I:Q!5~?e:Q>3O3SI;Q53QI8!&_W&!#nPG!s[%!uD%I9Q>TO3SI<!#nS'!5~PPp4__x!+4C$!x311NQ3=f3!+Y\$2!~I%5Jf!'7x%5lQ3=f4!#5&$I=!#o1,!#o70!5~K-pf!|6$!'ep+63O2Q3<!5~],5!-7=%mp+041!5~P&!s+$!#oQ~!#oQuQ1;Q1Yg03?A!}w/!vg$n!s50Hv!v/%!'TO%1f7!#lB$1Y!#~}%!#9A-VO2SI>!w=&?!s_&!z_$!-PA%I@QI>!#3+$AO1SIBQ4^QIAf1g03@P!sx6WO2SIC!#g-$!su%!sc$!-OI%ID!6;M&5ng03@jQIDO1!s3%B?!uP/4O2SIEQ!s_$!sE$CN!u`/!sE$F!sE$g03D_Q!s3&!s$%!#::/IEO2SIG!#:-9!6Rm$IH!#7LY!7yh$IIO2SIJO2SIK!#:d'IGO1SIL!#:d%IHO1SIM!s1$JO1SINO2SIOO2SIP!#:d8IGQI!'AP&ILO2QIKQIO!#:dJIHQIM!sd'MO2QIJQI!&5W&IN!#:d+SO4SIQQIP!#:gz_!vA%RO2SISO1SIT!#9+,S!wE%U!#:mgCO2SI!{9$WO1SIX!t6-W!t6%Y!#:v?H!sK%ZO1SI[!sc-Z!s>%\!#:|t!#:y9w!6;cC!&qF^!+k/'I]!sVB3QAM!&q>/!#:I_!+LW&CX!#;[$!#;K'!s}+!uK:!tvI!su+!#:TR!wU,!&s;&f1O2Q3Q!'cl%!$UH%f1Q3?!69~&!#5N%f!$PQ%3!sV%3f4O2!#:[Bf0Q3@!#5r%QO!7A=+66O2SI^fOp+03lO!+l\$!#:K~!#:K{O3O1i2q4Hin'!w%$qQIBeQ=0O4g03F7!#}`2I?QI>!#}H&I_QI@O2e!#K[%5!s+$4f4O:!,12,51f2O3g04LJQ1L!sv3HvQHu!sv+`Q!6:%2!#4pIHfO6O3SIap+056f3f6f5g04M!6<#%Q!6;z$5o!#:-%Q1NQI>Q!6;V$!u+$UQ1dg04N@SIbQI_Q5pQ1OQ5o!sJ%3!sJ+!9So'!sy0!''n%IC!sy&QIb!$%9>XO2SIc!#<g$Ic!ut&!6=A+1O3SIdQ1O!6={+1O3QI!-/+,f0!tT0!sN'!t=+!,;v$SI!#~K$58!tn%EN!t3+QIeO!$mQ$Ab!sk&!|1%JO!$\K0[O2SIf!#?]%!6?H%Iff!#=R$4!%8O&GNQ1qQG!'/\Y5]O2SIhO6SIiO2SIjO2SI!/B&%GOQ3=QG4Q3hQIjO1SIlO2SImO2SIn!#<|8G!s\%!$<:$OO2QIkQIm!#<|JG3!t<$!sd%4O2QIjQI!,0w&Il!#<|+WO4QIn!#<yz!9Pu$IoO2SIp!#N|/p!#PbkGO2SIqO2SIr!t00r!#PeC!&PH$I!'j,/IsO!$=4m!wi,!6R~/!6k}$!6lB'nQ4oO3O3!6S<1!#=@'!#PFD!'/j9!#:cB!#Nz/!#Nr@9!'/H/SIt!#=3D!#Px,!tnW!+c-+!,&O':!vD$53Q!#P='QIt!#<lR!#P:55n!,<x$3!}d$f2!#<t/4!6e^+!#3i,1Of3!#3F%I=!s]%4!s6%!#PXLX!#<y+:O2SIufPfQfOp+044!#PJ~!#PJ~212PQ=0O4!#945IgQIf!#8w2!#8<+2f1O4SIvO3SIw!#9/-QIvO3QIwO2O3ei2r3Hx!,Aa$r!s+$!,Ag%!#As$n200112\01012112j12j!#=h$QIap+03=O6g04OTQI`QIaO2eO8g04PhQ1LQ!#<h'O4g04R9!#n}~ksp,4H!si$4Hzrip!#qL&!s'$7f4QGo!y;$p!8'S%4of0OH!#pf~!#pf-5!tO$!#7p+XO!9qu$GEp+05Wp!#s6&!t|%!vU$p+058p+054QIIf5!u-$f8f7fBf2f6Q!#OZFITQ!#NYUIXQ!#N#'I[Q!#MNs!$Ms3!,9PC!,8`K!#5:'!'?&%>!,8`W>5!#4F%!'l0$f!,8O:I^p!#xh%40!$M^~!$M^~212Pp!8/%%3@!zR$HdSIx!zUIQIIp!#{O&6f5O<f0Q!sb%Xp+05V!sX1!sg$9!sv$!#A1SZ!#A1$yQIy!t_,f6O<Q!9w#&!t'+8f7!t,T[!t,%z!#qe5!+8P&SI!3>A$!v5%7O7!tH$!94a%!tJ+!s'+:f!ue$Yg03J>SI|!,;[%8Q1Lf7!#Q9%!#L~+6f!0Vm&9!sG$!t1$QI{O!6<7$!,bt=57!#KR'0QI!3GQ%!9HD1!tm$O1QG1!sE,!9?>/!sG'!#`0,6O2SI!4`q%1oQG!'R:959O1O!9?<&IzO!-W/+!,xk$mO1SI~QI}Q!ss+!$QA$;!t80J0QJ!/f6$g03KTSJ1!#OY0G1QG1QIzQIzO6Q1Uf7O1!#ad&!s$1!-'Te5!/oqC5!/oq@5!/oq$J2QI1QI1p+05Z!x{$p!|$'!y9%p!yM';p!|,'!|2,[p!$,M/Kp+05Jp+05!}%$Hp+05Gp+05Fp!$,49!/o;~!/o;95!/o;B5!/o;$Ih!,4s0!#~&A7QG!%B8%HSQH!+i[-5YO2SJ3!#}<3:!#}<$J4QGvQH9!#~H0[O2SJ5!#}v8G|!s`&6QHQQH!%Ds/WO2SJ!+j>&HtQG~QHB!#t;$!#~tB!$D9%J8!#~T/J!zp%G{!t4/XO2SJ9!sh4!$${$SJ:QH8QH0!uH,!sr&E!'<'/!uK2x!sc&;QHmQGwO4Q!$%@'HUQHAQG!%Bz'p+05=!$#O%<Q>Af8!$#O,!9v`'p!zs':f9QI!,@T&I!/se$!{N%9!#5x3!$N;'!s'%=f!{g$\Q!#5s0:!#5s39f:!#5s-!s\$:Q3=QEj!$Fe$!#5{D:O2SJ<!#5~'!#8mR^O2O6SJ=!#6\;<O1!t=/9O2SJ>!#6k=<!#6k0!sV$?!#6k'!#TC$J>O!#6s:<!#6s,J=!#6s/I~QJ?Q!ss+!#6k2!t8$@QJ!9v\%!#6f2J>!s%$=QJ=!#6f$:!#6f<!xJ0!$9m+!s'$>f!xQ$]!xJ2;!xJ4:!,zU$!xJ'!y4%!#<n/]!$L;&!xTE;!#;Q-R!ws<=O1QJ<!wd>=!wd1!yS$A!wd3<!wd%GPQIS!wF2AQ!sU+!wF3!sr$BQJB!wF:<QJ<QIRQIR!wF%;!wF9!#;+f!/j&C5!/j&@5!/j&$JC!|]T!/j&$JDQJDp+05^!xU$p+05\p!yW+p!yk'?p!#3<0p+05_p!#<7&W!tv%!$Aa/Lp!#;vC!/j&~!/j&95!/j&B5!/j&05!/j&0!#;lD9QGv!#;l$J3QJ!#;8/]O2SJ!+wb3!#<C%SJFQHsQH5!#;l0_O2SJG!#9G9!&S_%JHQJ7QHtO4Q!#<?'J6QGzQH>!#;_H!$XF%JI!#;_0C!{K$J!%[`/\O2SJ!%Vo&J8QHSQG{!#;N3!#3A-^!$XV,!tN:!'Wo$SJKQHmQHU!t>/ZO2SJL!t>';QHQQGw!#;m-A!#;m%@Q>Af<!#;m2!#5r+!$Hk+!s'$@f!{&%!#5r1>!#5r3=f>!#5r-!sh%!uW0`!#5rL>O2SJM!#;H[!:EA$JN!#6S;@!#;H0=O2SJO!#6b=@!#6b0!sV$P!#6b2O!#;H;!:Bi-JN!#:1'!#7$&PQ!ss+!#7$2!t8$QQJQ!#7$9O!s%$NQJN!#7$$>!#7$:!x#'?!x#4>f?!x#/!xn$?!x#0a!x#M?!#:s-o!wF<AO1QJM!w7>A!w71!x~$R!w73M!w7<A!w7$Ip!w/2RQ!sk+!w/3!t0$SQJS!w/:MQJMQIoQIo!w/%?!w/7!#;/f!/erC5S!sgA!/er$JT!|DT!/er$JUQJUp+05b!xi$p+05`p!$Th&!$Tw+Cp!#32&?!s:+cp!#;\&[p!$p64Pp!#;CC!/er~!/er95!/erB5!/er05e!#;/Q5QH!$o=%JEQJ!,-S-5aO2SJ!&f93!#;^%SJWQJLQJ4!#;/0cO2SJ!'gN9Gz!s`&YQJ5QJ6O4Q!#;Z'JHQJ9QHt!#;/H!&kr%JZ!#;/0T!{K$J!,;\-5`O2SJ[!t4'IQJ3QJ:!#;/?b!#;/D!%oQ$SJ\QHmQJ;!t>/^O2SJ!'hp&JKQJ7QHU!#;/-E!#;/%DQ>Af@!#;/0!#5[%A!#5[3AfB!#5[-!{N$B!u+0d!#5[LBO2SJ^!#:\[!:D]$J_!#6<;D!#:\0AO2SJ`!#6K=D!#6K0!sV$a!#6K2`!#6K;!:D~-J_!#9G+!#6S%aQ!ss+!#6S2!t8$bQJb!#6S9`!s%$_QJ_!#6S$B!#6S8!wp0BfC!wp/Cp+05C!wp0e!wpBIV!wa\!'wO$Jc!wa<EO1QJ^!wR>E!wR1!yA$d!wR3^!wR%I4!w<'c!w<4dQ!s]+!w<3!sz$eQJe!w<:^!s%$cQJc!w<%C!w<5!#:gf!/b%C5!/b%@5!'xM$J!/7QS5!/b%$JgQJgp+05f!y'$p+05dp!#bW&!#bf+Gp!#:l&C!s:+!s]$`p!#Nz&Wp!#m5&Up!$j<4!#:{6!/b%~!/b%95!/b%B5!/b%05i!#:gPJ4QJ!%tL%JVQJ!'z[-5eO2SJh!#7l3!$tj%JiQJ]QJF!#:g0gO2SJj!#8N8J!%&v$SJkQJGQJHO4Q!#;:'JYQJJQJ6!#:gGJ!,C,$SJl!#:g0!,4a$J!%~a/dO2SJm!t4'ZQJEQJ8!#:g?f!#:gCJ!'wk%JnQHmQJ!%wy/bO2SJo!t>'\QJ5QJ;!#:g-I!#:g%HQ>AfD!#:g1!#5h,DfE!#5h-!{A$F!tw0h!#:ZLFO2SJp!#5w[!:M8$Jq!#5w;H!#:Z0EO2SJr!#6-=H!#6-0!sV$s!#6-2r!#6-%Z!#6-&q!#6-3sQ!s]+!#6-2!sz$tQJt!#6-9!s%%qQJq!#6-$F!#6-6!wD'Gp+05GQG8!#9t;q!v{\!:M\$Ju!v{<IO1QJp!vl>I!vl1!x[$v!vl3p!#>H;I!#>H-u!w&4vQ!ss+!w&3!t8$wQJw!w&:p!s%$uQJu!w&%G!w&3!#:0f!/^ZC5!/^Z@5!/^Z$J!1cxS5!/^Z$JyQJyp+05jp+05ip+05hp!#`}&!#a4+Kp!#:5&G!s:+kp!#:]&cp!#Mv&!#wL1!#:D@!/^Z~!/^Z95!/^ZB5!/^Z05m!#:0QFQJ!+27%JhQJi!#6[-iO2SJz!#753!%7:%J{QJoQJW!#:00kO2SJ|!#7o9!%>x%J}QJXQJYO4Q!#:['JkQJ[QJH!#:0H!+2E%J~!#:00!'%'$JZ!t_/hO2SK0!t4'lQJVQJI!#:0?j!#:0D!&1r%K1QHmQJ\!t>/fO2SK!s^'JnQJGQJK!#:0-M!#:0%LQ>AfH!#Mq29Q1Lf!zl$IQ3=QGQ!#9jJJO2SK3!#5m[n!|k$K4!#5m;L!#9j0IO2SK5!#5|=L!#5|0!sV$6!#5|1K5!#9j%s!#5f%K4!#5f2K6Q!s]+!#5f2!sz$7QK7!#5f8K5!s%$4QK4!#5f$J!#5f4!vsBK!#_p,!vpS!981$K8!vp<MO1QK3!va>M!va1!xP$9!va33!#9_;M!#9_,K8!vw49Q!ss+!vw3!t8$:QK:!vw:3!s%$8QK8!vw%K!vw1!#9]e6!/]:C5!/]:@6!/]:$K;!w~S6!/]:$K<QK<!|#$p+05mp+05lp!#_S&!#_b+Op!#9b&K!s:+op!#:2&gp!#Ll&!#uG1!#9q@!/]:~!/]:95!/]:B6!/]:061O2SK=!#9`OWQJo!#9`%zQJ!$/$/mO2SK>!#6e3!#:7$SK?QK2QJi!#9`0oO2SK@!#7G9[!s`&AQJjQJkO4Q!#:3'J}QJmQJY!#9`H!'GO%KB!#8}/K!+41$Jl!t_/lO2SK!%L'&J~QJhQJZ!#9`?n!#9`D!'?i%KDQHmQJn!t>/jO2SK!#x1&K1QJXQJ\!#9`-Q!#9`%PQ>AfL!#Lj2!#5N>MO2SK!:tzSK=!:j09!tS$O1QKF!#5D=P!#5D0!tQ$G!#5D2F!#5D;!:^jZp+062!~Q%H!#5z3GQ!tQ+!#5z2!tn$IQKI!#5z9F!s%$HQKH!#5z$N!#5z2!vD8Q!#<T0NO2SKJ!vS>Q!vS1!sV$K!vS3J!vS<Q!vS^!9A9$KL!vS4KQ!tQ+!vS3!tn$MQKM!vS:J!s%$LQKL!vS%O!vS/!#9Mf!/^gC5!/^g@64!#9M$!2m\S6!/^g$KOQKO!z1$p+061p+060p!#^9&!#^H+Sp!#9R&O!s:'63p!#9z&kp!#L1&!#se1!#9a@!/^g~!/^g95!/^gB6!/^g065!#L+QiQK!+[3%K>QK?!#5u,!#:@$P!#6O3!#9y$SKQQKEQJ{!#9J/63O2SKR!#719m!s`&SQJ|QJ}O4Q!#9u'KAQK0QJk!#9JHh!so&T!#9J0N!#9J$~!t_/0O2SK!'\j&KBQJzQJl!#9J>62!#9JD!'_j%KVQHmQK1!#9J-nO2SK!%J&&KDQJjQJn!#9J-U!#9J%TQ>AfP!#9J2!#5#4S!#5#0PO2!#4|=T!#4|0QO2SKX!#4|1!ss-!sF$Y!#53;T!#53]!'}B$KZ!#533XQ!t`+!#532!t]$[QK[!#539Y!s%$ZQKZ!#53$R!#530!v2:U!v21RO2SK\!v2=!sF$]!v2<U!v2^!9HL$K^!v24\Q!t`+!v23!t]$_QK_!v2:]!s%$^QK^!v2%S!v2,!#8=f!/cPC5!/cP@6!/cP$K!9&'S6!/cP$KaQKa!yf$p+065p+06!|T$!v:$!#\U+Wp!#8B&S!s:'67p!#8j&op!#Ji&!#q;1!#8Q@!/cP~!/cP95!/cPB6!/cP069!#8=Q{QK!#[A$QKPQKQ!#6$-5O2SKb!#5B2!#8l%SKcQKWQK?!#8=07O2SKd!#5|8K0!s`&eQK@QKAO4Q!#8h'KSQKCQJ}!#8=H!$,#%Kf!#8=0`!{K$K!%i3-64O2SKg!t4'TQK>QJ~!#8=6I^!#83Bj!tD&hQHmQK!-<F-62O2SK!+j-&KVQJ|QK1!#83-Y!#83%XQ>AfT!#835!#4T3W!#4T0T!#85'!#4Q5UO2SKj!#4Q;X!#4Q]:!}+%k!#4Q2!ti-!tL$lQKl!#4`9!sF$mQKm!#4`9j!s%$kQKk!#4`$V!#4`-!ug9VO2SKn!ug<Y!ug^!9O8$Ko!ug>!tL$pQKp!ug:!sF$qQKq!ug:n!s%$oQK!$<c%W!ug'!#7Gf!4A'C5!/i6@6!/i6$K!/i6S6!/i6$KsQKs!yP$p+069p+068p!#Z0&!#Z?+[p!#7L&W!s:'6!}g%p!#Hh&kp!#nR4!#7[@!/i6~!/i695!/i6B6!/i606=O2SKt!#7JNK?QK!''/$QKbQKc!#4#-9O2SKu!#4Y2!#7y%SKvQKiQKQ!#7J0;O2SKw!#5;8K!%dI%KxQKRQKSO4Q!#7u'KeQKUQKA!#7JGK>!so&y!#7J0!6V]$K!,#d-68O2SK!#o|&KfQKPQKB!#7J7u!#7JB!$g`%K{QHmQKV!t4/6O2SK!#]I&KhQK@QKD!#7J-]!#7J%\Q>AfX!#7J2!#445X!}j%!#417[!#41TKtO6!#3|=YO2SK}QK!$qy:!sF$~QK~!#3|8!u--YO2SL0QL!#kHS6>!~A$L1QL1!#4i$Z!#4i+!u%6ZO2SL2QL2!u%:!sF$3QL3!u%D!sP$4QL!::/S6!/lg$L5QL5!u%%!w`$!#6jh!4/4C5!4/4@6!4/4$L!8>AS6!4/4$L7QL7!w^$p+06=p+06<p!#WM&!#W\+_p!#6o&[!s:'6?p!#7?%67p!#G8&!#k_1!#6~@!4/4~!4/495!4/4B6!4/406A!#G3PKQQK!+0i$QKuQKv!#3D-=O2SL!&8A3!#7>%SL9QK|QKc!#6g0?O2SL:!#5v9!'9<$SL;QKdQKeO4Q!#7:'KxQKgQKS!#6gHP!so&!&9A0L!9l?$Kf!t_/<O2SL!&9A&KyQKbQKTO!#XJ>>!#XJCK!&<s%L>QHmQK!,2E-6:O2SL!&:'&K{QKRQKV!#6q-a!#6q%`Q>Af\!#6q2!#3U2\O2SL@QL@!#3U9]O2SLAQLA!#3UC!sP$BQL!:3,S6B!}/%CQLC!#3U$^!#3U&!t_6^O2SLDQLD!t_D!sP$EQLE!t_TC!t_%FQLF!t_%_!#9p$!#54d!3teC6!3te@6!3te$LG!uJT!3te$LHQLH!w:$!~&$p+06@p!#TD&!#TS+cp!#59&_!s:'6Cp!#5a%!#E&$3p!#gF4!#5H@!3te~!3te95!3teB6!3te06E!#54QcQK!#AU$QL8QL9!}_/AO2SLI!~94!+?N%LJQL?QKv!#540CO2SLK!~s:g!s`&LQKwQKxO4Q!#5_'L;QKzQKe!#54H!+FP$SLM!#540G!#54$!&Ke-6@O2SLN!t4'<QKuQKf!#54?B!#54D!,7C%LOQHmQK!#|Q-6>O2SL!#j,&L>QKdQKh!#54-e!#54%dQ>Af`!#544!#330`O2SLQQLQ!#33CaO2SLRQLR!|gT!/`:$LSQLS!#33$b!#33$!t=@bO2SLTQL!$eQS6G!t=%UQLU!t=%cO!0<Xf6!3bXC6!/NW@6!/NW$LV!uHT!0,,$LWQLW!vn$!}>$p+06Dp!#QE&!#QT+gp!#4M&c!s:'6Gp!#4u%!#B`$7p!#cQ3!#4\A!/O5~!/O595!/O5B6!3bX06IO2SLX!#4KOvQL!&Q4$QLIQLJ!|v/EO2SLY!}P4!#OQ%LZQLPQL!%8m06GO2SL[!~2:!#au%L\QL:QL;O4Q!#4v'LLQL=QKx!#4KHu!so&]!#4K0!-X\$L!-{B-6DO2SL!'Kp&LMQL8QKy!#4K?F!#4KDd!tN&_QHmQL!%;--6BO2SL!,Pc&LOQKwQK{!#4K-i!#4K%hQ>Afd!#4K1!~l>dO2SLaQL!/x1KLXO6SLbQLb!~b%fO1g04SK!sx%!&:9&ffgfdO5g04TcfgO1!8Kw$V8SLcQ1Lfhg04WFSLd!-hL%@!2Js%g04XdSLeO2O1!|#'O3SLfO4Q1\Q!sc&QLe!s^5ZI!s[3g!s[0g04[RSLh!s`5\hSLi!sc3jO4!t=,i!s[%g04^MSL!0[v&!-rV+!s`0!11J&!#5oeP!#5oC!8||@6!8||$Lm!#5oS!;9x$LnQLnp+06Kp+06J!~j$p!#PO&!#B<+lp!#P^&h!s:'6Lp!#6I-!#CC,!#a~0!#60;5!8}-~!8}-95k!#5oB!;:Y06N!#C9PL>QL!%G+$!~7,FO2SLoQL!+Sk-6JO2SLp!~~4w!~~&qQLKQLO!#5y0LO2SLr!#3`8L!%21%LsQL^QLM!s^/HO2SL!&hL&L]QLIQL<!#6-GL!#Qa&u!#6-0m!#6-$!$P3-!#99$!&i43!#8r%SLwQL`QLJ!#6??K!#6?CL!&dK%LxQHmQLLO4Q!#9''L\QLNQL!$cA/n!#62%mQ>Afi!#621!~[%jQLdQ!#4,0kQLeQ!#3c0kQLhQ!#39,kQLiQ!~g,!sM'l!s`5l!s`2l!s`,!#3Gf!;?bC6!;?b@6!9%g$L!0M3S6!;?b$LzQLzp+06O!|=$p+06Mp!#Nb&!#A;'!#AJ$l!s'+!s:$Pp!#3t%6Hp!#BB/!#^[0!#3[;5k!#3G~!#3G9o!#3GB!;@@06R!#3GQOQL!'lg$QLpQLq!|p/NO2SL{!{y4!%S|%L|QL[QL_!#3:0PO2SL}!|[:I!s`&~QLtQL]O4Q!#3e'LsQLYQLM!#3,H!'qg$SM0!#3,0!8Lr$Lw!t_/MO2SM!&rq&LuQLoQL!$IX?6O!~tEN!tN&2!~t$!$\:-6KO2SM!%WQ&LxQL^QLL!#3%,62!#3%$61Q>Afm!#3%7n!~45o!~42o!~4/!sK'p!sK2p!sK'!~Wg!&~e$M4!~Z@!;DP@6!'&z$M!%g?S6!'#0$M6QM!t5$!{_%p+06Qp!#Lt&!#M'+!w,$0!s'+!s:$Tp!#3/%!#?,$Dp!#[J&!#\%0!~n<5!'#0~!'#096!'#0B6!;Dz06V!~ZR_QL!$S{$QL{QL|!{,/RO2SM7!{_4!'xr%M8QM3QLq!~Z1TO2SM!/I^9LY!s`&:QLrQLsO4Q!#3,'L~QLv!~n$!~ZG!$D;%M;!}w0M!+8#$L!'$o-6QO2SM<!sb&M0QLp!~{$!~Z>S!~ZE!'%U%M=!~Z$x!t>/OO2SM!w<'M2QLt!~{$!~Z,6!~Z&5Q>Afq!~Z8r!}z2s!}z'g04_Z!#M%/63ftQM4Q5yfqp+02I!<&X%4`mSM?Q1L!sE'!sc$b7SM@!s;0!#3A$!sP%u!z#A!;H;$MA!0K\$!sn%uQ!s6'!#3de!8gm$MB!#3d?I!sjAZ!sj%!%WPS6!%s}$MDQM!~v$Xp+06W!|_$p!#Ji&!#Jx+9p!#Jx&5!s:+Yp!#4>/!#?J+Gp!#[J3!#3}74!#3d~!#3d98!#3dB[!vn%E!vG,[!#3gQxQLr!#Kd1SO2SMFQM=!s;/WO2SMG!|y4!%W`%MHQL}QM!+/y06YO2SMI!}[:p!s`&JQM<QM0!s^/UO2SM!#Zl&M;QL{QLu!#4%GM!%/{%ML!#4%0!%Wm$M!%Cd-6VO2SMM!tf4!$cj%MNQM>QL|!#4:?X!#4:D!%Fp%MOQHmQL~O4Q!#6~'M:QM1QLs!#4,-;!#4,%:Q>Afv!#4,1!~f%wQME!~C/x!y9A\O4!0]D%g04c@!#4M08fyQMBQ5yfvp+02NO8Q1\!0@t%MB!#uh%NQ3=!sL%O2SMPQ!:qi/!9:,$!7;V$!&8V$MPQ5!+k$%5N!sl$O!$,4'!9C]D6^!{9%Q!tK0Q!tK&R!tK29!tK4R!tK0QO!$<Bk!8Ks$MS!#5U?N!sjA_!sj%!#kKT!&ZZ$MUQMUp+06]!xG$p+06[p!#L|&!#AC+>p!#M3&:!s:+^p!#6//!#NS'!#BJ$!#[00!#5n79!#5U~!#5U9=!#5UB!%io$MV!vG,`!#5UQ~QM<!#5U1XO2SMWQMO!s;/\O2SMX!#3u3!%x[%MYQMKQM:!#5U0^O2SMZ!#4W9!$;a%M[QMMQMN!s^/ZO2SM!-:-&MLQMFQM8!#BXH!,9^%M!#iC0M!%R;$MH!t4/[O2SM!,9M3!#8[%SM_QM9QM=!#5U?]!#5UD{!su&`QHmQM;O4Q!#8_'MJQM7QM0!#5U-@!#5U%?Q>Af{!%'L2!#4E$V!~x-!y5A!8Wg$Ma!#3C%b!#3C1<!#3C3b!#3C/a!#4f+!#45%S!sp&c!sp2=!sp4c!sp0S!#43jf!uH%d!#43?R!sjAc!sj%e!#43S!&Ql$MfQMf!v|$p+06`p+06_p!#NU&!#Ae+Bp!#48&>!s:+bp!#4`&Zp!#Bl/Pp!#[t3!#4G7=!#43~!#439A!#43B!%bs$Mg!vG,d!#43PM:QM!#[#%MXQMY!}\/`O2SM!%KE3!#4b&MIQM!#g81bO2SMi!}D9MF!}D&jQM\QMLO4Q!#4N'M[QMGQMN!#BEH!%L3%Mk!#3n0!'/c$M!#iM/_O2SMl!t4']QMWQMH!#3]?a!#3]CM!%KB%MmQHmQM!#y`/]O2SMn!t>'`QMMQM!#g#-6D!#3j%C!/gV$1!%_-2!~J&g!~J$!~G2?!~G3!#41B!8</$Mo!ss%!~r/oO2O2g04dUSMp!'1@$Md!'7\/20!'7T'Mq!tb$d!/9l$Mrf9!'1m96AO2O2SMs!$KY86DO1O2SMt!$XgY!/--&MuO2SM!2rf%3hQMsO1SMwQ!&vb$MtO1SMx!s1$uO1SMyO2SMzO2SM{!&`d8MsQMw!&_m%MwO2QMvQMz!&`dJMtQM!-p;&MxO2QMuQM!:[8&My!&`d'5`O4SM|QM{!&`gy6l!v>'}O1SM~Q!&^~'M}!w?$N0!&`jf6!-hj$N1O1SN2!t3,N1!t3%3!&`m>6!-hp$N4O1SN5!sc-!'/8$N6!0B5~!0B'K:!'/2+5:Q@xO3SN7!&]s&!0AhDNf0!-~^$!-wk$!&OV$!#7oA7!+b~$N8!0Ap~!0Ap~212Pg04ehSN9QMrQ6LQ!{SGM~Q!zUVN2Q!y~+N5Q!yMn!0HY3!'8=$!yOJ2QAMQAS!yAB!0l7&LO2f!-j[$<SN:!s/$!x_fSN;!s/$!&x5~!&x5/!#Ey%1[Q3A!xh%O2SN!9eW%N<!+s%%!#9%:B!#3T$=!#9%9!'>d$N>!#5iYg!#5i%N?O2SN@!#9%'N=O1SNA!#9%%N>O1SNB!s1$?O1SNCO2SNDO2SNE!#9%8N=QNA!#82%NAO2QN@QND!#9%JN>QNB!sd'BO2QN?QN!,B2&NC!#9%+aO4SNFQNE!#9%z!<~K%SNGO1SNH!#77,!s7$IO2SNJ!#9+gQ!xV%KO1SNL!t6-K!xO%M!#9+?V!sK%NO1SNO!sc-!-,q$NP!~];g04fOSN!9nnC7=!#6|$R!#@q$N!+$-$!t7&N!,8p+!{A%!'4%'A!s~D!1Z0$NU!/5O$!{p%!&nJ-!#4NFf8!0vk$NVQ=uf;!s3&W!+3-+!&d<W!/^D]!0V;+!/^D84O6SNXO7SNY!&eHO9!{e$7Q>3O3!:HG,}O1SNZO2SN[O!'3R$!&ew'!sJ$MqO2O3SN\!&e|O!s+$!:D^-!#4s%f!yh$]f!zl$^Q!9}P$1O!&fG$!y4%_f2O2QNZO2!s<%MqO2SN`!&f^6!s+$Q!#V=$!yEFG!yE%a!yE,SNb!zJ%NbQNafPO!:Dn$<i2s!0xd%!#>n$s!s+$!#8Q$!#>h^!sn%!+69~!+692[!#>f~!#>f{!+=5W!#>{E!&}d+Nc!+SCN!#Ev'SNd!{gCSNeQ1GQ6n!#57&_!zy1SNff0QN8p!-ts$!sa$!'99~!'99|8g04g@SNgQ1L!'\^%=g04hMSNhQMr!'fE&4O1O1SNiO2Q25O2Q4dQ!<TV%C!'n/$NjQ29Q1DO1O3SNkO4g04hmSNl!s~&DQ3=QNh!#T?C!8RY$!~;$!t<+SNmQNkQ4jQ4!:rL$f0Q=VQ1o!s6'!s-'O2SN!wy%!0<z%!$ID'SNo!#@58!sh'!sX'!#?H$!s^-p!sI4NpO<SNqQ!#?]FNHQ!#>\UNLQ!#>,'NOQ!#=T<!#I3~!#I351!v:2r!|f$r!#ICBNo!#I;+!#6<$!|4~!|4x4Q1oQ1q!zA-O!$~w$DQNk!#C=$teO8Q1VQ1BQ>7O1SNug04jBSNv!{h,W!{k$!+np,!zy-4Q1JQ>7!+rX%!z2'!,mC$4jQNk!,mD%NwO3Q<}Q1GQ!+=n$!|cFh!|c8!8]:&GQ1VQNuQ!tx+FQ3Wf0!tj0Nw!%]m%jf0QNxQGmQNx!+;`$!sb1EQ3W!sA$!sc2!+=6$g04kGSNy!u$Di!u$+SNz!:$E%NiO2SN{O2!#?s/0O2SN|!/_/%!6_B'!#`2$~!#4d$}O1SN~O2SO0O!'Db&jSO!'ZM$!#8-$yQNz!#?4$!#NH$QQO2QO0O2g04kdSO3!sF%!#Na:D!xr$O4!#Na9G!|=$O5!#KIYi!#KI%!s'%7!#Na'O4O1SO8!#Na%O5O1SO9!s1$6O1SO:O2SO;O2SO!;5o8QO4QO!/J#&O8O2QO7QO;!#NaJO5QO9!sd'9O2QO6QO!+a&&O:!#Na+cO4SO=QO<!#NazoO2SO>!v<%?O1SO@!#Lo+O?!wB%A!#Nag!y4$SOBO1SOC!t3-B!t3%D!#Na?X!sK%EO1SOF!sc-!#To$OG!#83kNeQN!$g5B7!$j}$OHp!/1a$pB!'<e~!'<e~Q!yrGO@Q!xqVOCQ!xB+OFQOGQ!#\$~!#\$4SOIO4g04lESOJ!#40%O0QOI!uj~!uj5!1MG$!#6?$K!1MG+N!7Ds%1[QO0!#GE&SOL!s/'M!1MG/N~!1MG3ON!1MG/!sk,pB1!sF$O!{xkf=!#Ui$OPQOLQ!#K_tN\QAMQ!/sy$AOQ12!:Bx$3SOQ!#K:&O!+bVIN7QAMg04m1!ss$S!s|0N}O1O3O3SOS!#TxIQ1G!#TO$f0QMqO!:JJ$SOTQ3QQN_Q6A!yi%O2SO!+bw1!#3FBK!#3F$Vp!/@I$!tC$<i2t!#Sz%!s7%!;2M$!#3Wjs!sz-!#D$~!#D$-5O4QNhQNz!#?e$OWg04mTSOX!s9%!}?~!}?5!#l0~!#l0N5!#\j&NiO2!#IsB!#33%i!#l8,OY!s/$!#I{~!#I{v3O6!#l7+O!4<\%OW!|M$O2Q!#~d$!1tX@6j!|D%ZQ!#~p$OZ!+7n03!#`Z$O[O1SO\O1O1SO]O1SO^O2SO_f=!#EW:E!#@#$`!#EW9!'q$$Oa!#B?Yj!#EW&bO2SOc!#EW+`O1SOd!#EW&aO1SOe!s1$bO1SOfO2SOgO2SOh!#EW9`QOd!#D`&dO2QOcQOg!#EWKaQOe!sd'eO2QObQO!0QB&Of!#EW+dO4SOiQOh!#EWy70O2SOjO6SOkO2SOlO1SOm!#Ch,!--m$On!#EZgT!xY%oO1SOp!t3-o!t3%q!#EZ?Y!sK%rO1SOs!sc-r!s>%tQOKQOMQONQ!#<llQ!#<eG!$#UM!#4'$O^O2O3SOu!$#]UO^!$#]L!5PA$Ov!$#]/!#:w~!#:w~!#:w'QN9QO_Q6LQ!|$GOmQ!z|VOpQ!zM+OsQ!yt~LQ!#~\%!w^xSOw!s/$!#~n~!#~n<!wl$O2SO!99H%Ox!#~nAF!#3#$y!#8Z9I!~I%z!#8ZY!/wn&O{O2SO|!#8Z+yO1SO}!#8Z&zO1SO~!s1${O1SP0O2SP1O2SP2!#8Z9yQO!+CD&O}O2QO|QP1!#8ZKzQO!-4P&O~O2QO{QP0!s7&P0!#8Z+eO4SP3QP2!#8Zz!uZ$4!vA$P5O1SP6!#6e+P!1w3$P7!#8Wg!,N@$P8O1SP9!t3-8!t3%:!#8W?!+0:$P;O1SP<!sc-!,Fm$P=!}aH!#~uECO4O1SP>QO^O2SP?!#~u-P?O2Q!#~j0QN8!sP$!#~GYQNVQ=uQNWQ=pf>Q4bO1QOL!#~C^!#}7VOu!#}7$!#||&!#|fa!#|R3!vi%@!#|R+!#|Hg!;9,$PA!wF,SPB!wu%PBQPAfS!#|H+u!#OL%!'d{$u!s+$!#|Npt!t$-!#|Z~!#|Z4!#;V~!#;V~!#;V0!#X3W!#|?P!#BX'SPC!#|?CPDQ!#|?-P@!#|?1PEf0QOvp!/eP$!sa$!#BH~!#BH~!#BH1O8Q!#|L'G!#qg%O_!#q?+QNkO4Q!#{o'H!#r2I!9%9$!}b$!#r2+PF!#{o6NnQNoQNqQ!#;?FP6Q!#:>UP9Q!#9g'P<Q!#96I!#CqY!x3/!y/~!y/~!y/%4Q!#y+'!#vA-H!#xw%P!,y$,O!#vN3!#xQQl!yE8G!#xQ:J!#xQAPGQGmQPG!#xQ6IQ3W!sA$!#xQ7Q!#xLEm!t{+SPHQN{O2Q!#wT1PH!#:@%!6GF%PIQO0O2QO3!sA%!#GB:!0vj$P!/^S96!$Aa$PKQNGO2SPL!#F\'PJO1SPM!#F\%PKO1SPNQNIO2SPOO2SP!+P'9PJQP!+OE&PMO2QPLQP!+P'KPKQP!+Or&PNO2QNGQN!,fk&NI!#FT+gO4SPQQP!+P'z73!#Il%PRO1SPS!#D_,R!vQ%T!#FQgW!we%UO1SPV!t3-!$Wz$PW!#FQ?\!sK%XO1SPY!sc-!#vv$PZ!#4A}PDQP!01JB7O!#B?$[p!/2V$!~c$!#VL~!#VL~!#VL2!z;GPSQ!y=VPVQ!xf+PYQPZQ!#T<~!#T<4SP\O4QOJ!#3^%O0QP\!ue~!ue6!#DR~!#DRT!#twJOuQAMQ!#tWO!#tE$P@Q!#t:4Q!|E%g!#DI~!#DI~!#DI9!#sd%PH!#sd$P]QOX!s4%!yy~!yy~!yy4!#rI%!wp~!wp~!wp/!#r[/P!6C+%P]!#r[&!2e~~!2e~/6Kp+01!+-U@6!96%%!#`A&nO2OBSP^p!>'C$Q=FQP^O1Q1\!;_K~!;_K%!=_d@6!9%#$O>!;_k-Oj!;_kS71!#<K$_!w_%3=QP_Q!;^^/!#3V,!;iNf7!'%aC6!'%a@7!'%a$P`QOkQOk!wn$p+06mp+06lp!%%X&!%%g+O!xl'!s'%!s:$op+06hp+06gp!%'/&^p!%8P4Zp!%Fa&!%G@1!'%'~!'%'96Nf0QP_QP4!%%{OmQMi!%701iO2SPa!$~u,!0DJ%Pb!sL/mO2SPc!%#I3!/Ku%Pd!sP,fO2SPe!sJ-!-Q=%Pf!%&b0oO2SPg!%$I9!&m}%Ph!sV,gO2SPi!sJ-!&>P%P!0>o-6kO2SPk!sv4!&mM%Pl!sP,dO2SPmQM!&o_H!s]+aO!&_}%Pn!s;%!%&z%P!&^R$!tA,!%`s%Po!tm/lO2SP!%n=3Mn!sR&q!sP,eO2SPr!sJ-!%-{$!%+B?!'&rDMl!t8&sQHm!s=-!''1%Pt!t{/jO2SP!&RQ3M!%UO%Pv!sP,cO2SPwQMj!%+q-!''I%6P!%+q%M!%+q-!#Zf$!#67~!#67$N!|3&!0>,$V!2zcB72!#3V$xQPxO3g04n=SPy!ts~!ts$OQPx!tK%!#7f,!#PD'4O2SPz!#7sT5!uA%{!#7s+{!#7s~07!'$/C6!'$/@74!u$%|!#S_JPzO6SP}QP}!v\$p+071p+070p!%;5&!%;D+Sp!#8L&O!s:'73p!#8t&k!tl%!%<,&!%<d1!#8[;!'#}~!'#}96Rf0QP{!y5,!'#]QPfQPe!#8Q$PcQPd!~O-!#vt$!,aW3!#9$%SQ0QPuQPb!#7m/73O2SQ1!#3t8P!'#]%Q2QPkQPlO4Q!#8@'!#8%-hO2SQ3QPj!#71GP!%Gd%Q!#5_0P|O2O2QP!%qq-70O2SQ!+0z&PnQPaQPo!#6B>72!#6BCP!%~k%Q6QHmQP!&Qs/nO2SQ!%gU&PsQPiQPt!#5k-!'#j%6T!#5k%Q!#5k/!}G$!&@A'P|QP|O3Q!#4/~!#4/$RQP{!yb%!#4/67O2!#4+T!&yt$Q!;jf'QQ8!#4+=3Z!#`M&!s/~!s/?!2`Q$!s/>1\!2H\'!=IZA7!2eI$Q9g04oISQ:!;O[;7IO4SQ;O1fAQ6GQQ;O1!3g287IO4!9aF87IO!-ro+!3:Y&!3QT?!tm$3O1!3gd8!t8%!uM;f@f?!8M18!sD$8f>f7f6!6ZR8!t$%!uT;f5f=!5@38!s^%\!s@:g050VSQ<!|,;!sL$5g051dSQ=!sk8f3O5f2OHO4!xS1!zs$9g0531SQ>O2SQ?g054BSQ@f<!4gvE!w/%f:f;f4f9f1f0O!'fS$g055OSQA!u&?!?X/$f>f=f<f;f8f7f6f5f4OA!sg%6^SQB!~u?!~G9f!t',<O<!sq%7jSQC!sq8!#3aO!vQ$Q?!t/%:f9O?!t,%99SQDg05:KSQE!t}Q7IO7SQFO!3Xt$!+r-$!%dg&5!:Fg%5o!#3X%pB012USQGQQF!,&w$!s$'i2v2p!sF%vO2i2w2!<Gm%wO2i2x4pad!s6%xO2i2y4pad!#@E$yO2i2z2ao!s4$zO2i2{3rs!25P${O2i2|4pa!s6&|O2i2}3eof!s5$}O2i2~3how!s5$~O2i302t!sq$30O2i312ti!s4$1O2i322n!sB%2O2i332n!sB%3O2i344skip!s6$4O2i355star!tE$35O2i364out!sG%6O2i373in!s5%7O2i383nx!sT%8!#Cnf!'3`C6gQQ8!#p+S!'3=$QHQQHp+076p+075p+074p!&$G&Vp+06Up!#T'&S!s'+Up+077p!#D&&op!#T{&fp+06ep+06dp!#CiC!'3=~!'3=96!'3=B7!'3=07!'3=QPbQP!&MS$QP~QQ!%r`-75O2SQ!&\z3!#DL%SQJQQ7QPd!#Cu07O2SQ!&\z9Q!%rv%QLQPgQPhO4Q!#DH'Q2QPpQPl!#ChH!/y3$SQ!&\z0Q8!#Ch$!'U`-74O2SQ!&\z&Q!#FS$q!#Ch?6!#ChD!#Fp&OQHmQPs!t>/2O2SQ!&\z&Q6QPkQPv!#Ch-!'3G%6X!#Ch%U!%XH/1Q!#@s~!#@snhQOVQ!#@K>KO4SQQ!#@K'Q!#@K;K!#@K;K!#@KSK!#@K?K!#@K;K!#@K?K!#@KCK!#@K;K!#@K?K!#@K;KO4Q!#@F?KO5Q!#@A8K!#@A9hQ3=!w|$>O2SQRQ!#@7JK!#@79Q!#@2?K!#@2?Q!#@,Vh!s~,!#@,$Q!#@$ihQQR!t&%!#@$&QQDQ!#?vSKO7SQS!#?v'QGQQS!#?R0p!#?L%p!#?F%p!#?>%p!#?6%p!#?0%p!#?%%p!#>y%p!#>r%p!#>k%p!#>e%p!#>_%p!#>Y%p!#>S%p!#>K%p!#>B%p!#>:%p!#>3%Q!#3j~!#3jkiQOv!#3j?LO4SQTO1fBQ6GQQT!#3j;L!#3j;L!#3jSL!#3j?L!#3j;L!#3j?L!#3jCL!#3j;L!#3j?L!#3j;L!#3jBL!#3j;L!#3j9iQ3=!w|$>O2SQU!#3jKL!#3jWL!~j$B!#3jni!s~,!#3jpiQQU!t&%!#3j_LO7SQV!#3j/V!#3j~!#3jZ!#JhHQNU!#JH?!'Fa@7!'Fa$QW!#JkS!'Fa$QXQQXp+07:p+079p+078p!#wf&!#wu+[p!#Jp&W!s:'7!#E3$p!#gL&kp+06jp+06ip!#x|/!#K#;!'Fa~!'Fa96Zf0QNR!u|,=!#JKQdQQ!%xC$QQIQQ!%x@-79O2SQ!&rz3!#Jz%SQZQQPQQ0!#JK0;O2SQ!&rz9P!&?A%Q\QQ1QQ!tB$!#Jv&QLQQ5QPh!#JKHc!so&!&0]0QWO2O2QQ!t_08O2SQ!&0]&QMQP~QPn!#JK?:!#JKD!0GL$SQ_QHmQQ6!t>/6O2SQ!&rz&QOQPgQP!&?0/!'FH%6\!#JK%Y!%{m2!#=V~!#=VdkQPA!#=V?NO4SQaO1fDQ6GQQa!#=V;N!#=V;N!#=VSN!#=V?N!#=V;N!#=V?N!#=VCN!#=V;N!#=V?N!#=V;N!#=VBN!#=V;N!#=V9kQ3=!w|$>O2SQb!#=VKN!#=VWNf@f?fD!#=Vnk!s~,!#=VpkQQb!t&%!#=V_NO7SQc!#=V/c!#=V~!#=VT!#3Y~!#3YclQP[!#3Y?OO4SQdO1fEQ6GQQd!#3Y;O!#3Y;O!#3YSO!#3Y?O!#3Y;OO4fA!#3Y;O!#3YCO!#3Y;O!#3Y?O!#3Y;O!#3YBO!#3Y;O!#3Y9lQ3=!w|$>O2SQe!#3YKO!#3YWOfAf?fE!#3Ynl!s~,!#3YplQQe!t&%!#3Y_OO7SQf!#3Y/f!#3Y~!#3YR!#J%IP>!#J%?!'Yx@7!'Yx$Q!6@?S7!'Yx$QhQQhp+07>p+07=p+07<p!$1H&!$1W+_p!#J-&[!s:'7?p!#JV%77p!#ms&!$DT1!#J=@!'Yx~!'Yx96!'YxB7!'Yx07!'YxQQ0QQ!',;$QQYQQ!',$-7=O2SQ!1aj3!#Jx%SQjQQ`QQJ!#JI0?O2SQk!#H08Q!+V1%QlQQKQQLO4Q!#Jt'Q\QQNQQ2!#JIH!,<7%Qm!#JI0!8q&$Q!'0K-7<O2SQ!&Ex&Q]QQIQQ!$At?7!'YxDP!'N'%QoQHmQQ!&Wb-7:O2SQ!$C`&Q_QQ1QQ6!#JI-!'Yx%6`!#JI%]!#JI~!#JI>!#=eOn!zCA!%d+$Qq!#>0?QO4SQrO1fGQ6GQQr!#>0;Q!#>0;Q!#>0SQ!#>0?Q!#>0;QO4fC!#>0;Q!#>0CQ!#>0;Q!#>0?Q!#>0;Q!#>0BQ!#>0;Q!#>09nQ3=QQq!#>0%s!#>0KQ!#>0WQfCf?fG!#>0nn!s~,!#>0pnQQs!t&%!#>0_QO7SQt!#>0/t!#>0~!#>0L!#3k~!#3kZ!#>xA!=:K$Qu!#3k?RO4SQvO1fHQ6GQQv!#3k;R!#3k;R!#3kSR!#3k?R!#3k;RO4fDf@!#3k9R!#3kCR!#3k;R!#3k?R!#3k;R!#3kBR!#3k;R!#3k9oQ3=QQu!#3k%w!#3kKR!#3kWRfDf@fH!#3kno!s~,!#3kpoQQw!t&%!#3k_RO7SQx!#3k/x!#3k~!#3kJ!#mpJa!#Jm>7!'oY@7!'oY$Q!'F}S7!'oY$QzQQzp+07Bp+07Ap+07@p!$8`&!$8o+cp!#Jr&_!s:'7Cp!#KB%!#mz$3p!$Vz4!#K%@!'oY~!'oY96bf0QN!=<_+7!'o9QQJQQ!1#^%QiQQ!$eI-7AO2SQ!'F]3!#J|%SQ|QQpQQZ!#JM0CO2SQ!'F]9Q!'DD%Q~QQ[QQ\O4Q!#Jx'QlQQ^QQL!#JMGQ!$eY%R!'F]0Q!'F]$Q!11v-7@O2SR!$:K'mQQYQQM!#JM?!'o9DQ!&zW%R2QHmQQ!&kw-7>O2SR!'F]&QoQQKQQO!#JM-!'o9%6d!#JM%a!#JM~!#JM5!#=WN21!}bA!/Ju$R4!#=W?TO4SR5O1fJQ6GQR5!#=W;T!#=W;T!#=WST!#=W?T!#=W;TO4fFfB!#=W9T!#=WCT!#=W;T!#=W?T!#=W;T!#=WBT!#=W;T!#=W821Q3=QR4!#=W$R6!#=WKT!#=WWTfFfBfJ!#=Wm21!s~,!#=Wo21QR6!t&%!#=W_TO7SR7!#=W-R7!#=W~!#=WD!#3Z~!#3ZQ2!#3Z@!'Ra$R8!#3Z?UO4SR9O1fKQ6GQR9!#3Z;U!#3Z;U!#3ZSU!#3Z?U!#3Z;UO4fGfC!#3Z9UO4f8f?!#3Z=U!#3Z;U!#3Z?U!#3Z;U!#3ZBU!#3Z;U!#3Z92Q3=QR8!#3Z%:!#3ZKU!#3ZWUfGfCfKf?!#3Zl2!s~,!#3Zp2QR:!t&%!#3Z_UO7SR;!#3Z/;!#3Z~!#3ZB!#J'IOV!#J'?7QO!;RRS7!++q$R<QR<p+07Fp+07Ep+07Dp!$7U&!$7d+gp!#Ie&c!s:'7Gp!#J5%!#mY$7p!$],3!#ItA!++q~!++q96ff0QQ9!u|,I!#I`QZQQ!$7A$QQ{QQ!']c-7EO2SR!3~U3!#J7%SR>QR3QQj!#I`0GO2SR?!#GG9!%+y%R@QQkQQlO4Q!#J3'Q~QQnQQ\!#I`H!'^T%RA!#H}/O!6KH$Qm!t_/DO2SR!0[l&R0QQiQQ]!#I`?!++NDQ!'`^%RCQHmQQ!%1i-7BO2SR!0\:&R2QQ[QQ_!#I`-!++N%6h!#I`%e!#I`~!#I`+!#<{O!0g[@7!/K-$RE!#<{?WO4SRFO1fMQ6GQRF!#<{;W!#<{;W!#<{SW!#<{?W!#<{;WO4fIfE!#<{9WO4f8fA!#<{=W!#<{;W!#<{?W!#<{;W!#<{BW!#<{;W!#<{94Q3=QRE!#<{%G!#<{KW!#<{WWfIfEfMfA!#<{l4!s~,!#<{p4QRG!t&%!#<{_WO7SRH!#<{/H!#<{~!#<{<!#3I~!#3IH5!#3I@!'um$RI!#3I?XO4SRJO1fNQ6GQRJ!#3I;X!#3I;X!#3ISX!#3I?X!#3I;XO4fJfF!#3I9XO4f8fB!#3I=X!#3I;XO4f5f>!#3I9X!#3I;X!#3IBX!#3I;X!#3I95Q3=QRI!#3I%K!#3IKX!#3IWXfJfFfNfBf>!#3Ij5!s~,!#3Ip5QRK!t&%!#3I_XO7SRL!#3I/L!#3I~!#3I:!$82J[!#I>?;QOv!#I>SL!#I>$MQRMp+07Jp+07Ip+07Hp!$6j&!$6y+k!#IC'g!s:'7!wN$Dp!#l&&!$0~$p!$[X-!#IR@6!4nS~!4nS96!8k|B7!8k|07M!#I^QjQR!4>B%R=QR!+KY-7IO2SRN!#Fc3!$ZP%ROQRDQQ|!#I^0KO2SRP!#GE9!%QV%RQQQ}QQ~O4Q!#J1'R@QR1QQ!$~WHQ!$}/%RR!#I^0!/_~$R!%$l/HO2SR!2{V&RAQQ{QQm!#I^?J!#I^D!'s~%RTQHmQR!%XV-7FO2SR!,EE&RCQQkQQo!#I^-m!#I^%!4qI%1i!#I^~!#=2P!+Y{@7!'~O$R!$~M@ZO4SRWO1fPQ6GQRW!#=2;Z!#=2;Z!#=2SZ!#=2?Z!#=2;ZO4fLfH!#=29ZO4f8fD!#=2=Z!#=2;ZO4f5f@!#=29Z!#=2;Z!#=2BZ!#=2;Z!#=297Q3=QR!$~M%RX!#=2KZ!#=2WZfLfHfP!$%e$!#=2h7!s~,!#=2p7QRX!t&%!#=2_ZO7SRY!#=2/Y!#=2~!#=24!#38~!#38?8!#38@!+-q$RZ!#38?[O4SR[O1fQQ6GQR[!#38;[!#38;[!#38S[!#38?[!#38;[O4fMf!:r79!sD$8fE!#38=[!#38;[O4f5fA!#389[!#38;[!#38B[!#38;[!#3898Q3=QRZ!#38%\QQ@f=!#38F[!#38W[fMfIfQfEfAf=!#38h8!s~,=!#38o8QR\!t&%!#38_[O7SR]!#38/]!#38~!#382!%I5f!8q-C7!8q-@7!8q-$R^!#J#S!8q-$R_QR_p+07Np+07Mp+07Lp!$5|&!$63+o!#J+'k!s:'7Op!#JT%!#lI$?p!$[V3!#J;@6!8q-~!8q-96nf0QQ!0K'+7Q!#I_Q|QR!0Eb$QRNQR!$Vs/MO2SR!4`s12!#J6&SRaQRUQR>!#I_0OO2SRb!#GF8R!$4`&cQR?QR@O4Q!#J2'RQQRBQQ~!#I_H!+,i%Rd!#H|/R!0:#$RA!t_/LO2SR!%y#&RRQR=QR0!#I_?N!#I_D!$}k%RfQHmQRC!t>/JO2SR!%hU&RTQQ}QR2!#I_,71!#I_$70!#I_%m!#I_v!#=DO!~0B!+Ik$Rh!#=D?]O4SRiO1fSQ6GQRi!#=D;]!#=D;]!#=DS]!#=D?]!#=D;]O4fOfK!#=D9]O4f8fG!#=D=]!#=D;]O4f5fC!#=D9]!#=D;]!#=DB]!#=D;]!#=D9!{;$Rh!#=D%jQQ@f?!#=DF]!#=DW]fOfKfSfGfCf?!#=Dh:!s~,?!#=Do:QRj!t&%!#=D_]O7SRk!#=D/k!#=D~!#=D+!#3#~!#3#6!9MG@7!+H}$Rl!#3#?^O4SRmO1fTQ6GQRm!#3#;^!#3#;^!#3#S^!#3#?^!#3#;^O4fPfL!#3#9^O4f8fH!#3#=^!#3#;^O4f5fD!#3#9^!#3#;^!#3#B^!#3#;^!#3#9;Q3=QRl!#3#%nQQ@f@!#3#F^!#3#%<!#3#O^fPfLfTfH!#UY%!#3#e;!s~,@!#3#o;QRn!t&%!#3#_^O7SRo!#3#/o!#3#~!#3#&!#kSIRE!#Hu?CQR!,Y\S7!5=l$RpQRpp+07Rp+07Qp+07Pp!$4n%!$4},3!#HW'o!s:+!yx$Lp!#k]&Cp!$Y;3!#Hf@6!5=l~!5=l972f0QR!$XM,U!#HRPR>QR!2fQ%R`QRa!#D}-QO2SRq!#EW2!#I%%SRrQRgQR!+D-07SO2SRs!#F98R!0kB%RtQRPQRQO4Q!#H}'RcQRSQR@!#HRGR!,&R%R!,+30R!,%1$R!0`b-7PO2SR!,+3&RdQRNQRA!#HR?R!#HRD!+RF%RwQHmQR!,go-7NO2SR!0o/&RfQR?QRC!#HR-5!#HR%4!#HR$21!#HRm!#<HO!&}FA!+X'$Ry!#<H?`O4SRzO1fVQ6GQRz!#<H;`!#<H;`!#<HS`!#<H?`!#<H;`O4fRfN!#<H9`O4f8fJ!#<H=`!#<H;`O4f5fF!#<H9`!#<H;`!#<HB`!#<H;`!#<H9=Q3=QRy!#<H%{QQ@fB!#<HF`!#<H%>!#<HO`fRfNfVfJfFfBf>!#<Hf=!s~,B!#<Ho=QR{!t&%!#<H_`O7SR|!#<H/|!#<H~!#HA^!~nP>!~nA!+]d$R}!~n@aO4SR~O1fW!~n$~!~n<a!~n<a!~nTa!~n@a!~n<aO4fSfO!~n:a!~n$K!~n>a!~n<a!~n$!8Pj9!s^%\!s@;!~n@a!~n<a!~n:>!~n$}!~n%S0QQ@fC!~nG!vs$f;f?!~nPafSfOfWfK!#T;%!~nf>!s~,C!~np>QS0!t&%;!~n_aO7SS1!~n/S1!~n~0!#H0JZ!#H0?GQRI!#H0S!8zF$S2QS2p+07Vp+07Up+07Tp!$3`&!$3o+7p!$3o&3!s:+Wp!#H]&Op!#ia&!$Wc0!#HDA!8zF~!8zF97!8zFB7!8zF07Y!#HPQOQR!%At$QRqQRr!#D{-UO2SS!/nT3!#I#%SS4QRxQRa!#HP0WO2SS!/nT9R!/Dl%S6QRbQRcO4Q!#H{'RtQReQRQ!#HPH!$zh%S7!#HP0!916$R!&SB/TO2SS!,zU&RuQR`QRR!#HP?V!#HPCR!,NC%S9QHmQR!,yX-7RO2SS!,lX&RwQRPQRT!#HP-9!#HP%8!#HP%5!#HPd!#<WO!,L,@7!+p/$S;!#<W?cO4SS<O1fYQ6GQS<!#<W;c!#<W;c!#<WSc!#<W?c!#<W;cO4fUfQ!#<W9cO4f8fM!#<W=c!#<W;cO4f5fI!#<W9c!#<W;c!#<WBc!#<W;c!#<W9@Q3=QS;!#<W%=QQ@fE!#<WF!vs$f=fA!#<WOcfUfQfYfMfIfEfA!#<Wf@!s~,E!#<Wo@QS=!t&%=!#<W^cO7SS>!#<W/>!#<Wx!~]~!?W#C7!+wv$S?!~]@dO4SS@O1fZ!~]$@!~]<d!~]<d!~]Td!~]@d!~]<dO4fVfR!~]:d!~]$N!~]>d!~]<d!~]$J!~]:d!~]<d!~]Cd!~]<d!~]:A!~]$?!~]&AQQ@fF!~]G!vs$f>fBf4f:!~]LdfVfRfZfN!#T$%!~]fA!s~,F!~]pAQS!t&&>f:!~]]dO7SSB!~]0B!~]w!$3Of!07_C7!'00@7!07_$S!,K/S7!1'u$SDQSDp+07Zp+07Yp+07Xp!$2R&!$2a+;p!#Hv&7!s:+[p!#IF&!tW$Kp!$W>3!#I,A!08=~!08=97:f0QRh!u|,]!#HQQaQR!04I$QS3QS!#Gu/YO2SS!/{93!#I$%SSFQS:QRr!#HQ0[O2SS!/{99R!&VC%SHQRsQRtO4Q!#H|'S6QRvQRc!#HQH!$z;%S!/{90S!,JJ$R!,WM-7XO2SS!/{9&S7QRqQRd!#HQ?Z!#HQD!%FE%SKQHmQR!,dA-7VO2SS!/{9&S9QRbQRf!#HQ-!08$%7<!#HQ%9!#HQ[!#<iO!62o@7!,:=$SM!#<i?fO4SSNO1f\Q6GQSN!#<i;f!#<i;f!#<iSf!#<i?f!#<i;fO4fXfT!#<i9fO4f8fP!#<i=f!#<i;fO4f5fL!#<i9f!#<i;f!#<iBf!#<i;f!#<i9CQ3=QSM!#<i%OQQ@fH!#<iF!vs$f@fDf4f<!#<iKffXfTf\fPfLfHfD!#<ifC!s~,H!#<ioCQSO!t&%@f<!#<i\fO7SSP!#<i/P!#<ip!~Lx!,mA@7!4fR$SQ!~L@gO4SSRO1f]!~L$R!~L<g!~L<g!~LTg!~L@g!~L<gO4fYfU!~L:gO4f9fQ!~L>g!~L<g!~L$M!~L:g!~L<g!~LCg!~L<g!~L:D!~L$Q!~L&SQQ@fI!~LG!vs$fAfEf4f=!~LLgfYfUf]fQ!#Sp%9!~LeD!s~,I!~LpDQS!vX&Af=!~L]gO7SST!~L0T!~Lo!#i7IS;!#Gg?OQR!%chT!0Cw$SUQSUp+07^p+07]p+07\p!$1D&!$1S+?p!#GI&;!s:+_p!#Gq&Wp!#i<&!$T[0!#GXA!0Cw~!0Cw97>f0QR}!u|,!0CWQRrQS!-7h%SEQS!0/N-7]O2SS!0/N3!#Gs%SSWQSLQS4!#GD0_O2SS!0/N9R!,h>%SYQS5QS6O4Q!#Go'SHQS8QR!0/NHRq!so&!0/N0R!%ch$S!1ua-7\O2SS!&0E&SIQS3QRu!#GD?!0CWDR!-UK%S\QHmQS!-WP-7ZO2SS!0/N&SKQRsQR!0CW-7!0CW%7@!#GD%=!#GDR!#;mOF!#;m@!Az+$S^!#;m?iO4SS_O1f_Q6GQS_!#;m;i!#;m;i!#;mSi!#;m?i!#;m;iO4f[fW!#;m9iO4f;fS!#;m=i!#;m;iO4f5fO!#;m9i!#;m;i!#;mBi!#;m;i!#;m9FQ3=QS^!#;m%`QQ@fK!#;mF!vs$fCfGf4f?!#;mKif[fWf_fSfOfKfGf;!#;mdF!s~,K!#;moFQS`!t&%Cf?!#;m\iO7SSa!#;m/a!#;mh!~;o!'TCA!+ZN$Sb!~;@jO4SScO1f`!~;$c!~;<j!~;<j!~;Tj!~;@j!~;<jO4f\fX!~;:jO4f<fTf8!~;<j!~;<j!~;$P!~;:j!~;<j!~;Cj!~;<j!~;:G!~;$b!~;&dQQ@fL!~;G!vs$fDfHf4f@!~;Ljf\fXf`fT!#RR%<f8!~;cG!s~,L!~;pGQSd!t&%Df@!~;]jO7SSe!~;0e!~;g!#FzJQ!#Fz?SQS?!#FzS!0Oj$SfQSfp+07bp+07ap+07`p!$06&!$0E+Cp!#G#&?!s:+cp!#GO&[p!#gE&!$S'1!#G6@!0Oj~!0Oj97!0OjB7!0Oj07!0OjQS4QS!0<%%SVQS!0<%-7aO2SS!'kM12!#Gq&SShQS]QS!0<%07cO2SS!,oe9S!-Ww%SjQSGQSHO4Q!#Gm'SYQSJQS!0<%HS!$u\%S!,oe0S!5#2$S!0<%-7`O2SS!,oe&SZQSEQS7!#GB?!0OjDR!0>|%SmQHmQS!0<%-7^O2SS!&Pk&S\QS5QS9!#GB-!0Oj%7D!#GB%A!#GBI!#;|O!-=]@7!033$So!#;|?lO4SSpO1fbQ6GQSp!#;|;l!#;|;l!#;|Sl!#;|?l!#;|;lO4f^fZ!#;|9lO4f>fVf:!#;|;l!#;|;lO4f5fR!#;|9l!#;|;l!#;|Bl!#;|;l!#;|9IQ3=QSo!#;|%qQQ@fN!#;|F!vs$fFfJf4fB!#;|Klf^fZfbfVfRfNfJf>f:!#;|bI!s~,N!#;|oIQSq!t&%FfB!#;|\lO7SSr!#;|/r!#;|`!~&fJ!~&Am!~&%s!~&@mO4SStO1fc!~&$t!~&<m!~&<m!~&Tm!~&@m!~&<mO4f_f[!~&:mO4f?fWf;f7!~&:m!~&<m!~&$S!~&:m!~&<m!~&Cm!~&<m!~&:J!~&$s!~&&uQQ@fO!~&G!vs$fGfKf4fC!~&Lmf_f[fcfW!#R?%?f;f7!~&aJ!s~,O!~&pJQSu!t&%GfC!~&]mO7SSv!~&0v!~&_!$/}f!0\fC7!0\f@7!0\f$S!C3cS7!0\f$SxQSxp+07fp+07ep+07dp!$/$&!$/7+Gp!#Gh&C!s:+gp!#H8&_p!#gd&!$R^1!tp$!#Gw;!0\f~!0\f97Ff0QS^!u|,!0\FQSFQS!0I<%SgQS!/G=-7eO2SSy!#Ep3!0I<%SzQSnQS!0I<07gO2SS{!#FR9!0I<%S|QSXQSYO4Q!#Gn'SjQS[QS!0I<HS!/[~%S}!#GC0w!#GC$!&r,/dO2SS!'}l&SkQSVQS!0I<?7!0\FDS!&r1%T0QHmQS!-l$-7bO2ST!&Ma&SmQSGQS!0I<-7!0\F%7H!#GC%E!#GC@!#<6O!+@w@7o!|i$T2!#<6?oO4ST3O1feQ6GQT3!#<6;o!#<6;o!#<6So!#<6?o!#<6;oO4faf]!#<69oO4fAfYf=f9!#<69o!#<6;oO4f5fU!#<69o!#<6;o!#<6Bo!#<6;o!#<69LQ3=QT2!#<6$T4QQ@fQ!#<6F!vs$fIfMf4fE!#<6Kofaf]fefYfUfQ!&%#%9!#<6`L!s~,Q!#<6oLQT!|b$ofIfE!#<6\oO7ST5!#<6-T5!#<6X!}q]M!}q@8!+Hx$T6!}q?80O4ST7O1ff!}q$7!}q;80!}q;80!}qS!th$!}q<!t8%!uH;fbf^!}q9!sD$BfZf>f:!}q9!t$%!uT;f6fV!}q9!s^%\!s@;!}q?80!}q;80!}q:M!}q$6!}q&8QQ@fR!}qF!vs%fJfNf4fF!}qK80fbf^fffZ!#R/%B!#R/%!}q^M!s~,R!}qpMQT8!t&%JfF!}q\80O7ST9!}q09!}qW!#fsIT2!#FY?[QSo!#F6S!0hl$T:QT:p+07jp+07ip+07hp!$,r&!$-%+Kp!#F;&G!s:+kp!#Fc&cp!#fx&!$O{1!#FJ@!0hl~!0hl97Jf0QS!u|-!0hLQSWQS!%}-$QSyQSz!#Ba-iO2ST!#C;4!0Uj%T<QT1QS!5i~07kO2ST!2z\9S!%{~%T>QSiQSjO4Q!#Fa'S|QSlQS!0UjHS!0Uj%T?!#F60!>8q$Sk!t_/hO2ST!0DT&S}QSgQS!/38?7!0hLDS!+Q_%TAQHmQS!&J7/fO2ST!&J7&T0QSXQS!/#\-7!0hL%7L!#F6%I!#F67!#;:O!1UJ@8!+P\$TC!#;:?!uF$DO1fhQ6GQTD!#;:;2!#;:;2!#;:S2!#;:?2!#;:;2O4fdf`!#;:92O4fDf\f@f<!#;:92!#;:;2O4f8fX!#;:92!#;:;2!#;:B2!#;:;2!#;:9OQ3=QTC!#;:%EQQ@fT!#;:F!vs$fLfPf4fH!#;:K2fdf`fhf\fXfT!%}W'8!#;:^O!s~,T!#;:oOQTE!t&%LfH!#;:\2O7STF!#;:/F!#;:P!}`T!CCq@83!}`%G!}`@3O4STHO1fi!}`$H!}`<3!}`<3!}`T3!}`@3!}`<3O4fefa!}`:3O4fEf]fAf=!}`:3!}`<3O4f9fY!}`:3!}`<3!}`C3!}`<3!}`:P!}`$G!}`&IQQ@fU!}`G!vs$fMfQf5fI!}`L3fefafif]!#Pi%E!#Pi&!}`]P!s~,U!}`pPQTI!t&%MfI!}`]3O7STJ!}`0J!}`O!#ElJG!#El?_QT!010S8!0t{$TKQTKp+07np+07mp+07lp!$+d&!$+s+Op!#Eq&K!s:+op!#FA&gp!#e%&!$NK1!#F$@!+rv~!+rv97!0t{B8!0t{081!#F4QhQT!2~H%T;QT!/k@-7mO2STL!#C93!&Dk%TMQTBQSz!#F40oO2STN!#Cs9!+nk%TOQS{QS|O4Q!#F_'T>QS~QS!+ahHS!$on%TP!#EQ/T!010$S!3Fc-7lO2ST!3;J&T?QSyQSk!#F4?!+q+DS!+t,%TRQHmQT!&Fe/jO2ST!&Fe&TAQSiQSm!#F4-!+pU%7!+pU%2M!#F41!#;IL!/$A@8!+mF$TT!#;I?5O4STUO1fkQ6GQTU!#;I;5!#;I;5!#;IS5!#;I?5!#;I;5O4fgfc!#;I95O4fGf_!'UD$V!t$<!uT;f;f[!#;I95!#;I;5!#;IB5!#;I;5!#;I9RQ3=QTT!#;I%VQQ@fW!#;IF!vs$fOfSf7fK!#;IK5fgfcfkf_f[fW!%z+,7!#;I\R!s~,W!#;IoRQTV!t&%OfK!#;I\5O7STW!#;I/W!#;IH!}OKS!}OA!5UY$TX!}O@6O4STYO1fl!}O$Y!}O<6!}O<6!}OT6!}O@6!}O<6O4fhfd!}O:6O4fHf`!'S$$V!t$<!uT;f<f\!}O:6!}O<6!}OC6!}O<6f4!}O8S!}O$X!}O&ZQQ@fX!}OG!vs$fPfTf8fL!}OL6fhfdflf`!#PV%!%xT'!}O]S!s~,X!}OpSQTZ!t&%PfL!}O]6O7ST[!}O0[!}OG!$+Se8!,$zC7!,$z@84!~3%!:-eS8!1&'$T]QT]p+082p+081p+080p!$'V&!$'e+Sp!#FZ&O!s:'83p!#G&&kp!#eH&!$M~1!#Fi@!,%+~!,%+97Rf0QTT!u|,!,%+QSzQT!%w>$QTLQT!'s0-81O2ST!/H23!#Fd%ST_QTSQT<!#F5/83O2ST`!#Ct9!'tT%TaQT=QT>O4Q!#F`'TOQT@QS|!#F5Hy!so&b!#F50\O2O2QT!1'x-80O2ST!,<N&TPQT;QS}!#F5>82!#F5D!&f+%TdQHmQT!&C;/nO2ST!&C;&TRQS{QT!/JC-7!,$w%7!,$w%2Q!#F5F!#6=-U!|NA!,#F$Tf!#;[?8O4STgO1fnQ6GQTg!#;[;8!#;[;8!#;[S8!#;[?8!#;[;8O4fjff!#;[98O4fJfb!'Q+$V!t$<!uT;f>f^!#;[98!#;[;8!#;[B8!#;[;8f6!#;[7UQ3=QTf!#;[%hQQ@fZ!#;[F!vs$fRfVf:fN!#;[K8fjfffnfbf^fZ!%wg,:!#;[\U!s~,Z!#;[oUQTh!t&%RfN!#;[\8O7STi!#;[/i!#;[@!}>B!6s:@89!}>%j!}>@9O4STkO1fo!}>$k!}><9!}><9!}>T9!}>@9!}><9O4fkfg!}>:9O4fKfc!'Nh$V!t$<!uT;f?f_!}>:9!}><9!}>C9!}><9f7O5f3!}>4V!}>$j!}>&lQQ@f!:oJF!vs%fSfWf;fO!}>L9fkfgfofc!#PF%!%v7&;!}>]V!s~,[!}>pVQTl!t&%SfO!}>]9O7STm!}>0m!}>?!#Ekf;!}B%n!#En?gQT!2$`S8!,&z$ToQTop+086p+085p+084p!$&k&!$&z+Wp!#EP&S!s:'87p!#Ex&op!#e#&!$Kf1!#E_@!,&z~!,&z97Vf0QTj!u|,!,&ZQT<QT!%t9$QT^QT!'ln-85O2ST!,Tw3!#Ez%STqQTeQTM!#EK07O2ST!0D69T!0lK%TsQTNQTOO4Q!#Ev'TaQTQQT!2P2HT;!so&!3da0T!2$@$T!6#>-84O2ST!,U7&TbQTLQT?!#EK?!,&ZDS!&ap%TvQHmQT!&@4-82O2ST!0q2&TdQT=QTA!#EK-!,&Z%7!,&Z%2U!#EK=!#5d-XQTn!#:_?;O4STxO1fqQ6GQTx!#:_;;!#:_;;!#:_S;!#:_?;!#:_;;O4fmfi!#:_9;O4fMfe!'LL$V!t$<!uT;fAfa!#:_9;!#:_;;!#:_B;!#:_;;f9O5f5!#:_3XQ3=!w|$>O2STyQQ@f]!#:_F!vs$fUfYf=fQ!#:_K;fmfifqfefaf]!%t?,=!#:_\X!s~,]!#:_oXQTy!t&%UfQ!#:_\;O7STz!#:_/z!#:_8!|b9Y!#:J@!+r8$T{!},@<O4ST|O1fr!},$|!},<<!},<<!},T<!},@<!},<<O4fnfj!},:<O4fNff!'J0$V!t$<!uT;fBfb!},:<!},<<!},C<!},<<f:O5f6!},4Y!},${!},&}QQ@f^!},G!vs$fVfZf>fRf2!},J<fnfjfrff!#O$%!%rg&>!},]Y!s~,^!},pYQT}!t&%VfR!},]<O7ST~!},0~!},7!#D^f!/S|$U0!#D^?kQT!?LYS8!+|m$U1QU1p+08:p+089p+088p!$%]&!$%l+[p!#Dc&W!s:'8!#?F$p!#c5&kp!$J64!#Dr@!+|m~!+|m97!1DPB8!1DP08!+}5QTMQT!,eQ%TpQT!,c/-89O2SU2!#CS3!&:h%U3QTwQT!0Uz08;O2SU4!#D59!2Wh%U5QT`QTaO4Q!#EQ'TsQTcQTO!#D~H!$jK%U6!#D~0!8Y+$T!,xs-88O2SU!,d+&TtQT^QTP!#D~?!+}5DT!&^D%U8QHmQT!&<b-86O2SU!0=?&TvQTNQTR!#D~-!+}5%7!+}5%2Y!#D~4!#5s-!,cY@8>!|}%:!#;9?>O4SU;O1ftQ6GQU!,`a;8>!#;9;>!#;9S>!#;9?>!#;9;>O4fpfl!#;99>O4fPfh!'H7$V!t$<!uT;fDfd!#;99>!#;9;>!#;9B>!#;9;>f<O5f8!#;93[Q3=QU:!#;9$U<QQ@f`!#;9F!vs$fXf\f@fTf4!#;9I>fpflftfhfdf`!%q7,@!#;9\[!s~,`!#;9o[QU<!t&%XfT!#;9\>O7SU=!#;9-U=!#;90!wV0\QU0!|Q@?O4SU>O1fu!|Q$>!|Q<?!|Q<?!|QT?!|Q@?!|Q<?O4fqfm!|Q:?O4fQfi!'EP$V!t$<!uT;fEfe!|Q:?!|Q<?!|QC?!|Q<?f=O5f9!|Q4\!|Q$0!|Q&?QQ@fa!|QG!vs$fYf]fAfUf5f1!|QH?fqfmfufi!#Nm%!%o<&A!|Q]\!s~,a!|Qp\QU?!t&%YfU!|Q]?O7SU@!|Q0@!|Q/!#D\f!-rc$UA!#D\?!+_q@8!+wk$U!1H\S8!+wk$UCQUCp+08>p+08=p+08<p!$$/&!$$>+_p!#E+&[!s:'8!w+$8p!#bi%!#bd$!$II1!#E;@!+wk~!+wk97!+wkB8!:-r$UD!vG,!+wnQT_QT!-#v$QU2QU3!#AU-=O2SU!&7{3!#EY%SUFQU9QT!0hJ08?O2SU!&7{9T!,BH%UHQTrQTsO4Q!#EU'U5QTuQTa!#E&H!+2V%U!&7{0UB!#E&$!-9;-8<O2SU!&7{&U6QTpQTb!#E&?!+wnDT!&Zv%UKQHmQT!-'H-8:O2SU!$L3&U8QT`QTd!#E&-!+wn%7!+wn%2!+wn2!#63'^QUD!#;-?AO4SUMO1fwQ6GQUM!#;-;A!#;-;A!#;-SA!#;-?A!#;-;AO4fsfo!#;-9AO4fSfk!'C:$V!t$<!uT;fGfg!#;-9A!#;-;A!#;-BA!#;-;Af?O5f;!#;-3_!-j3B8!>^i$!#;N$NQQ@fd!#;NFBO4O3f\f`fDfXf8f4!#;NGBftfpfxfl!#D{%!%c`&D!#;N\_!s~,d!#;No_QUN!t&%\fX!#;N\BO7SUO!#;N/O!#;N0!wt-`Q3=QU!,FI%UPQQ@fe!wTGC!wT$]fafEfYf9f5!wTHCfufqfyfm!#?~%U!#?~&!wT]`!s~,e!wTp`QUP!t&%]fY!wT]CO7SUQ!wT0Q!wT,!#?zf!0+7$UR!#?z>8!+lx@8!+lx$U!<mgS8!+lx$UTQUT!z:$p+08Ap+08@p!#z^&!#zm+cp!#@#&_!s:'8Cp!#@O%!#^,$3p!$Bn4!#@6@!+lx~!+lx97!1]SB8!0H0$UU!vG,!+mCQTqQU!7w>%UEQU!&0Y-8AO2SU!&0Y3!#@Q%SUWQULQU3!#?z0CO2SU!&0Y9T!,\o%UYQU4QU5O4Q!#@M'UHQU7QTs!#?zH!+%T%U!&0Y0U!/sQ$U!,Zu-8@O2SU!&0Y&UIQU!#@C$!#?z=!+mCDT!&RG%U\QHmQU8!t>/>O2SU!&0Y&UKQTrQT!-#Z-7!+mC%7!+mC%2a!#?z:bQ3=QUUQQ>O2QQ@fg!#6-FEO4O3f_fcfGf[f;f7!#6-GFfxftf|fp!#:^%X!#:^&!#6-\c!s~,h!#6-oc!#>6CF!#>6'!tR%`f\!#6V\FO7SU^!#6V/^!#6V-!vxBGfyfuf}fq!#:&%!%E~&I!vx]d!s~,i!vxpd!z/$R!vX+Gfaf]!vX]GO7SU_!vX0_!vX'!#:-f!/j-$U`!#:-?!+0<@8!/w:$U!:RxS8!+]F$UbQUb!y<$!}2$p+08Dp!#p-&!#p=+gp!#:3&c!s:'8Gp!#:[%!#S4$7p!$7Q3!#:BA!+]F~!+]F97!/{&B8!1c908!+]fQU3QU!%{B%UVQU!%{B-8EO2SU!-hc3!#:Z%SUdQU]QU!%{B08GO2SUe!#7j8U!,LQ%UfQUGQUHO4Q!#:V'UYQUJQU5!#:'GU!-gJ%U!81%0U!6-:$U!%{B-8DO2SU!0n;&UZQUEQU6!#:'?!+]fDT!-Xq%UiQHmQU!%{B-8BO2SU!3#a&U\QU4QU8!#:'-!+]f%7!+]f%2!+]f2!#52?If{!Ce,$@fsfo!$Ce$!%iG&!#55\gp+08Jf|fxfl!#55og!#9/CJ!#9//Jfdf`!#5U\JO7SU!'iG/U!'iG'!v:[hp+08Kf}fyfm!v:phQ3=QU`!ur+Kfefa!ur]KO7SUl!ur0l!ur%!#8Gf!/7}$Um!#8G?!'k+@8!/h2$U!;<iS8L!#8G$oQUo!xT$!{o$p+08Hp!#cN&!#c]+k!#8L'g!s:'8Kp!#8t%!#KY$!#]_$p!$':-!#8[@7!+LO~!+LO97!+LOB8!+LO08!+LOQUFQU!%lF%UcQU!#~w/IO2SU!$HL3!#8v%SUqQUjQU!%lF08KO2SU!$HL9U!%lF%UsQUXQUYO4Q!#8r'UfQU[QU!%lFHU!%lF%U!$HL0U!8U&$U!%lF-8HO2SU!$HL&UgQUVQU!%lF?8!+LODU!8Hl$SUvQHmQU!%lF-8FO2SU!$HL&UiQUGQU!%lF/!+LO%7!+LO%2!+LO2!#4LVj!xh$!#8_${fo!#4Ook!#7cCN!#7c/Nfhfd!#4o\NO7SU!,H=/U!,H=%!uJnlQ3=QUm!u&+Ofife!u&]OO7SUy!u&0yO3!#6qh!+9>C8!+9>@8!+9>$U!<lLS8!+9>$U{QU{!w_$!yz'8Lp!#ZB&!#ZQ+o!#6s'k!s:'8Op!#7C%!#HA$?p!#u%3!#7&@7!+9>~!+9>97!>'FB8!,ec$U|!vG,!+9aQUWQU!2dj$QUpQU!$:?/MO2SU}!#3v3!%]%%U~QUwQU!-[s08OO2SV0!#4X9!%]%%V1QUeQUfO4Q!#7D'UsQUhQU!%]%HU!%]%%V2!#6q0z!#6q$g!t_/LO2SV!'Px&UtQUcQU!%]%?8!+9aDU!%]%%V4QHmQU!3I|-8JO2SV!'/^&UvQUXQU!%]%-8!+9a%8!+9a%2!+9a2!#3\inQ3=QU|!#3\'Qfkfg!#3\\RO7SV6!#3\-V!9o/$!svZSO7SV!,A>/V7O!E8~f8!:<+C8!'0;@8!,L%$V!-iDS8!'}>$V9QV9!vQ$!w=$p+08Pp!#Tf%!#Tu,3!#4W'o!s:+!#Ei$p!#DL&Cp!#iY3!#4f@7!'}>~!'}>98!:<+B8!=sk08!'}^QUdQU!$%d&}QU!3+]-8QO2SV:!}T4!2rj%V;QV5QU!$%d1SO2SV<!~6:!/?&%V=QUrQUsO4Q!#4z'V1QUuQUf!#4OH!$&U%V>!#3l/V!-iD$U!$%d/PO2SV!+jy&V2QUpQUg!#4O?!'}^DU!%KD%V@QHmQU!$%d/NO2SV!u4'V4QUeQUi!#4O-!'}^%84!#4O$3!'}^2!~MWUO!~J0!sfTV!tJ$=!#W/@Wp!Ea&&Fp!EV<&Bf}!#dQ$!$a>&!#W8$!;|X@8XO!;|X'3!$$q'3ptrQ!/>Q%!s\&O1g05;VSV!s6&!;|q88Z!1mG$J!sB%f0O2SVCO!;Gl$Gp+01!&%~&f0O1O3SVD!$V1%\O!//Z%Q!;xs:8XO4SVE!tuCQ!tp,m!tp=!tc1I!tc0!t`7VE!vd&!$/&8YO!<;N$!w4-!$/~:ZO4SVFO!B+@&!t1'!tY'QQ!ELG$IQ6?QVF!#8-&!0,z,!2[$'!tY9!vD$G!t\$SVH!sT+p+01D!?hS88YO4!2]a,fk!@2c8!sM3g!?Hr8!sM'!sJ$c!?%g8!sJ%SV!G;|%!uO-YQVHO1!t3,_!>$k8!t3&VI!sc0!sX$~!=Hy88X!u4+!wi+!#scD!s[&!wp$g05<bSVJp-0g05>1SVK!sfDYO4SVL!v,+|!xK&Mf0O2O3Q4^i393offi3:5bytesn0112_0002101392013:139!u[+g05?=SVM!t{:!u},w!t9&H!<Z`0V!,&}$!t_'!<DJ1!sD$!Dbk'!vE&VGQ1X!vY3B!{l;1[O3SVNO1Q!vH$Q!vCF!{x$OO3SVP!9+m&!tk$}!u9&N!vL&1\QN|!0GH$!<2,F8!=b?%O!#b_'!s}'1[!{-/!=1K$SVQ!y,M[!y,+SVR!t-&4^!x&AVN!tA&VJQVPg05@LSVSQ1[!649$!tI5VO!z9'!wV&!s-,!s$/!#Dwf\!#DwC!FGM@!}E$1SV!1mlS8!5Lc$VUQVUp!#:v%8Vp+08!s5$5p!#aR/8p!#aR&4!s:+Xp!#EQ/!#RU+!#tO0!#E8<3!#Dw~!#Dw97!#DwB!FGk08Z!#DwQvQU!1|@18RO2SVVQV!6&^-8VO2SVW!#B13!$Gj%VXQV0QV4!#E+0XO2SVY!#Bk9!$,}%VZQV?QV!tO0TO2SV!$,m&V>QU}QU!'8VHV!&NM%V!8$I0V!1mi$V!4?f-8UO2SV]!tf4!$18%V^QVAQU~!#EJ?W!#EJD!$1M%V_QHmQV1O4Q!#H6'V=QV3QU!-d6-8:!#E=%9!#E=%6!&0i2!#6U@Z!#C%KQ!#B|A\!#A25O!#Bo1`!#BoL[O4SVa!#Bob]!tc6L!#BoDa!vR&!#A<8\O4SVb!#A<%c!#BuE]O4SVd!#Bu;T!#:&%LQ6?QVd!#BuT!vJ$e!t_&fQ!#Bu-G!#Bu9\!#BN0n!#Bu9!sM2j!#Bu9\!#Bu,f!#Bu9!sJ$SV!Bsa%!#Bu0f!#Bu-b!#Bu9!t3%Vg!#Bu3p+01B!#Bx9[!#Bx,VR!#>xN!xT$h!yO/@!wn&P!#B@'!#B0BQ!#B'8[!#B'-z!s|&K!#B'1h!#B'/^!#B'1h!#B'6e!#B'J\!#B''i!v1O!{-$jO3SVk!#B'-p+01A!u<&Q!v:%SVlQ!#B1R^!#B17!t'%!#B4&!#B#N^O4SVm!#B&'nO!#B&IiQ!#B&+kQ!#A}@j!#A}I!#5<:!y{$o!#5<b^!#5<+!#RR8Vo!u4&!#3F8]!#PpL!vs$p!#4y;U!#KK&Q6?QVp!#4y8Vc!xL0H!#4Q9]!#4&0o!#4Q9]!#Po3T!sM>!sJ$g!#4Q9!sJ$SVq!#4Q6c!#4Q-c!#4Q9!t3%Vq!#4Q7C!#4Q9\!#PK@!#42$!#=9$!}`&kQVl!#4+\\!#4+-{!#9r+b!{?2!#4+,_!#4+1j!#4+6b!#4+J]!#4+'r!#4+8VmO3SVs!#3j2B!tz&R!#NrY_!#3g;B!#3gW_!#Nh,t!#3dJ!~<'VJQVs!#3d,Vn!#3J>!#NGf!FgPC8!&lq@!{D$1SV!G1iS8!FgP$VvQVvp+08[p+08Zp+08Yp!#xt&!#y'+<p!#NL&8!s:+\p!#Nt&Tp!#lJ/!$2O0!#N[<7!#NG~!#NG9;!#NGB^!#NG0^!#NGPV!#jt$2O4QVWQVX!#Kp-ZO2SVw!#Jy3!$@&%VxQV<QV@!#N:0\O2SVy!#K[9!+h_%VzQV[QV>O4Q!#Ne'VZQV:QV!-gnHV!4zf%V!6Ji0Vu!{K$V^!t_/YO2SV!3QC&V\QVVQV;!#Mt?[!#MtCV!'@i%V}QHmQV!2O%-8WO2SV!&x<&V_QV?QV!3c#-8>!#N%%=!#N%%:!#N%1!#=y8^O4!#=vb`!#=v,!#MYM!=v0+!#>58`O4SW!@<|$SW1!#>;EaO4SW2!#>;;X!#GF&Q6?QW2!#L6T_O4SW3!t_&4!#7H/K!#>c9`!#><0r!#>c9`!#L]3T!sM>V!#LZ%U!sJ<SW5!#>c5W4!#>c-f!#>c9!t3%W5!#>c7F!#>c9_!#L6-t!#I'N!xT$!<>/%!t2%D!wn&T!#L6b_!#?0-~!s|&O!#?00W6!#?0/b!#?00!sD$!#?02W3!#?0J`!#?0&W7!v1O!{-$8O3SW9!#?J2E!u<&U!#L6%W:Q!#?MRb!#?M;E!#?MWbO4SW;!#?P&W<!#?PIW7Q!#?P'W9!#L6@W8O!#L6DQ!#3o;`!#3oAa!#J~L!uc$=!#3i;Y!#Pu&Q6?QW=!#3i8W1!w<0L!#3A9a!~r1s!#3A9a!#KM3T!sM>V!#KJ%U!sJ<SW>!#3A61!#3A-g!#3A9!t3%W>!#3A7G!#3A9`!#J~@!~z%!#J~-W9QW:!~t]`O!#7a0!#Y,'!~w28!~w0c!~w28!~w70!~wKa!~w+?!~w9W;O3SW@!~]3F!tz&V!#K%Yc!~Z<F!~ZXc!#K%+WA!~WK?Q!~W,@!~W-W<!~==!#K#fd!#K#C!&g1A!+xQ$W!%;&TaO2O6SWCQWCp+08_p+08^p+08]p!$7I&!$7X+@p!#K+&<!s:+`p!#KT&Xp!#rM&Op!$F`3!#K;<;!#K#~!#K#9?!#K#Bb!#K#0b!#K#Q@QV!2SO%VwQV!2xv-8^O2SWD!#H+3!4-<%WEQV~QVX!#K#0`O2SWF!#Hf9!'c|%WGQVYQVZO4Q!#KR'VzQV]QV!%w'HV!$Ej%W!7x90W!%;#$V!$TE/]O2SW!/|t&V{QVWQV^!#K#?_!#K#D!+mO%WJQHmQV!%zX/[O2SW!/Y`&V}QV[QV=!#K#-B!#K#%A!#K#%>!#K#Gb!#<lAcO4SWL!#G|%M!#<rEdO4SWN!#<r;[!#5z%SQ6?QWN!#<r9M!#5T/O!#<r9d!#<K0v!#<r9d!#I\3T!sM>V!#IY%U!sJ<SWO!#<r6M!#<r-j!#<r9!t3%WO!#<r7J!#<r9c!#<r,WA!#F&N!wS$PO!#I5,H!wF&X!#I5bc!#=?1C!xG,!#=?/P!#=?/f!#=?1P!#=?6L!#=?Jd!#=?'Q!v4OeO4SWRO3SWS!#=Y2I!u<&Y!#I8&T!#=\Sf!#=\;I!#=\WfO4SWU!#=_'V!#=_JQ!#=_,S!#I8ARO!#I8B!u?+!#3-9!z$$!D'N$SWX!um0P!}u:e!}N1w!}u:e!#H83T!sM>V!#H5%U!sJ<SWY!}u7X!}u/k!}u:!t3%WY!}u8K!}u:d!#GiAPO!#Gi2SQWT!}P]d!}P2!#T`'!}P2R!}P0g!}P2R!}P7W!}PKe!}P+Z!#Gi9UO3SW[!}63J!tz&Z!#GiYg!}3<J!}3Xg!#Gi,\!}0KZ!}0-[!#Gi-V!|n;!#Ggfh!#GgC!GE%@!{C$1SW!F^CS8!GE%$W^QW^p+08cp+08bp+08ap!$:4&!$:C+Dp!#Gl&@!s:+dp!#H<&\p!#km&!ta$!$Yu1!#G{;?!#Gg~!#Gg9!GE+B8f!#Gg0f!#GgQXQV!&]$$QWDQWE!#D:-bO2SW_!#Dl3!#H>$SW`QWKQVx!#Gg0dO2SWa!#EN9!$g5%WbQVyQVzO4Q!#H:'WGQV|QVZ!#GgH!0qS%W!::j0W]!{K$V!3x+-8aO2SW!4@I&WHQVwQV\!#Gg?c!#GgD!$hl%WeQHmQV!&~`-8_O2SWf!t>'JQVYQV!-fO-8F!#Gg%E!#Gg%B!$:k2!#;E=!>;t&!#3y/R!#;?9g!#:p0y!#;?9!sM2u!#;?9g!#;?,q!#;?9!+`B$!#;<4!uI?gO4SWgQ!=i{&!tU'n!#;a9h!tU-r!tU:!sJ$!#<&7N!#<&9g!#Fy-\!#CkNhO4SW!$6@/L!#9R%\!#Fybg!#<O1G!t#&W!#<O1!$6C0j!#<O1!$6C6Wg!#<OJh!#<O'!$6COiO4SWjO3SW!$6C3M!u<&]!#Fy&!$6CTj!#<l;M!#<lWjO4SW!$6C'W!$6CJW!$6C,W!$6CAW!$6CB!|8F!z%$o!|84o!|8:i!|8-s!|8:i!|8<O!|8:h!#E<A!$2#3WkQW!$2#]h!{k2!#Pg'!{k2!$2&0k!{k2!$2&6Wo!{kKi!{k+p!#E<9mO3SWq!{Q3N!tz&^!#E<Yk!{N<N!{NXk!#E<,r!{KKp!{K-q!#E<-!$2&9!#E:fl!#E:C!G[D@!{>$1SW!EFxS8!G[D$WtQWtp+08gp+08fp+08ep!$1#&Gp!$16&Hp!#E?&D!s:+hp!#Eg&`p!#f$&!$Z31!#EN@!G[D~!G[D98G!#E:Bj!#E:0j!#E:QxQW!3:{%W_QW`!#Ae-fO2SW!11|3!#Ei%SWvQWfQWE!#E:0hO2SW!4]O9V!42m%WxQWFQWGO4Q!#Ee'WbQWIQVz!#E:H!$XA%W!4]O0Ws!{K$WH!t_/eO2SW!4]O&WcQWDQV!6/4?8g!#E:D!/-3%W{QHmQW!0Ad-8cO2SW!$3<&WeQVyQV}!#E:-J!#E:%I!#E:%F!$Y#:!#9`8jO4!#9]3q!#9]9k!#9],u!#9]9k!#9];R!#9]9k!#Bo-r!#?aNlO4SW}O!#Bo,P!#7,%`!#Bobk!#:&1K!t#&!>Hs1W}!#:&/n!#:&1}!#:&5!wM9!t>$!#:AHl!#:A'~!vKOmO4SX0O3SX1!#:[2!$vF&a!#C-%X2!#:^Sn!#:^;Q!#:^WnO4SX3!#:a&X4!#:aJ~!#:a+X1!#C-@X0O!#C->!u;0S!zz:l!#AYA}!#AY2X1QX2!zU]l!zU2!#KG'!zU1X0!zU0o!zU1!sD$!zUIl!zUMm!zU'X5!zU9X3O3SX6!z;3R!u9&b!#ApYo!z8<R!z8Xo!#Ap+X7!z5JX5!z5-6!z5-X4!ys7!#Ane9!+/'$X8!#Aq?\!#>%@!+Or$X!AP2S8mO2O6SX:QX:p+08kp+08jp+08ip!$#q&!$$$+Lp!#Av&H!s:+lp!#BF&dp!#`2&!$M]1!#B,@G!#Aq~!#Aq9K!#AqB!1ZF08n!#AqPWEQWf!#Aq%uQW!%6\/jO2SX!#>v3!#BH%SX<QW|QW`!#Aq0lO2SX!'}]9W!/iG%X>QWaQWbO4Q!#BD'WxQWdQWG!#AqGW!-:<%X!'}]0X!Bku$W!4zW-8iO2SX!'}]&WyQW_QW!3Uq?8k!#AqD!'@h%XAQHmQWe!t>/gO2SX!'}]&W{QWFQWJ!#Aq-N!#Aq%M!#Aq%J!#`,6p+01U!#8M9n!#8M,X!$C9N90O4SX!$q}/!$pD&d!#@Ibo!#8r1O!t#&_!#8r1C!#8r/r!#8r1C!#8rKo!#8rK!ul%!@/9$SXE!vNO1O4SXFO3SXG!#972!$ez&e!#97X92!#97;U!#97V!sv$!#??&!#94HE!#94,G!#@CAF!#@C=!2&p%!zj8!wB%HQ!<j@,3!3tm@9!'lN$!&EN=!w\%IO1p+01hQ6GQXIO!&EQ991!&EQ:91!&EQR!th$!&EQ;!t8%!uH;p!GFu'!&EW8!sJ'Dp!GRs&@f{!&E`8!t7%!uc;fwf0!&E`8!s^%\!s@;!&E`>91!&E`:91foO5fkOHO4!%FN?92p!GPh&ap!FR^&]f!x2$Up!Gv1&Ep+01Af|fxftOA!#@?f!>0`%SXJ!#@?=!Gxx@9!+&:$X!H1%S93!#@?$LQXL!vJ$p+090p+08op!#Z'&!#Z:+Rp!#xb&N!s:'!vS$!#@v,!#z&+`p!$C#4!#@]6!Gxx~!Gxx98!GxxB94!vn%M!vG,4O2SXN!#@EObQW!4e4$QX=QX!/>=-90O2SXO!#>r3!4cJ%XPQX@QWxO4SX!5Jd-92O2SX!5[G9W!#[;%XSQX;QX!'y,-8nO2SXT!sX4!#B3$SXUQXBQWvO4SXV!#@iF!1>:%XW!#@i0KO2O2QX!'Wk-8oO2SX!3~n3W!3q7%XYQWwQW{O4SXZ!#@}<91!#@}CW!8Ai%X[QHmQW!4ub-8mO2SX!4#-&X?QWuQWc!#@}-T!#@}%S!#@}%!5\#/i3;7HfieldspB113;i3<5Hhead!s5$<pB0134!#92+MQX!/v0?!#9f$]!#8j$gQ6GQX]!#8j;!+SJ;9!+SJS9!+SJ&XD!#8S90!#8/$cp!#AJ$P!sJ>Cp+01[f~fz!#8P9!+S?;90O4fvQXH!#8Q9!+S@;9!+S@B9!+S@;90fnO5fj!#8QD!w[$!#;L$p!Fcp&\!#>v9!#;V%Tp!H/o&Dp!%w&%wfsOAg05A[p!#5x%6Ip+08BO!$^X-!s{82O!%<U'=E!791$!tc$!#76=Q!#7d&!#7<+3PO<SX^p+03J!2%>$X^O1!88ae9!'k[%SX_!#:K=cQXM!#:$JXNO6SX`QX`!vJ'!#9{,!u\,!uk$S!uz+!v#+93p!#S<&kp!$5#4!#9{E!'k1~!'k198!5n6B9!++W$Xa!#9v+!'kT0!#7D;!s+$WcQW!1P`%X\QX!'i<-9!x'$!-cs&X[QX;QWyO4SX!#QH-93O2SX!5\i0!#8<&!w1$O2SXe!#89$XXQXZ!#9+F!4y`%X!5\W0XMO2SXgO2!#;h$XOQ!#;9+!#8X52!#8X:XSQHm!#;=$XTQ!#:f$O4SXhp+08!'jH%8!'jH%3!'jH'!9Mr?<!s27!s%2!9NA95`O1SXiO1SXjO1SXk!4$N%X!:Xp$Xm!s6'!;G5DX!;G5&X!;G5$Xpg03LkSXqg03MWSXr!8N[5X!;G?0!8;~-!tQ$!so$s!sD$2Q!tv%t!3&@,!ug$!u0%uO1SX!J6m&XwQ>gQXtQXw!si%xO4SXy!8<i%!w2'5EQ1;g03NISXz!xR$gQHaO3SX!I:@&!t80!w&/!s5/!tC$SX|!v$,}!v71~O2SY0!sy6!8=5,Y1O2SY2!>S\0SY3!x|8!8=I1XpO2SY4O!8=I1pO2QY4!8=I2X!;HdA!vD$O4O2SY5O!8=I,!s^$Y5O3dg03O6SY6!{:$!8=KHWvQX!'vr%XTQXUO4Q!#DM'XSQXe!{w$SY!,c+-9!tR$!5HL0Xf!#Ey'!}7&!~,E!%Q5%Y9!~,1aO2SY:O2!#3}$XbQ!#3_+!~,63!~,<W!~,$!#3g/!#C3$!Fru$8U!x'&R!#C2,!%%g$`!z?%Q!z:,ZO3!9O|%HpQ>oQXt!s@$xO3!s?/?|O3!y>-101QY3g03PHSY;QX{QHoQX~QY1Q?0!{j$!409&!zG%!9O{$GQY1O2O9O4QX{Q5EQ3pQ5Ef0O2SY=!yD&!tg%Y:!{{$f0O3!u#$!sA-X_!sA,!#Poe!'c:$Y!0xi?8!5sp@9!'xZ$Y!,P<S9!'c]$Y@QY@p+096p+095!zE$p!#i-&!#i=+Wp!#=|&S!s:'97p!#QI/!$,d1dp!#>3C!'c]~!'c]98!1gYB9!'r2$YA!vG,9O2SYB!#PoOyQX;!~\&bQX!;_r-95O2SY!6=D&Y9!~}$!5se097O2SYD!~<:!$+#%YE!}5$YO4Q!#>M'XWQX=!}Q$!#3,EX!'dc%YF!~b0Y?O2SYGO2QXPO4Q!#4='XfQX\QX!/G6,!#3;5!'chD!#5k%SYHQHm!#5n'Y7!#3L+Y!#3'$f1QY0Q!#8n2p+08!'cf%3!'cf/i3=1KpB113=f1!}i1J!#;%$YIQ5FO3Q@^!#I]%1[QHbO3SYJdSYKQYJ!#bj%Hb!sD$!si$6!9,f%!v;'!4?b$YL!#3=$M!sx$!y,$jf1!3_q$6!s`3Y!9[s&SYN!tP%!2in$YL!t5/!%m}$2SYO!sz-SYPf0QYAg05C;SYQ!s1%DVSYRQY!<KR:8!3;d$YS!2gG88!83f$YT!2duPY!GjG$YUO2SYVO!2g{&YSO1SY!8|N$hQYTO1SYX!s1$UO1SYYO2SYZO2SY[!2h'8YSQY!:3{&YWO2QYVQYZ!2h'JYTQYX!sd'XO2QYUQYY!s7'YO!2h'&83O4QY[!2h$y9!|@$\O6SY]O2SY^O!7yL,Y^O1!7{5h8!H#R$Y_!t,0!5XU$!2gz=8!GT>$Y`!s]0`!s]$!2Y'F!2Xw-!2Y7/!7{>9!2_~i!2}tC!4,q\!3|++YaQAQO7SYb!7y?DQ!2`l'!4+,%YcQ1\Q5IQ3Qf!9[S&!#o>$!s++!3B9D9!/gR$Ydp!-ok&4O!7ke-!2\d~!2\d~!2\d+!zr$e!#5m-YA!#5A%f!#5e$!~?&\!#5b+1!#6]$g!sF&VQ!7xr%3SYh!v{%SYi!s>&1f0O3SYj!sd,!<h\$Yk!sd$SYl!#ta%Yl!sX&3f2O3SYm!s>%g05Ee!t@%f1n20!#9e&1!>\o&!xm$!<y,&Y!9J4&Yi!xN$!HGg$bSYof0QY>!Gg6%SYp!#9Z%!s9$O3SYqQ=!5Ujf9!'c<$YrO2SYs!#Dc=!1aQ@9!'n?$Y!=W~S9!'cb$YuQYup+09:p+099p+098p!$/#&!#mW+[p!#Dh&W!s:'9!#LW$p!#[f&!$0V1hp!#DwC!'cb~!'cb98!'cbB9!4=q$Yv!vG,=O2SYw!#DcNX?QXT!#Dc$YCQY!-2n-!#EY$x!#B'3!#E:$SYyQXRQX[O4SY!,/1-9;O2SY!,Me9X!'aR%Y|QXdQXWO4Q!#EJ'YEQXOQXYO4SY}!#DzF!2]M%Y!6o~0Yt!#n6$!-vz-98O2SZ!&D:&YFQXbQXPO4SZ1!#E/=!'cqDX!&#|%Z2QHmQXS!tA/6O2SZ!&Qp&YHQXXQX!7>t-8]QY0p+08!'cq%3!'cq/!#BF:!2~$$Z!3{898!3E5$Z!3{8&YuO2SZ!tX$!3z]+Z4O1SZ!3z]&Z5O1SZ9!s1$6O1SZ:O2SZ;O2SZ!3z]9Z4QZ!3z]&Z8O2QZ7QZ!3z]KZ5QZ!3z]&Z9O2QZ6QZ!3z]&Z!3z]+86O4QZ!3zZz9BO2SZ=O6SZ>O2SZ?!#@7-Z?!#Auk!<Qb$Z@!t,0@!#AuCk!x5%A!s]0A!#AuK!2szWp!9TI8!Gi6<!8h221Q>SO!H&2%!Giw-!s2'!4?&`4Q1GQO\O2SZBQ>VQ52!3\n&!8S{_2QAMQZB!sr3@v!8=<I!3JN&VQQYcf3!#Bj4!3J+'<~!#7t@!/a$$ZCfRp!2_@$!t:$!#Bp~!#Bp~!#Bp3pB213=!s4$[!s2,!s8,013!#^O&YIQ?QO3Q!#R~:YM!sF$!#Ra8YN!sc%!#RN4YO!s]-SZDf0QYAQ!#DU,Yf!sa%!#DJ1Yg!s=&YQYh!%@e&SZE!s7$jO!#UO&Yk!sM$SZF!#D&%ZF!sH$m!sY'g05FE!#C{C!>YF&Z!#6A&ZE!yY$`!s+$_SZHQYp!t#$qO1!=x<&5FfQY2g05H:SZIQ!=x:$HFO1SZJQ>dQZJ!#j/&<QO[O1SZKO1SZLO1SZMQ>gQZJQZMO2O3SZNO2Q1t!=xx$ZOO2SZPO!95,5!#m41!#p/8!s/$!Gra@SZQO2SZR!w_&3SZS!95l2ZP!#dt$2QZ!<'g$;QZRO!95l&ZRQZR!95l/ZP!#XT&!$?S%g05HZSZTQY1QZPO2O!=UG&Y2Q>oQ1@Q1:g05J6SZUQ1@QZJQ>cQZNQ1^!:?K&SZVO5O3O3SZWg05J^QY2QZN!sr$!tV&WQZR!96'k9!'f6$ZXO2SZY!#HB=lQY!0N^KYwO6SZZQZZ!#G;'!#Gr'!#Gc,Zp!#{]&Xp!#H--9<p!#f+/!#|U+!#GrJW!#Gm~!#Gm9[!#GmB!'~c$Z[!#>[+>O2SZ\!#|NKXUQX!&`@$QZ3QYHO4SZ]!#D7+:O2SZ!+h|&Z2QXdQXSO4SZ!%OK-9<O2SZ!+hn0Y~QY8!#FG$Z0QZ1O4SZa!#G=D!#IE$SZ!+hR0Y!0N0$Y9O4QYxQ!#I%+!#Fw5;!#Fw:Y|QHm!#I,'!#Ht$SZc!#FN$^QY2p+08]!#FN%Z!#|D;<!#x:6!s8'ZL!~{/!#3B3SZe!#{G%Ze!#4_$fg05L2!9JV+I6O1SZg!#{%+Z!&@i%!}f$SZh!98%/!s+/Z]Q!wo/!v=%ZRO2SZi!wz$O4QZ`Q!wK'!uo,!#5i2!#~<02=O1SZjO1SZkO1SZlO1SZm!uI+2SZn!vV8!#yv1ZfO2SZo!#yv1Y2O2QZo!#yv2Zf!#yv@Z!=fZ'Zp!#yv-!s^$Zp!98AVXYQX!:Us$!y3$EO4SZqQ!#Op'Y|Q?`!yR$!{]/=O2SZ!'1Z0Zb!#QA'!zg&SZs!{]E!&jR%Z!'1>0Z!:Fo$YHO4QZ^Q!}&,!{]6<!{]<~!{]$!}?-O4SZu!xl%_Q!x,%^!x,&[!#yx3k!#8j$!9K+/QZR!9K#5!{},!s+$5bO1SZ!$%/$Z!K:9&ZxO1SZy!9KF%Z!9mu$ZzO2SZ{!#=?+B!>%=$Z|!4R7$QZ|!3V#'3[f0Q=!$/|'g05L^SZ}!#;J$MGSZ~!s1&eS[0f0O1O4S[1O2S[2Q>Ai3>2bs!?4F$!$Sp'>0!1H?0!{p0!#>^4!u\/!#>a$g!~E3!s$3S[3O2S[4O2S[5!#>j'[6!#>j3QQZ!+:G$!sB%NuQ!4TN%SQ@OQ[4O1S[7O1O2!sA$VQ!v@-f0Q!uY$!uS5S[8Q[5O3i3?1!2f2$?!tG&[4!w8&Z!{E$!tj,Q3pQZ|Q[!$'d%!s1$!sE$eQ!w2$Q!w,$Q[0Q?m!te$O1O4g05NeS[9!s7%6!wy,Z!#3i9<!s+4!sA-5c!vrC:O2S[;!x{$g05P2S[<!t?+[:!6&|%[!&4s'O3S[=Q4jQ[7Q=QQ[;p!'q8$!:K]2[7O2S[!=AS$!sA'g05QHS[?Q!sh$O2Q[>O3eQ@!#Au$lQ=QQ@RQ!wa$3!42|$;!3_v%[!:6:,O1S[!I1E&;Q[;Q[@O3eO<O!9lY3ZRO2!xy'@>!y-+!#D$&ZR!9Re+ZzO3O3S[AQ@=!s?$c!s9%!ti$Z|g05RVS[B!v8,AQ=QQ>7Q[1!xz$>S[CO5S[D!xN&!x]&DQ[5QZ|!#D>i!+#^$[EO2S[F!#D>=mQZ!D%JKZ\O6S[GQ[G!#Cd'!#DC'!#D4,[p!$@z&Yp!#DW-9=p!$'I-8mp!#DCRX!#D>~!#D>9\f0QYrQY!#Cf@!#:X1Zi!#:X&ZrQ!#:+&!#8PC!$>M<!#5p-!#5d1!#AG4x!}i/!9e;4[I!s95J!#AZ%[JO2O3S[Kg05SlS[LQ?eQ5F!#Ac%!#A[-!sl$!sR$M!sD7!9et&ZzO5S[N!#Ay<!vV1[5!vV@!#PY4!#AN/[O!vu8O7S[P!#AQ/[KO2S[Q!#AQ1ZnO2Q[Q!#AQ2[K!#AQ@!uT$O4O2S[R!#AQ-!s^$[RO3dg05TXS[SQ!>%,/3[!~x&[C!#8e%!:d}3g05V1S[T!vt$;Q[Mf0!#@b<!s+$XPQX!-wY$QZ0QYFO4S[UQ!#JG'Y~!zY$!3GO09>O2S[!'qi0Zt!#Kb&!#A=&S[W!#B3D!:rK%[!;k5&YsO2QYEO4!xT0Y8!xT$S[Y!#B<==!#B<:ZbQHm!#Cv/O4S[ZO4O5p+08`!#7X&n!:eX&8_Q>A!sC$!AO{$!#Y$$!#E}%[PO2S[[f0Q@DQ[[O1O;!#BS+[4Q!:$f,!#AS7\!#AS&!#>I9!uV&26O2S[!I&h'S[]!#?p2[3!:#P&!sB%!#?p126O1S[^!#?p0[8Q!sz'!#?H'26Q!#?H/\!#?H2\!#?H+\!sE$!#?H62!:a%$4Q[9!s2%!#?C,[Q[4!uj&<!s9,3!#>=&^!#>=-_Q4jQ[^!{M$4p!+DW$!#>=3^O2S[`!#>=/Q[?Q!sc$O2Q[`!#>86^!#>853!#>80a!#>8+4Q[a!#>89[4!:'k/!wN'!#>8&[4!:'k$[bQ@=Q[4!:'k0Z|Q!#>$'[Q[b!~-%O5S[c!vz&!sK&cQ[\!#=tl!?^o$[dO2S[e!#=t=nQYrQY]QY]!#<n'!#=M'!#=>,\p!$@<&Zp!#=a-9>p!$A9&!su%p!#=MRY!#=H~!#=H9]f0QZ!#40$0p+09@O2S[f!#=U?!#5z1[5!#5z%S[gQ[VQ!#5Q&[Z!#:$$`Q!#9a$_!#9a%\!#=XM!#L>43QI!Kb?$[h!s,%!9i&'S[j!#=B4k!#=B&k!#<n$lQ!#==1!;vJ'1tQ!sg$!sM$m!#==2Zg!s?%nQFRO5S[o!#=;5!uu%!#8g1[\!#8g/!v93!#O97ZlO1S[p!#=C-q!v`8O7S[r!#=C0lO2S[s!#=C1[OO2Q[s!#=C3l!#=CAo!#=C't!#=C/lO1Q[tO3dQ!#=>3\!~6+!#6[%!:{=4!#=9+m!#=9D[QX!=&y%YxQYyO4S[uQ!#W{'ZbQ[5QY9!z=%!3XQ+9?O2S[!%MI0[X!#Y1&QY{Q[Y!$%<F!/77%[x!#:8%ZYO2QYF!#]A$!sM%Y~QYC!{h$S[!9|v=9!+Gn;ZtQHm!y;2S[z!#=9&a!#6Y&O!#=9'`!#=9']!#=94rO2S[{!#=9%{!#=90Ys!#Xf%?gO2S[|O!>gH8ZX!5#L$[}O2S[~!#<v'\0!#<v2YrQ[!3OO$\!4Jw$!sB1!=Ou%\1!#9R'\1Q\1!9|U5YsO2!sq'@>!s~+!9|G&YsQ?tO3S\2Q>r!u=$!>?7$!#m7'\2Q\1!#m7l!+U3$\3O2S\4!#9%=oQZX!#OwJ[fO6S\5Q\5!#8{'!#9Z'!#9K,]p!$Rp&[p!#9n-9?p!$6S%97p!$Sh&!#9ZO!+Ta~!+Ta98^f0Q[!60y+9AO2S\6!#9U9[vQ!}j5[\!}j0S\7!#6B%z!#6B$aQ!#5s$!+PO%3]!#9UA!s//!#Zz7!s%$!#aH$S\8!#9I3\9!s95:!#9\%\:O2O3S\;!9{k/!#OR-!sd$2!=/+41tQ\!?;{%Q?gO4S\<!#Om;!#5W1!#3w$[~!#n?%O4Q[wQ!vD5!#Ou4!#9X/\=!vc8!#jE1\;O2S\>!#9U2qO2Q\>!#9U2\;!#9U@!uY$O4O2S\?!#9U-!s^$\?!#jEWSQX!%&w$QZ^QZ2O4S\@!#=++ZtQ?`!#sK$\!%%1-9@O2S\B!w+1x!z9$!#8:%[yO4S\C!#9$D!6v6%\D!w^'FO2!#:V$\E!w}0Z3!wu$S\F!#9'=?!#9',S\!+\70[XQHm!|&2!uP$I!xa%bQ!xB%a!xB&^!#jZ5!#6\$ZYQ?tO3Q[~!#je+g05VaS\JQ[!=P#$2!$p6$\KQ>dQ\KQNiQ>g!s/%!{Z%LO2S\M!#9H6NhQ3=Q[E!#9K$\N!4+F$\OO2S\P!#N/'!$,a$[}!$,&%!v,+Nhf0!t3%2S\QQ!sX+j!#9f/NhQ[}!sM+RO!9]1%!{}$S\SQYQQ[}QYRQ[}!$=T:!;6<$\!;|<98^!|5%U!$:r%\5O2S\VO2S\!=Sk&hQ\TO1S\XQ!$=T$\UO1S\Y!s1$VO1S\ZO2S\[O2S\\!$=T8\TQ\!$We&\XO2Q\WQ\[!$=TJ\UQ\!$X:&\YO2Q\VQ\!>Ef&\Z!$=T+:O4Q\\!$=TzFO2S\]O6S\^O2S\!$WD/\!$WD%!$=Tej!wu%!$Wl/\!$Wl$!$=T>!4rp$\a!s]0aO!$XK~!$XK~!$XKANd!50$E!:kM,7!$XEKY!=jf/f!>[>$S\!B1t%\b!$XN[!6>r$\cp!0#\&;O!$XN~!$XN~!$XN;!#F5'!#4k'\!5HY$O2Q\RO3eQ>mg05X4S\dQ[~g05X`S\eQ\KQ1:Q\LO3S\fO3S\gg05YKS\hQ[~Q\L!t$-\gQ\!$5Hm!+[\$\iO2S\j!#G7<9!#Ct$!#38H\6O6S\kQ\k!#F]'!#G<'!#G,,^p!$s-&\p!#GP-9@p!$Vi-!$s~,!#G<J!IwJ~!IwJ98_f0Q[dQZ=!#YY?!#@C1!#>]-\NO2S\l!$&V%O4Q\BQ\CO4S\mQ>AQ!#><C!#G=B!#GC7<Q!%,-&!#Fu-!%/73S\!%/#&\!%/#$\pg05Z`S\qQ\d!#G5&O!#Fr,!%-z0!#GP-!t?$2O3Q\LO4S\r!#G5/!ub%!vP0E!#G;5\P!#G;+\GQ\!vO$!v<%!#Yo5!#Yr$kO1S\sO1S\!<R3-\u!vk8!#GE2pO2S\v!#GE1\=O2Q\v!#GE3!%,\A!ui$!#GE$w!#GE/pO1Q\w!#GEWWQY!/J/$QY{QY|!#JJ$!#D}'!#E\1[!669%\!8KS$Y!&#|0!#O1$!'2z0\DQ[\QYy!#tA$\FO4O4S\z!#GZB!%Ly%\!'2^&[eO2!#I3%|Q[VQ!#Hz+!#GI5@!#GI/!+/y0[xQHm!#I:1~!xr'cQ!xC%b!xC&_!#GF8\dQ\lQ\fO3Q\P!#GF/[LS]0Q\PQ26!#Y?9NhQ\x!#Fm$]1!4b=$]2O2S]!8LL&3S]4!#YJ2\!?G&%!#om$]5!uO$]6Q!sP82!sE&7Q]!9qZ$;Q]7!#Yd']7Q]7O3eQ]6QZTQ25Q\O!#8r$!#Yt0!|6$!t8%Q@>Q\O!s3%!#Yt&!uY%3S]8g05\^S]9!ul'!#9e']8Q]7!#9el!+jS$]:O2S];!#9e=1Q[dQZ>QZ>!#8_'!#9>'!#9/,_p!%,F&]p!#9R-9Ap!$i%/1!#9>S\!#99~!#999`f0Q\3!#H?+CO2S]<!#9F3!}-5!|\%!s2%!#9L1]1O2S]=!#9L,}Q!|9F!#9C<<!#9C6!s%2!s>$DcO1S]!LEl%S]?!#9J3]@!s95A!#9]%]AO2O3S]Bg05^2S]C!#Yl,!#9],!si$!#9],!sA/!910$3QDiO4S]D!#9]0!vaI]3!vV<!#9]2<Q!#9M/]E!vu8!#9M1]BO2S]F!#9M2uO2Q]F!#9M2]B!#9M@!uY$O4O2S]G!#9M-!s^$]G!#9MWfQY!:i;%Z`QY~!#?{$!#7%'!#7`1\!>[N%]HO2S]I!#jo%!#9P-!ue$!;pl0\{Q[\QZ2O4!wF0YD!#Zl$]KO4O4S]L!#9aA!#;D%S]!3ty&\4O2QY|O4S]N!#;R/?`!#;7/!#9o5A!#9o-]!%`o0\DQHm!#;O/S]P!y+'dQ!xe%c!xe&`!#Z7;]=Q26O3Q]3!$Ev0]3!$&IC`f0!5om01;Q>oQ1CQ1:!$$Q,CQ!$Du']QO3S]RO2S]S!$&|11!$&|,g05^^QNjO1S]TO2S]U!#:j+V!#:@2]!#~k']VQ@BQ]1Q25!%sW%V!zL$2!sM&1[!}<$!4wh'NhQ]H!4w=,]W!#[_%!ud8aQGl!ue-!u7;!tz+j!$+c/NkO2S]X!$EK7!sqC!$+y']T!wU,?`!t9,!$+y&]UO!$+y&]U!sE$e!wW;QNk!wX%YO3g05_f!w5$!$,+-!#y/&]WO2S]Z!uq,p+02KO6!vs$W!vs$!@Ja'[!#>42]3!$'R/!wr'!$'R&]3!$'R$][Q@=Q]3!$'R<_Q][!5v\'>7Q]R!v8$>S]\O5S]]!ud&!us&]Q]U!$'cl!<+5$]^O2S]!%]>=92Q\!@Z$K]<O6S]`Q]`!#>b'!#?A'!#?2,`p!%#h&^p!#?U-9Bp!$`P/2!#?AS]!#?<~!#?<9af0Q\i!#?<+DO2S]a!#?<+S]!%\8&!#6d4!#6:1!#;\%Z!#JS+]OQ!#5VE!$+?B!#?43Z!#QK/S]!$Mj3S]d!#>h&d!#>h$eQ[Lg05a<S]f!$BK,!#>P-c!$+4%]g!sD3ZOO2O3!$+1$]!$]A0!v3D]U!v'4S]!x\$d!#QC6<Q\sO1S]!$-R'S]kO2S]l!vX8O7S]m!#>r0eO2S]n!#>r1]EO2Q]n!#>r3e!#>rA!$]#']o!#>r/eO1Q]o!$+77!$>Y&]Z!:}`$!~~']\!#6%%!$+G=]g!$+GCY9QZ!26/%ZrQZbO4S]pQ!#QF'!#q6'!#?]+i!#?]%qO2S]r!#qL%!#?]-CO2S]!1I}0]MQ[\!#S/4Z0!$_%$]tO4S]uO4S]v!#?`B!82?%]!;8N%Q\jO2QY~O4S]x!#Ae>NhQ]q!#;O+!#T9$F!#@$?!,55-S]!#TQ1{QHm!#B#']KO4S]!&U7$5p+08e!w|'E!$,D'd!$,D'a!$,D3]mO2S]!$,D%]!$,D$!#7{$]bQ!{D'!zr:!~L=!#}E:!~d1!%e/']|!~U3!s$3S]}!~e'}!~9%~QXqg05ahS^0!~b7|!#J4%!%dg$!%d_1!%fa&O1S^1Q!%dT$^!#3:$^2O4S^3!~y&!ux'!%dT%5bZS^4!%PT%]TQHaO3O1S^!?Ph6!s%%!%d51^6O2S^!:zL4<Q!#3-,^8O2S^9!%d51^:!#3?9!#3<0~O2S^;!#3<2lO2Q^;!#3<3~!#3<@!u}$O4O2S^<!#3</~O1Q^<O3dQ!%d07!|Z5!|02]U!{h']yQ]zO4S^=O4S^>!{$$!%aj$!,<j%3a!#H'3!%aj&!wP0ZO3O1!{b'l!%ao+^2!%ao,]l!%ao6^:QY;Q^5Q]kQ^6Q^8!%aj%^!<,h$GQ^6O!s1+8!%ag%!#IA+I!#IACaf0Q=P!#I</@Q!#Dc/@!#I<'O3S^?O2S^@!#I9@c8S^A!y^'W!#l`9S^BO2S^CO1S^DO2S^E!#Ia'^F!#Ia3H!#Dz&^FQ@B!#OM$!#Ia/H!sM&!#Ia/]q!#IN>bQGl!ur%!uG@Q!uBBEO4!;]A$S^G!#Ix7@SQLkQ!u`%!LdU$!#J&6!tR;!s{'!#J&'^DQ!#J&-!tC+!#J&&^E!#J&'^EQ^E!#J&&!xE6g05dA!th$!xM%g05eI!s6%!#J-,aQ]r!vF$g05f^!s;+\!7jn%Q!7ji'!&-$;!x]$!$\U$1Q!?Vh+P!<4d&P!&&M9Dp+01CO5S^JO3O2!7lc1p!Ism$!sy+!s>'Q6GQ!t<2^H!tz4K!#t8:!sw5!#JC'!&/FHD!&/F$!so-!tD,B!tDE!sS,M!tqN!J}l$!s>83!t'8P!t'E!wj2!=46%PQ!wT$!wV,!sz'p+01W!seDQ!se3!ty-1o!ty6p+01S!s>:O!uQ8V!w'OW!sSMp!KIj$!uW1f~!u@4!&0a9!tP;\!wP[R!vi;!&4M@DO!<\H$!$Z{'!s$US^KQ=TQ^HQ=PQ]rf!6ko$!$[R/^HO2S^L!#mE%!$[R+!s`$O2Q^L!$[;&lQ=!J8[&l!uT$RQ^H!$[Z4\i!>[-&^M!#nC+rQ^M!$[U&3=Q]q!#W>BI!#W>0H!#W>1I!#W>$^NQ@=Q]I!#W><`Q^NQ=PQ>7Q^?!#W9%^OO5S^P!#9-HC!#9-+Q!#Wh+^PQ^Q!#Whl!,_[$^RO2S^S!#Wh=3Q\!;abK]aO6S^TQ^Tp!#W6&!#Wm'!#W^,ap!%7c&_p!#X%-9Cp!$sz/3p!#WmR!,_1~!,_198bf0Q]!?uk$0p+09EO2S^U!#o~,!#DO%Q^9p!#DP6!#V}B!$Ig3[!;FA/S^V!s5/!s9%W!#K>%^W!#J=$X!#V}$h4!$rG8!si$!sO$YQ!$[r&^Z!$I@;!#RP1^E!#R2&]sQ]u!$EC$^=!#Yl$!$S9&1!%4w4<QZjO1S^[O1S^\O1S^]!u:+2S^^!vL8O7S^_!#J[/^XO2S^`!#J[1^9O2Q^`!#J[2^X!#J[AZ!#J['a!#J[-!s^$^a!#Vq7!$X9&]r!#Vq$=PQ^O!#Bk%!#Vl=^Y!#VlDHQY!2C<%[VQZtO4S^bQ!#nb'\{!#T:2]:!$Wc%!$$X%!#Vf-DO2S^!,RF0]wQ[\!#pH4Yx!$s\$^dO4S^e!$J\C!#X`%S^!&;~&];O2!#Xk$^g!yA0]U!#XM/!#7%1!#5R$!#VC,^!7AE0]MQHm!#Xe']!v,$iO4S^j!#VF&f!wQ&^9!#VF'e!#VF'b!#VF3^_O2S^k!#VF$^k!$\d,^C!tm$!%i^d!,[N$^lO2S^m!#6e=4Q]:!#6eJ^UO6S^nQ^n!#63'!#6j'!#6[,bp!%&2&`p!#6~-9Dp!$m?/4!#6jS!<ph~!<ph98cf0Q]^Q\]!#gB,^o!#4O8!|32?`!$1M$^pO4Q^cQ!{9'^j!#4R$fQ!#3s$e!#3s%b!#Tk,!$ON01X!s+$!y,$!tKJ!{O%Gl!}H,!tPXj!$1v'h`Q!%T>$!%T6'!$Z,$!s/$!#7l$qO2!#g[$1!zl,!%Sk,!:2w$S^r!#P--1;Q^r!#At'^rQ^r!#P-0!%Q},^qQ!%Qr$S^sg05j2Q^q!5mU&1;Q^sQ^r!$0d/^o!vGK!ts&XO2S^tO2S^u!vU2S^v!vXH!#<E3<!#<<0!#<K-7!#<$+w!#<;4x!#<;&x!v|%yg05kD!#`M5!sc$2O3Q^qO2S^z!#<//^!#\M3!#5r1!#DI%rO2S^{!#5}&^hQ^i!#o$&!<n=4<Q!#;z0|!y[:!#;w0yO2S^}!#;w2^O2Q^}!#;w3y!#;wAz!#;w'~!#;w/yO1Q^~!$'^VYEQZ!+J+%[wQ[X!#??$!sB%]MQ^uQY!2ym09EO2S_!#<;0^fQ[\QZbO4!w'0Z^!$]l$_!%H?$_2!#j^B!&{j%_3!#:y&_O2!#<x$_4Q]JQ^p!#:k=D!#:k-_!1n#0]wQHm!#<j'^dO4S_6!xX'gQ!x9%f!x9&c!$'25!|t$!$=p/l0Q^r!%Iy3!#iY7<QDb!{P4_7O1S_8Q!%I}$_!>/E$_!FkD%!#3N5!t%;1<QN}O1S_:!t13!zd$_;!#3~1_;!#3~'_!s4$!#3~,g05mDQ>ng05mlQ^rO1!%BC&@Q_9!#Q&%_<g05nTQ^rQ!t}$!#47&_<Q_;!$=ul!5<A$_=O2S_>!#=b=5Q]^Q\^Q\^!#<\'!#=;'!#=+,cp!%%x&ap!#=O-9Ep!$px/5!#=;S`!#=6~!#=69df0Q^!4al+9GO2S_?!#=C,_!'+m&!}'5!|Y%!}[&{Q^{!#8B&_5Q!{{F!#MX6!#Ma4!#Ms7!s>-_7!{q/A!zw3S_B!s95C!#8i%_C!|:%Dg05oh!#8i5_!@|,%!sA7A!sA&_9O3S_E!#9+/!vJD!#4%$_;O2S_F!vU4S_G!vX%!#NC5<Q^\O1S_!%D+'S_IO2S_J!w&8!#9:1_DO2S_K!#9:2|O2Q_K!#9:2_D!#9:@!uj$O4O2S_L!#9:-!s^$_L!#9:WFQY!1]=%\BQ[x!#>~$!#6x'^uQY~!#9:0FO2S_!7~b0_3Q[\QZtO!w91Y!z]%S_N!w%%O!#M5B!+9A%_!#[E'SO2Q[XO4S_Q!#:y/?`!#:y/!#9H5E!#9H/!$Yz0^fQHm!#;9'_1O4S_S!|K'hQ!xG%g!xG&d!#9H5_<Q_;!@MN,_@Q!yV'!y+:!#|;K<!s87!#Wz-iO1S_!APZ,S_U!|}3!s$3S_V!}5'V!}5%WQXqQ!#|H+!#X0,!st$!}6:T!sA,!&bA4I!~t0X!#|e%_X!t?%YO4S_!#Xw&!vJ'!#x61^tQ_;O3O1S_[Q!&aC7!}9/\O2S_]!#|41_^!}JHWO2S__!}J2_JO2Q__!}J4W!}JB!#XW'_`!}J0WO1Q_`!#|4;!{t5!{J2_F!{J&S_aQ_RQ!za%S_b!zd$!#|4$!zc=!#|4&_[!#U@%_J!#{|+_YO!#{|+_J!#{|6_^QY!sd$_IQX~Q_\!#{|%_YQ!&^]'_\!#{t3_!#B4/O^!#AY%!6bV%_cO2S_dO!$YD8^R!6:]$_eO2S_f!#zj'_g!#zj3^Q_dO2O2Q_!AQ?$!sB1!6c0$S_h!#Ad+hQ_h!%3]5]_O2!sq'@>!s~+!$Xg&]_!%]?+_cO3S_iO3S_jQ>r!sB$c!s<$!#A|+jQ_h!#A|lJ!#A|$kO2S_l!#A|=6Q^!8uHK_?O6S_mQ_m!#Av'!#BU'!#BF,dp!%2s&bp!#Bi-9Fp!$l9/!&a90!#BUFa!#BP~!#BP9ef0Q^l!#BP+HO2S_n!#hG,!|b&Q_]!|c8!#7c9!#7l1!s823!sD3O]!#5w-oO!#7K3p!s95q!#7^&!7VK$_r!<0+;_p!#7^/!%3?-!t:$2O3Q_cO4S_s!#An0!#45,!#3n$!#;p1!#An%f!#c/%!#;x&!#;u+!#Ah5!#Ak$[O1S_tO1S_u!uJ+2S_v!#4g9!#7I0rO2S_w!#7I2]O2Q_w!#7I3r!#7IA!?;L'_x!#7I/rO1Q_x!#AmWyQZ!-e,$Q\yQ\DO4S_yQ!#Sa'^fQ^u!vN$!#Ap-GO2S_!:9\0_PQ[\!#Ti4Z!#@n$S_{O4S_!s0$}!#T/B!1Xn%_!&Gx&^mO2!#CW4_F!#CW%S`0!#As;!-:Q-S`!5mE0_3Q?`!#U/$`2Q]JQ!#Cd$!x|%iQ!xM%!-:'%3e!#As5!#6Y$^SQ_iO3Q_f!$XI,\JQ_fQ!%3+>^l!#8r$`3!$k=$`4O2S`5!#b\1_!;ON$V!sz$QQ!sF+!%2r3_e!%2r&`6O!%2r&_fO2S`7QYQQ_eQYRQ_e!%2r:b!sb%8!%2r9e!{X$`9!%08%_mO2S`:O2S`!<|V%3hQ`8O1S`<Q!%2r$`9O1S`!s1%:O1S`>O2S`?O2S`@!%2r8`8Q`!#=#&`<O2Q`;Q`?!%2rJ`9Q`!Aim&`=O2Q`:Q`!KRv&`>!%2r+AO4Q`@!%2rzMO!6MA$`!&G\/`!&G\$!%2le91!wo%B!t,0BO!%2lA96!x/%!KT[/`!KT[$!%2l~!%2l~!%2l=PC!6EuF!%2lg!}{%!<%p%`D!%2l[iO4O1p!1Jl&BO!%2i~!%2i~!%2iM`7!%2i&`6!%2i$Q\dQ_fQ\fO3S`EQ\h!s4$!%2L-`EQ`6!#Epl!-Tf$`FO2S`G!#Ep=7Q^l!#EpKnO6S`HQ`Hp!#E>&!#Eu'!#Ef,ep!%1T&cp!#F1-9Gp!$xp/!%e>'!#EuK!-T<~!-T<98ff0Q_=!#5^+IO2S`I!$x93!#>;-`0Q!#=$4!#=_-`3O2S`J!#kD%!#=8+S`K!#=;A!#FfB!#W31!s+-XuO1S`L!#F?3`M!s95N!#FR%`NO2O3S`OQ!%2\/!#W2,!sd$!#FR+!#Fm-!t:$!%2\'`P!$0Q;!#Bt1!vG%`5!#FL%O4Q_zQ_|!#y[$!v?,!#Vy5!#FB-`Q!v^8!#FB1`OO2S`R!#FB2vO2Q`R!#FB2`O!#FB@!uY$O4O2S`S!#FB-!s^$`S!#FBVZ2QY!/f}$Q]JQ\{O4S`TQ_MQ`2!#F4-HO2S`!?hR0_~Q[\!#E24Zr!$^/$`VO4S`!%{$D!#Gh%S`!$gy&_>O2Q\DO4!wz0_F!#Gp/!#F-5G!%dj:_P!sZ3_=!#9r%!Ejw$!#HH&_{!|1%!%k?%jQ!xQ%i!xQ&f!#FF8\dQ`J!%2Z$`5!#FF,]0Q`5!%2U?`Y!#F>%[!$uU$`\O2S`]!#XB'`^!#XB2`4!%18%S`_Q!sE8!%2J%``Q`^!#Fg%`!%xW&;Q``Q``O3eQ`_!%2J%`4!%2J6!|&$!%2J+!tE'!#Xa&!uN%3S`aQ]9!u\'!#9^+aQ``!#9^l!-U9$`bO2S`c!#9^=8Q_=!#9^J`IO6S`dQ`d!#9+'!#9c'!#9T,fp!%1y&dp!#9w-9Hp!$s:/!%eG'!#9cKc!#9^~!#9^9gf0Q_k!#9^+JO2S`e!%E9?!~i%!|U&!#9X1[O2S`f!#9X%O4Q`UQ!~M'!|PD!#9[<<!#9[63!sG3!%2i'`!&EN3S`!<bR4`i!#9e&!%\v$`jQ!%2d/!#9e-h!#iq0!sA/g!sA&DiO4S`k!#9e;!vT8`]!vIB!#Y95<Q_tO1S`lO!#9m,m!#4B9!#9m0jO2S`!$rx2`QO2Q`!$rx3`j!#9mA!>o{'`!$rx/!s^$`o!#Y1W|QZ!4n[%]sQ]MO4S`pQ!#Xf'_PQ?`Q[!,+v0!#AO$!3=M0`XQ[\!#8|4[V!$AG$`rO4S`!&Q2D!#;I%S`!%7T&_lO2Q\{O4!x80_F!x0'!#9{:H!#9{;~!#9{3k!#9{%!,Qy$!#<7&`V!#9{$v!y-%kQ!x_%j!x_&g!#YC;`f!%2f$`]!%2f0`]!$hKCg!%2f5\e!%-5%]QO3S`wO2S`x!$eu>!z~&PQ1CQN!%__$`yO2S`z!#:o+{!#:P3\!$U[&`{Q@BQ`[!%2Z1`\!sM&!%2Z5`u!%2Z,`|Q!$h2=h!%2Z0!u@;!tz+!$g`&!%2O9!sfC!$gK&g060T!%5^$`}!wH,?`!t8,!$gU&`!?x<%Z|!#37&}O2!sM$e!wR-YO3g061\!%2K3!$$C&`|O2S`~!%2K0N!$Z3$`|!$Z3A`]!$Z3/!wc'!$Z3&`]!$Z3$a0Q@=Q`]!$Z3<fQa0!%2K-`w!v4$>Sa1O5Sa!uN'!s\%!s5$!$YalMO!+X6A99Q_k!#>hKeO6Sa3Qa3p!#>6&!#>m'!#>^,gp!%1M&ep!#?%-9Ip!$Z:/!%\x+!#>mJd!#>h~!#>h9hf0Q`!?6c+9KO2Sa4!#>h@!#7d0!{%&~!#H+%O4Q`qQ!#7/&!#52C!$%_<3!#>];!$#a-O1O1Sa5!#>F3a6!#>F%a6O2O3Sa7Q[LQ]fQ?Q!#>-5!sg$!sM$8!$ZF'a9!#>4<!ux7!Mj2'1PQ1Cf0O!/yC&3!~t%a:O2Sa;!vC@!#>W2<Q!#>O+Sa<O2Sa=!#8q9Sa>!#>U/a7O2Sa?!#>U2mO2Qa?!#>U2a7!#>U@!v&$O4O2Sa@!#>U-!s^$a@O!$Z\6!>0\&`~!%2O0a1Qa:Q1!$Za?a8!$ZaD~QZ!-8r%^cQ]wO4SaAQ!#Qo'!#<s4!#mg$`F!#<y$aB!%0R1[!+|w09JO2Sa!>?20`tQ[\!#>i4[w!#p,$aDO4Sa!>56D!#AD%Sa!'Xf&`GO2Q]M!#WC$!yl+_F!yA&SaG!#?k;I!#qp-aH!t}1!%`P0aBO2SaI!#Sx,`r!t,%J!$[+&l!wy'm!$[+'k!$[+'h!$[+3a>O2SaK!$[+$aK!&8j0a=Q>bQXt!$2\2!$F:&SaL!$2R%a!$Sc$aMO2SaN!#SJ+a!s/$;O2SaOQ1e!s4%Q`y!$2f2`y!%'v%!>;N'a=!u6$SaP!$2N/1O4!sn,Ha!sn3Ha!%18%!#Hn6!#4<3X!%3l82SaQ!sf=xO1SaRO1SaS!sX/T!$4E1aUO4SaV!#u</!xl-a<Qa!:e%$!vH%!v=Ea!v=&!t83O4Q!t5-3pQaOQaV!~@%!s1$!sE$!$/m3a=O2!tQ'@>!t^+6!wE,!$3A'aMO3O3SaWQ@=Qa=!x^$M!#?-&!u/Aa:!%1>&aWQ!x90101O4SaX!to$O!#?3iN!#?3C:Q`!JfRKa4O6SaYQaYp!#>Y&!#?8'!#?%,hp!$pp&fp!#?L-9Jp!$b`/!~K$!#?8N8e!#?3~!#?39if0Q`b!#?3+L!+$G-Sa!97-6!#7Z1a;!#7/&aCQ!#6J&aJ!#;f$lQ!#;D$k!#;D%h!$AdS!s/5!#Vz6N!%<T%Sa!=:?-a\O1!s$ASa]!#?[&!C5R$a^!$An;!st$!#V{+!'}<-!tD$2O3QaMO4Sa_!#?m;!#;67HaO2Sa`!ve2Saa!vh'Sab!vk&U!vk8!#V]1a^O2Sac!#?-1!~`%c!#?-3^!#?-A_!#?-'d!#?-/^O1Qad!#V]%aOQaO!#iLKbQ[!>U7%_0Q^fO4SaeQ!#V:'!#;K+f!s+$;f0O3!#;J%!#>,-KO2Saf!v}1FQ[\!#=-4\B!#=-'g!#>&D!-&,%a!6uf%Q`cO2Q]w!#[`$!x%+_F!wv&Sai!#>&;!/2~-Sa!;X&0`t!s]3`b!$@f%!#X+,a!=V'$ak!|^%mQ1g!v3,!y'%!x{%i!#Vy5aXQaV!$L3,aZQ!y`+T!}MR3!}A1!#a@,!=Vk$!|b/l!|u5m!|u'm!|u%n!&Y|2!#sA-a!+-s&aoQ!=VP$5Sap!|c0!|'%!s2&GQ!#A~@!%308K!{<%q!#B=3O4Sar!vE%!#IT4!#>E+SasO2Sat!}I:Sau!}L1nO2Sa!&#@2aTO2Qa!&#@3an!}LBp!}L+!&#@/!s^$aw!#IT7h!#>&&!%14%ax!&ZD%aq!vX$!#IR=o!#IR7!}k2a`!}Y'afQagO4SayQ>AQak!#F'&m!tP'T!#F''l!#F''i!#F'4uO2Sazg0632!#[p'`F!%8%3!%AG:KO4Sa{!ya$!%819!%AG8Kp+01JO5Sa|!%AG9BO!%>C4Q6GQ!t<2!:-}+W!z?<!%:I5K!sSE!%AkYK!%AkR!tq;M!tqN+02>!s>::!t'8P!t'E!%Ak:!wx$!%Ak8^!seDQ!se3!ty/6!ty6p!N,C%!s>7V!uQ8V!w'O!yKNp+!N=%$!uW0p!7LG%!uC+aqO1Sa}!t74\!w7[R!vP;!%AR@K!%ARdQ4i!s%~!s%~!s%[=!$a:C!s$~!s$HSa~QaqQaxf!><d$!%F#/a}!#Q1$7QaxQaB!#Zv%3hQa~O1O!?_4&ax!yU&3=Qa!Izj$Sb0O2Sb1QaI!sK6!#R;%IO!>dj'b1Q@=Qa!%E&'Q@>!sq'!>dj1b0!tT'=QO!H/G$O2Sb2!>1,%b2Qb0Q@B!#\n$Q1[!B#@+64K!s<&a!85t'^O2O4O5O:Q@DQaz!%dv,aZQ!#?5&!#>k9!#L{N<Q!=r4-!wJ4b3!#BG%b3O2O3Sb4QXqQXrQHL!#K~3[O!$fi/HFO1Sb5!#[%%b5!sf%6O4Sb7!#BZ%!u>'!+BQ-aq!+5b$b!M=f&!#{k1!OZE/b9O2Sb:!sP9aRO1Sb;!sS,<O2Sb=!#Y`1b>!#LrFb4O2Sb!#dz2atO2Qb!#dz3b4!#BL@!uv$O!sx$!#dz/!s^$b@O!$g#:!#A6$!s2&iQ!#Iw@!#E{8L!tE%A!#J13!#J-%!$gK$!#I{<`!wr4!+GE+at!#[;+b6O3!s?/!$gV5b>QY;Qb8QasQb9Qb<!$gV%b!?_f&b9!%dT'b<!$g^%b8Q5EQ!+G31bA!+G3;!v&?NO4O2!+GRoR!#\/C!4,t@9!/cl$b!-4IS9OO2O6SbCQbCp+09M!xZ$p!#ES%!%>X$!%$R+np!#\a&j!s:'9Np!$52/!&sS0!'as1!#\p68i!#\\~!#\\9m!$OSBPO!,2Y-9PO2SbD!+%gN[xQ\!,/2$Q`UQ_!/Eg-9LO2Sb!0HM&ahQa`Q]w!#VR0NO2Sb!-4;9[!+GL%bGQ[\Q_3!#ZI$!~&+]s!}X$!sv$!#V`@\!+F-%b!-4;0b!-4;$_P!#MX$!tu&FQ_FQ]!5uP?9M!$-V:!u2,!-5V%bI!#3zEO!#3z$JO2Q^f!#uN$!u\&XQ]J!#OK%!#40%90Q!+H%&b:Q!#7S2p+08o!#4J%l!#4J,3i3@2K4pB113@!+H&1!th?M!~`+SbK!+7p$!+H4I!sv9PO4Sb!vW$SbMf0O2SbN!+HNF!v:$!#@+$O!+HN-bMQYPf0QbLQYQ!s+$RQb!80D:8!9-a$b!Lo[98!?O~$b!AlhQbDO6O2SbRO2Sb!9Iw%3hQbPO1SbTQ!$bb$bQO1SbU!s1$RO1SbVO2SbWO2SbX!$bb8bPQb!BA6&bTO2QbSQbW!$bbJbQQb!?l#&bUO2QbRQb!Lo_&bV!$bb+JO4QbX!$bbz!u\$YO6SbZO2Sb!LoQ/b[O!$bhj:!xF%!LoQ/b!LoQC9!9&1$b!LoQ/b!LoQ$!$bh~!$bhU!$b;9Ya!8bNCAMQ!8wc'O7Sb^!$c7'Yb!$bGF!,:3$3Qf!I?#-N]Q3Qf1!$b@2!8%X$!~W8:2O4p!:Xy$!t0$!+G?~!+G?~!+G?6b_!#4^-b!?23$Sb`!#6,%nQYo!v5;9RO4Sba!+EH&b!>XX&!s9$O3Sbc!+EHi!>Hw$bdO2Sb!'Gv=9B!smAS!sm%!1GdS9S!#B\$gQbgp+09Qp+09Pp+09Op!$O&%!$7J+!,4b$n!s''!s:%Rp!#C1%!#xD$!%ke0!&o/1!#Bp68m!#B\~!#B\891!#B\B!/e2$b!3u$+9TO2Sbi!#B_N]wQ_!%Q$%bEQa!2l+-!#CU$j!#AE3!,KB%bkQa`Q_!%?21RO2Sbl!#@d8]!320%bmQ[\Q`tO4Q!#CC'bGQ_zQ_3O4Sbn!#BsE^!/aK%bo!#Bs0fO2SbpO2Qa!0MM-9OO2Sb!#AN&bHQ_FQ_!1&8?9Q!#C'C]!0%'%br!#C'E!FlB&`!-x0-9MO2Sb!%#L&bIQ_MQ^!3uX-94Qb!t\$3!#Bt$40!#Bt-!#@7:n!#3_$t!#@7891!#:W$u!#=+%bgO2SbvO2Sbw!#?f+tO1Sbx!#?f&uO1Sby!s1$vO1SbzO2Sb{O2Sb|!#?f9tQb!+q8&bxO2QbwQb!MW<JQbuQb!9zx&byO2QbvQb!MW$&bz!#?f+MO4Qb|!#?fzYO2Sb}O6Sb~O2Sc!?0d/c!?0dk9=!wu$c1!t,01!#?fC!9Ad$c2!s]02!#?f~OLp-0p!8gm;!+EV02!+E|72!s64>2O4O4f2!M0:M!+ErF[hO2Sc3!+Er/Sc4!$}%Ag065[Sc5!tD[ZKO2Sc6!tD0O6!$~FB!t>:c4!saE!+d1\c!9j|'NX!+I,gc6!+I,25k!MG^$!=_IOQi3A4__!7gV$3A!z001!+`}$!#@l$c7Qc7Q<~!+Cf%!sB%!,U|$!s<-!9R?&4O2f!IZ+%!s4&8!%$j1!s+5!8mZ1pB113A!AjX$3Q!#F$95O4Sc!FzK$Qc!5OK@:5O4O1fRfifrp!8;0%7NO!CcQ$!+K0~!+K0~!+K08!t6%[!s2,!s8,013@!#F~%bKQ?!+K0>b!+Jk$!#UC8b!+Jn$!#U0+ZD!#U0$!#H/,b`!sJ%ZGQZHQbbQ1YQbc!+I/&Q>aQbp!$`--!$s',bhO2Sc9!$^|'c:!$Cz2b!>pV'!sB&GQb!>pV,GlQ!se+!%:T&b!+8;%!s1$QbpO!>pL$b!J0|%GmQb!>pG7!s^$!$[a+b!>pG1bp!$+`$c;Q>rQbpQ!>pG2c!t>$!$rsk!6-<$c<O2Sc=!#J==CQbh!#XfKiO6Sc>Qc>p!#I6&!#Im+!#I^'!#Im$3!#I|&!#J%,!tg$!#ex'!%~h1!#ImE8!0++~!0++99!0++B9!6HC$c?!#@2+UO2Sc@!$[T?!s+/^fQ_!8CV$QbsQb!0XW-9QO2Sc!#HC&brQa`Q`!$lc1SO2Sc!'S<0boQ[\!#H<$!#H/-`UQ_PO4ScCO4O4ScD!#IFA!#KK%Sc!?lL&c9O2ScF!#KY$!#KL'bkQ_F!#K;%Sc!$S|<!0'\-Sc!$8|0bm!#H~E!G+P&!#Kl&!#K[$!#Hc$5Qb!yH$4!#Hc%!>l2N!#xd&5!'%m'Sc!+,H4c!+,H&c!+,H$cK!%P5;c!+,@%QBq!>kR$cL!$<$/!w@/cGQ!v&5cF!u[:!v=%!$;S-!#x;,cMO2ScN!u}8!#x&1cKO2Sc!>kX2b=O2Qc!>kX3c!++}A!uT$O4O2Sc!>kX/!s^$c!>kXW_3Q_!,`Y%bFQbGO4Q!#Qx'bm!{m$t!z-%Q!{p,TO2Sc!||1cE!{p$!zn3`q!zn$ScSO4ScTO4ScU!{sC!8N1%cV!zh0c?O2ScWO2ScX!}r%!}e/_F!}e&ScY!{~<!:xf&ScZO2Sc[O2Sc!Ar30boQ?`!~-+!}u%!y$%6Q!x^%!C9H&!>l:<c9!$b/$c9f0O!B}c$!t['1zO2Sc]!#;>'c]Qc]!$n=%1;!#zo%cN!$[d$c^Qc]!#:Fl!659$c_O2Sc`!#:F6Sca!#:I%DQc!,ADKc@O6ScbQcbp!#9o&!#:N+!#:?'!#:N$!#q:$p!#:b/Tp!#yH/!%{{0!#:NE8!;'Y~!;'Y993f0QbdQbY!#9q&SccORSc!,?-&!{J/cYQ!y{5cX!y{2Sce!y~B!#6]3!%,y1!$L-4<!s%7!sJ5!'lb3!s$9Scf!s95g!#7P&!'~n$chg066?!$13&!C?t2!sh$!$VS&2Q56O1SciQ!$cO83!s%6!P`Z&!s$9ScjQ>gQciQc!>kD$ckO2Scl!$WG5!#4{&Qc]O2ScmQcT!#_[$ceO4Scn!wP%!}k&|O2Sco!w[8O7Scp!#8>0hO2Sc!>j'2cNO2Qc!>j'3ch!#8>A!>j''c!>j'/!s^$crO3dg066k!#8:8!uZ,^O2!uW0!uT%!#3t'>oQci!s2$kO3O3Scs!ub:O2!t8,!vB'!sSEcpO2!#:5TPQ`!5Fr%bqQbHO4Q!#BY'boQa!#7K$O4SctQ!CJG1cVQ[\!#8p4aCQ`XO4ScuO4Scv!#e:C!#;\%Sc!&{H&beO2Scx!#;j4_!#?&$!#d}=!?#;'cyO2Scz!#e'1cEQcx!#<&'c!%uo$c{!wo%7!w%&6!w%&!>l;6c^Qc!%0:$!,YZ=ctQcmQ!up'c{O4Sc|!t0$f0!t/A`QcsQcog068?QcMQ1|!|s$!N?6&1|O2O5O4O5g069!{V%dQcpg06:^Sc}Q1FQ1FQ3Z!v;$;!s/~!s/K?Q1?!s/$A!s%$\!|h$!zTF!y3+`!4A1%c~!#AK+YO2Sd!#md%!s;+`O2Sd!?9B,c!/a3%d!sL0d!#k+2!8f1+9UO2Sd!&S/%d4Qa!B1x,b!#mi%d!=`]$cm!t{9!sq+WO2Sd!=tM%d7Q[\!sq-!uG&d!18I-9bO2Sd!=tN3c!$21%d!C`2+9[O2Sd!sJ-a!,|o%d!;UIH!sn+XO2Sd=!vc-!#@iF!4Vd$d>O2Sd?O2Sd!@=,,b!0T1%d!'{G/cO2SdB!uO4!'zl%dCQ_F!si-!0pe%dD!~C@!=G_&SdEO2SdF!#pH:!tS+VO2Sd!0`N%dHQ!u+0!-#+%d!#QZ/aO2Sd!@<53b!2zG%d!@<5+9ZO2SdL!wU-!'1E%dMO4Sd!%oH+9HQ!#:x$G!~[&!=;o,Q2<Qc]QdF!z`$!vT$f@f?f>Qd?Q26!6Y>%:f9!4`,$!uH$!zo$p!#C]&!#D<1!#zS'!$=f$Mf5f4!Des&Q1|fAO!?W$,;f=Qd!=u0&Tf0O1Q1\!,y+%e!t[$p!#DX&!%~5+!ty$!$@-TgO2SdOO6SdPQd!tt$B!sy$fAO<Q1\p+09AQ!1Ob&fAQdE!$UX'p!x6$1!s60^!s62_!s62f!$Ud54!t-0!41|'O4!#FQ~!#FQ-D!tF%dOO!;6L'!s$%i3B2fcpB013BO2i3C1F!s3$CO2i3D2t6!s4$DO2i3E2t5!s4$EO2i3F2t4!s4$FO2i3G2t!%?6$GO2i3H2a7!s4$HO2i3I2a!sl%IO2i3J2a!sl%JO2i3K2a!sl%KO2i3L2a!sl%LO2i3M2a!#jG$MO2i3N2a!+d2$N!#:U%1O2i3O2t!sJ%OO2i3P2t!sJ%PO2i3Q2t0!s4$Q!sX&2!#@R$c!%@o$!#:H~!#:H~!#:H0!5?o%dQQ!#6V/!zW%2SdRQdAO4Q!#5d'dCQa`Q!#5B%!#9I1dHQ[\QdIO4QdJQ!#3N$!#8$8d7!#7eL!4rq$dSO2SdTO2SdUQd8O4Q!#9p'd:Q_FQd<!#6}?!=\P&SdVO2SdW!#6}1d4QdUQd5O4Q!#<~'d2Qd0Qc~O4SdX!#5j+G!#5j%F!#5j%C!#5j4Wp!#40&b!#5j&T!#5j9!#5eKp+09L!#5j1!tM$!#5m3T!#5m8d!t^$p!#4m'p!#5w/A!#5mSfO2SdYO6SdZQdZp!#T=&C!tc%!#5p&@Q!1^T,4CQdV!#5C/U!#5S1]!#6'Ae!#5s?!t1&S!#5v~!#5v8C!tI+dY!#5y2p!#5s%p!#5n%p!#5h%p!#5b%p!#5\%p!#5V%p!#5P%p!#5J%p!#5D%p!#5>%p!#58%p!#52%p!#5+1p!#4~%p!#4x%!s-$!yj%!#4j~!#4jI!#4aZcwQ!#Es%!#4P+^O2Sd[!~m5a`!~m'!#4P24Q[\!~E+!~4%!#4P9H!#4PL!/E&$d\O2Sd]O2Sd^!#5['!ss&KQ_FQd!$Qp@!/>7&Sd_O2Sd`!#4P2CQd^QdDO4Qd!#e2&dAQd=QdQO4Sda!#4P+F!#4P%!/=z%4B!#4P4`p!~k'ap+09`!#4S$]!#4S9!#4NKp+09K!#4S5B!#4S3]!#4S8c!ta+!#3S'!#4],@!#4SSeO2SdbO6SdcQd!t'$@!sy'4B!#4S'?!#3H/BQd_!#3{/T!#431\!#4cAd!#4SCBQd\!#4S~!#4S8B!tI+db!#4S~!#4STp+09O!#4K~!#4K@!#4B[VQd!Ae119!~_$d!~_5a`!~_'!#4B2CQ[\!~7+!}~%!#4B9!#RSM!5KJ$d!{f$fO2Sdg!#@l4_FQc!0_3?9!C'N'dhO2Sdi!#4B2:QdgQd<O4Qd!0aR&d8Qd6QcwO4Sdj!#4B+E!#4B%!4PC%4A!#4B4ip!#4='p+09_p+09^f>Qdf!#4E9!#4@Kp+09J!#4E5!#Pa4f!#4E8b!td+!#3E'!#4O,!-2:TdO2SdkO6SdlQdlp!#o#&!v8%!#4E'>!#3:/AQdh!#3m/S!#3}1[!#4UAc!#4ECAQde!#4E~!#4E8A!tI+dk!#4E~!#4ELp+09N!#4=~!#4=7!#44[EQd!DC$19\O2Sdm!~Q5a`!~Q'!#442:Q[\!~%+!}p%!#449C!#44L!5d7$dnO2SdoO2Sdp!#@P4_FQdQ!#44?!;NM&SdqO2Sdr!#442KQdpQdMO4Qd!#va&dIQdGQcVO4Sds!#44+D!#44%!;N8%4@!#444rp!#4/0p+09]!vq$Qdo!#479!#42Kp+09I!#475@!#473o!#478a!tg+!#37'!#4A,!FxAS!#cp$tO6SduQdup!#|3&@!tc%!#47&=!#3+/@Qdq!#3_/R!#3o1Z!#4GAb!#47C@Qdn!#47~!#478@!tI+dt!#47~!#47DQcW!#4,~!#4,-!#3|Zbo!#j/&Qd;!~45a`!~4'!#3o2KQ[\!}d+!}S%!#3o9!DBq0\!zj$vO2Sdw!#?Z4_FQc!<'=?9!>LP&SdxO2Sdy!#3L22QdwQc~O4Qd!u$'d5Qd3QcEO4Sdz!#3L+C!#3L%B!#3L%?!#3L4yp!#3G5!{r$QdvQ26Qdv!#3M4!#3HKp+09H!#3M5?!#3M/QdvQdv!#3N8`!ti+!+Cr1Ap!~N%!#3NQbO2Sd{O6Sd|Qd|p!$0V&?!td%!#3N&<!~C0?Qdx!~v0Q!#3-1Y!#3^Aa!#3NC?Q\c!#3N~!#3N8?!tI+d{!#3N~!#3N<QHa!#3F~!#3=^m!#xo&QdL!}}5a`!}}'!#3=22Q[\!}U+!}D%!#3=9K!#@-L!0AE$d}O2Sd~O2Se0!#?-4_FQcV!#3`?!0:R&Se1O2Se!$iK2dAQe0QdQ!#6$$!s:&DQcRQboO4Se!?v9+9B!#3`%!0:=%4>!#3`3e2p!#3[5!|+$Qd~Q26Qd~QHa!#3a2!#3\Kp+09G!#3a5>!#3a1~Qd~!#3a8_!tj+!~a+!#3k,<!#3aSaO2Se4O6Se5Qe5p!$=4&>!td%!#3a&;!~V0>Qe!#310P!#3A1X!#3qA`!#3aC>Qd}!#3a~!#3a8>!tI+e4!#3a~!#3a4Q_;!#3Yx!#3P[r!$$j&Qd!}m6a`!}m'!#3P2AQ[\!}E+!}4%!#3P92!#3PL!6S2$e6O2Se7O2Se8!#?24_FQc!+Lt@!5K\&Se9O2Se:!#3P28Qe8Qcw!#6;$!s:&<QcBQbmO4Se!?}8+9A!#3P%!5KG%4=!#3P4!t@$!#3K2!{s$Qe7Q26Qe7QHaQ_!#3Q1!#3LKp+09F!#3Q5=!#3Q0e7Qe7!#3Q8^!tk+!~Q+!#3[,!=}YS9`O2Se<O6Se=Qe!so$;!sy'4=!#3Q':!~F0=Qe9!~y0O!#311W!#3aA_!#3QC=Qe6!#3Q~!#3Q8=!tI+e<!#3Q~!#3Q+p+09I!#3Ko!#3B[k!$;q&Qd=!}_5a`!}_'!#3B28Q[\!}7+!|~%!#3B9A!#3BL!<<C$e>O2Se?O2Se@!#>l4_FQb!9kc?9!<4z&SeAO2SeB!#3B2IQe@QcV!#6,$!s:&MQblQbrO4Se!$W3,@!#3B%?!#3B%<!#3B4Bp!#3=5!{d$Qe?Q26Qe?!#3B$p+09S!#3E-!#3@Kp+09E!#3E5<!#3E1?Qe!$7o9]!tn+!~E+!#3O,:!#3ES_O2SeDO6SeEQeEp!%43&<!td%!#3E&9!~:0<QeA!~m0N!~}2V!#3UA^!#3EC<Qe!$7x~!$7x9<!tI+eD!#3E~3!y8$H!#3=f!#34[H!$Cn&Qd6!}Q5a`!}Q'!#342IQ[\!}%+!|p%!#349!?<|0ZCO2SeFO2SeG!#>,4_FQb!7[3?9!DD@'eHO2SeI!~i35QeGQcE!#5T$!s:%c~QcAQbkO4SeJ!~i,?!~i&>!~i&;!~i5!}n$!~d3!{0$QeF!~i$F!~i,!#dX$!~l,!~gLp+09D!~l6;!~l2FQeF!~l9!}S$!tq$!}l+!~v-!/h@S9^O2SeKO6SeLQe!u9$9!sy'4;!~l+8!}a0;QeH!~<0M!~L2U!~|B]!~lD;QZC!~l~!~l:;!tI+eK!~lyp!$<%$!~d\!~[\G!$Qt&Qd!}C6a`!}C'!~[35!~[$!|s&!|b%!~[:I!#>iL!1=w$eMO2SeNO2SeO!#=i4_FQbr!~~@!Dfo'ePO2SeQ!~~3DQeOQbo!#5F$!s:&QQbjQbHO4SeR!~~,>!~~&!16o%4:!~~5Qp!~y6!{B$QeN!~~$N!~~,!#d1,!#3%&!~|Lp+09C!#3%5:!#3%1NQeN!#3%8[p!tt'!~%+!#33,!2/NS9]O2SeSO6SeTQeTp!%gd&:!td%!#3%&!3H6/4:QeP!~Q0L!~a2T!#39A\!#3%C:QeM!#3%~!#3%8:!tI+eS!#3%pp!$:R$!~yS!~p\I!$Y7&Qd3!}55a`!}5'!~p3DQ[\!|e+!|T%!~p:5!~pM!6JF$eUO2SeVO2SeW!#=p4_FQb!4TV?9!6Cs&SeXO2SeY!~p3<QeWQbm!#5[$!s~&wQbqQbGO4Se!/>d+9=!~p&!6C^%49!~p5!|p$!~k3!{1$QeV!~p$V!~p,!$Zu3!~s$!~nLp+09B!~s69!~s2VQeV!~s9Zp!tw'!}s+!~}-!?f_S9\O2Se[O6Se\Qe!~_%!sy'49!~s+6!}h09QeX!~C0K!~S2S!#3'A[!~sD9QeU!~s~!~s:9!tI+e[!~sip!$8{$!~kJ!~b[ah!$j=&QcR!}#5a`!}#'!~b3<!~b$!|W&e!/Tm=d!+q&0YdO2Se]O2Se^!#=14_FQb!0$F?9!?mR'e_O2Se!$J<3MQe^Qbr!#5&$!u>&VQbFQbIO4Se!$J<,<!~?&;!~?&8!~?5`p!~:6!zU$Qe]!~?$]!~?,!~:-p!#>,Sp!$<<'!~B68!~B2]Qe!$JU9Yp!tz'!}B+!~L-!4j}S9[O2SebO6SecQecp!%~k&8!td%!~B'5!}708Qe!$JU0J!}z2R!~RBZ!~BD8QYd!~B~!~B:8!tI+e!$JUa!wX$!~:C!~1\F!$qA&QcB!|q5a`!|q'!~13M!~1$!|I&e!$HN><!#=mL!8,m$e!~T$eO2Sef!#<m4_!%;X$!~T>!<}u&SegO2Seh!$~X2~QefQbk!#4t$!s:&EQbsQahO4Sei!~T,;!~T&:!~T&7!~T5hp!~O6!zg$Qee!~T$e!~T,!~Oep!$-6'!~W47!~W2eQee!~W9Xp!t}'!}W+!~a-!=>BS9ZO2SejO6SekQekp!&h1&7!td%!~W'!}L17Qeg!~#0I!~72Q!~gBY!~WD7Qe!~W~!~W;7!tI+ej!~WY!wP$!~O:!~F[`t!$~}&Qbl!|c5a`!|c'!~F2c~!~F$!|;&!|&%!~F:M!~FM!2;A$elO2SemO2Sen!#<t4_!#<t$!~F>!E@p'eoO2Sep!#=t2QQen!%4U4bEQaFO4Seq!~F,:!~F&!23s%46!~F5pp!$|z:Qem!~F$m!~F,!~Ajp!#xM'!~I26!~I2mQem!~I9Wp!u$'!}I+!~S-4Qb~Qb~p!%D6&6!t'%!}h'3!|]06Qeo!}80H!}H2P!}xBX!}hD6Qel!}h~!}h:6!tI+b}!}hQ!vg$!}`1!}W\X!%,#&QcA!{t5a`!{t'!#<w2Q!}W$!{L&!{;%!}W9!%5n&Qc`O2Ser!#;I4_!%X'$!}%>!EMp'esO2Set!#<I2wQer!%Qg5fQ`tO4Seu!}%,9!}%&!79C%45!}%5tp!$x9:Qc`Q26Qc`!}%,!||op!#jH'!}+05!}+1c`Qc`!}+9Vp!u''!|e+!}6-!F|}S9XO2SevO6SewQewp!%O#&5!td%!}e'2!|Z05Qes!}50G!}E2O!}uBW!}eD5Qc_!}e~!}e:5!tI+ev!}eI!w@$!}]$!}T[_~!%?E&Qbj!|G5a`!|G'!#<,2w!}T$!{w&!{f%!#<,9!%J8'=O2Sex!#:W4_F!%H-%!}T<U!}T+yO2Se!%FQ3VQex!%HS'c!}C-8!}C&7!}C&4!}C5zp!$u%:Qc=!}C$=!}C,!}>tp!#\r'!}F-4!}F2=Qc=!}F9Up!u-'!|F+!}P-!QedS9WO2Se{O6Se|Qe|p!%YB-44!}F+1!|;04Qey!|n0F!|~2N!}VBV!}FD4Qc<!}F~!}F:4!tI+e!$NwA!w8$!}>$!}54!%Ld%!zF&!%Le5!zF&c!zF$!$o&7QbeQ26Qb!#N-,!zAyp!#MJ'!zI+3!zI1beQb!#N:9!|Q$!u1$!%_e+!zS,1QbZQbZp!%`6-43!yh+0!x]03Qc!yh1E!yH2M!yxBU!yhD3Qb!#MY~!#MY93!tI+b!%269!vO$!Av$%?[Qcp!y5'[p!$h$:QcWQ26QcW!y5,!y0~p!#>5'!y8&2OSSe}!#4^/WQcWO3Se!0uB$!y/$5!yA/!{L$!%f2<Q!%f`'0!s@'42O<Sf0!yD%8o!x902QcZ!xl0D!x|2L!yTBT!yD7Sf1!t43!1MH'O4Sf2!yJ~!yJ0!%DU&?Qc@OBSf3O2Sf4O2Sf5O2Sf6O2Sf7O2Sf8!&gJ$?[Qe}!@v%$e~Qf!/\_$;QcW!s:%!wU,f7p+08hQAbQf0Qf6fQQAb!v}%f5p+08d!sA$1Qf4p+04>!s4$2Qf3g06;8!td+!&@h890O2O2Sf9!&@h93O1O2Sf:!&>-%cbO2Sf;O2Sf<!&@h'f9O1Sf!B>Z$hQf:O1Sf>!s1$;O1Sf?O2Sf@O2SfA!&@h8f9Q!BW8%GQf=O2Qf<Qf@!&@hJf:Q!BV8%GQf>O2Qf;Q!DNF%GQf?!&@h+OO4QfA!&@hJecO2Sf!+;R/!?vJ$!&@/g!DTl$f!+;z/!SAM%!&@/>!=A|$!S?g$!s]+!?yB$!&?{-!&@;/!/^uZOLQOPQ!<v-Z!+<YOb^!+;kQ!/xn&!:{m&!&9Z2!&+cA:7O!+;X%Op+07!C/S0!;VQ~!;VQ~!;VQ,p+!Oz/$!s$R!%yA+!%xC0!%wo~!%woLccQcpOSeO4OBi3R3sf!vJ$3RO!vd$3!wZ$!&;]Bn0112301!&ww$f!GD-%!sJ&3OBOB!&Z{%aZQ>>!'Cr'!&y8$?QQaQ!'VM3p!&|z8O3e!tg'!s-C!tA&_@Q!+fv3?QQY0Q!+fA2p!+}c93eOB!t'4^Bp+08UO6Q^Dg06<[Q^B!&RE:_!#4E$E!&kV9b!#4,$F!#5y%^TO2SfGO2SfH!#8[+EO1Sf!B[}&fFO1SfJ!s1$GO1SfKO2SfLO2SfM!#8[9EQf!;t8&fIO2QfHQfL!#8[KFQ!'0J%GQfJO2QfGQf!BFR&fK!#8[+>O4QfM!#8[Ja3O2Sf!BD_/f!Fhu[b!Ep_+bx!#8?-f:!s?+f>!/op~Q!&ijn!&L6>g03WHQ1G!<ba0!2tb$fOO!02W0!&jYFfO!&jY+fP!#97'fP!&jYI1!Nn:$>O1SfQf0O2!&jh$!MS\,NQfQ!ACE'!s?&!&jo1!'Eb8fO4p!;[\$!tF$!&jo~!&jo~!&jo46!#4V1]bQ!,r52Q?QQ^7Q!,q#2p!-7G9!#4V6!s-K!s+$!/puA!#849!sJ%3OBi3S2K!u{$3Si3T3Hsn!s3$T!se$;!s+$<p+01Wf1f^fVO8i3U3_H!%hB$Ui3V6Hf!;9v'Vf1f!A-h$1!us$1012!u|&!z:$[i3W3_H!%hq$W!sSEX3_!GX%$3X!sSEY3_!GXJ$3Y!sSEZ3_H!%iR$Z!sSE[2_H!sR$[!sR=i3\3Hf!zU$3\i3]4Hrng!s[$]i3^5Hdisj!s5$^!sj+0!t>;_2Hz!sR$_!tjE`4Hmem!sT$`!sTC!sL$;!szEa3Hzs!sS$a!syH<!sL'1!sL>2v!sr7!+/|$!sL-w!sLHx!sLHy!sLHz!sLH{!sLH|!sLH}!sLH~!sLG30!sLH1!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLA3Zi3b4Hrel!s4$b!s+$!~U,!}i:!sz7!sF%i3c3Kf!#6s$ci3d3Hb0!s3$di3e3RD!s3%e!s+%i3f2SH!s2$fi3g2Hb!s2$gi3h2RD!s2$h!s+-f!tk%i3i3Hpe!s3$i!txCi3j3Hp!ua%j!u,=!#99$i3k4Hac!%z{$k!v%E!#9m'Z!vUIi3l2G!#8-$l!tZ?!sR%m2G!#8,$m!u-En4Hec!sT%ni3o3_H9!s3$o!taEp3_H8!sS$p!sSEq3_H!%}?$q!sSEr3_H!%}^$r!udEs3_H!%}}$s!sSC!sL$U!sLHW!sLHX!sLHY!sLHZ!sLH[!v/Et5Henv!xB%t!sU'1!xp<u2H!#@e$ui3v3H!}9&vi3w3Hk!s3%wi3x5HART!s5%x!#B>622i3y3Hst!s9$yi3z2WM!s2$zi3{2MU!s2${i3|3dSC!s3$|i3}9diet_hull!s9$}i3~3dHd!s3$~i403dH!s@$40i413dHa!s3$1i423zhT!s3$2i433zhS!s3$3i444zhL3!s4$4i452CH!s2$5i463Hmi!s3$6i473HB!u{$47OBi482m!s4%8!u7%!u1%!u'%!t|%!to%!th%!ta%!tZ%!tS'94zhS!s:%9i4:4zhL2!s4$:!tN%!tG%!t@'p!vR$!t:Y!s+$3i4;4zhL!s:%;!t2;!uF7i4<3zh!xd$4<!t?L9i4=4zhL!s@%=!t?5i4>3zh!tD%>p!tr&?3zhL!s3$?!#I7+i4@2F!yM$4!#Yg$y!s2,!{O%4@!{5$i!{U7!#:I-i4A2ST!sX$A!{RB!9|rJ>=!'QR>4!9f?@4!-Rv$fRQ=cQ=cp!G$@3!Gl<$dp!GRR-!H;I$a!s:'!EU;$>p!G$Y&5p!GNlR!,SE~!,SE93d!#doA4!Ks%$=3O!&jD+!H?t$Ep!G'^I!wg&fR!GI~$!sc$;p!GRGvp!H@N5!H?t%eOSO!#?n%!|]+B4KAR!#4<$Bi4C4Kenv!s4$Ci4D2Kf!s2$Di4E3Kec!s3$Ei4F3Hin!s3$F!zXJ<w!zX?3nQ<pQ<zQ<zp!G/+3!HF~$]p!HM+&^p!HGD&Z!s:'!w'%!vZ+!HC_U!/^F~!/^F93]!z5C@!z5$<{!z54>p!G2JIQ<qp!ybrp!HG2D!z,&^!z,$i4G6HagainpB014Gi4H5Hple!s5%H!#B1C4I5Hpath!sU$I!sUEJ7Hout!t-'J!#?[C4K6Hin!sV'K!sVEL5Haout!sU$L!#7_>!sU%M5Hn!sU'M!t+EN4H!vI'N!sTEO4Herr!sT$O!sTEP6Hseek!s6$4P!sVEQ5H!#[=&4Q!sUER6Hrese!ua%R!sVES6Hstra!sV%S!sVET6Hlev!#Nt$4T!sVEU5H!;qR&4!#GaCi4V4H!;qq%4!#]zD4W6H!;q9'4!#]}D4X4H!;rh%4!#]~D4Y7Hdirec!t,%!#^&D4Z5Hwan!sU%!#^+D4[5Hsize!sU$!#HfD4\3Hfd!sS$\!sSE]5Hmod!t&%]!sUE^4Hpos!sT$^!sTE_5Hne!;ty$4!#^xD4`5Hhav!tZ%!#^y?2!sU$a5Hgok!#DT$ai4b3Hhi!sb$bi4c3Hnz!s3$c!so+!#43;d4Hgok!sT$d!sT?2124i4e3H!sS&!#U8$!#Vj>4f3H!=HP$4fi4g5Hssep!s5$gi4h4Hseg!s4$hi4i5Esp3!#G$$!;yB$Zp!#NGH4j4Hlo!s4$4!#V@D4k3Rs!tR%!#V?%i4l4Hto!#3@$l!vMEm3H!|X&m!tjEn4Hs!#X+$4n!sTC!t]$y!u8C!u1$6i4o3Lc!}Y%oi4p5Lc!vy$014!#U|D4q6Labo!z%&!#V#D4r5Lmo!;~/$4r!sUEs6Ltran!|6%s!sVEt5Lref!#6%$t!sUEu4Lloc!sT$u!sTEv4Lp!xK&v!sTEw5Lpus!#=V$w!xMEx4Low!#;G$x!sTEy5Lperm!sU$y!sUEz5Ls!xC'z!sUE{4Lst!}P%{!sTE|3Lm!#35$|!z0Ci4}3Hb!#6Q$}i4~3Hc!#9p$~!vnD503Hc!xG$50!sSE15Hli!zT%51!u9D523H!<+t$52!sSE35Henv!s5$53!uhD542HB!sR$4i555Hsee!vx$55i563Hm!v'$56i573He!zI$57i583H!&^w$58i595Hcal!ur%9i5:4HART!s4$:i5;3Hl!|]$5;i5<4Hsr!s^%<i5=2H!v|$5=i5>4Henv!s4$>i5?3Bu!tG%?i5@2Σ!s2$@i5A2!ss&Ai5B1!},$5!#HT$W!s+$apB013!s8$3C!s+$D!s+$E!s+$!&`l$Gi5C3s11!sc$Ci5D3s1!vL%Di5E2s9!s2$Ei5F2s8!s2$Fi5G2s7!s2$Gi5H2s6!s2$Hi5I2s5!s2$Ii5J2s4!s2$Ji5K2s3!s2$Ki5L2s2!s2$L!tN$!#t~$I!s+$J!s+$K!s+$!sD%M!s+$Ni5M2s!tq%Mi5N2s!tp%N!sD$O!s+$P!s+$Qi5O2!y3&Oi5P2g!s2%Pi5Q2s!s2%Qi5R2r!v:$5RpB012Vo").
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
  ltac2:(KReplay.run1z (kr_t_PGzclose_wA ()) [] "#9@wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g008]p,3ptrp,2DSp,2ISO3g0000S10Q!s%$g01M\S11g00NeS12!sV%Q10O2S13O1S14Q14g000NS15g0011S16g001OS17Q!s%1g0024S18O1O1S19O1S1:!s2%;O1S1<O1S1=O1S1>Q!s%&0p,2Clp,2StQ1>g003jS1?Q15Q16Q1:O1S1@O1S1AO1pB1!u/$BQ1Bg004LS1Cp,2RTO1Q!s0+!sp'!s%Gp-!uz&!s%:1Q1AO1S1DQ1DQ1Bp-0!tQ%Q1B!sd%!s5%!s+%g02GES1Eg035<S1Fg00>4S1GQ10f[g00LTS1H!vG/3ES1I!s4$!s++I!s2:!vb$!s$%S1J!s1,K!s,%L!s,%M!s?,NO3Q!tI&Q!tD,!t,2KO1S1OO1S1P!t-,O1S1QO3O2Q1F!si'g011[S1R!s{,g01gNS1SQ!xY$3O2g00OES1TQ13g00IOS1U!y_+g03YFS1V!zH3f^O4g01^gS1WO4fYO3g012lS1XQ1Rp,4addrQ!s]6_O4O1O2Q1Xg00n<S1Y!sS>`O4O1!uz-!v{/IQ!zh'ZO1S1[O1S1\!u},]O2g0141S1^!sg'!sU&_!s6$IQ1\O1S1`O1S1aO2S1bO2g03k8g04:;S1c!t\4aO4O1fD!yW%f:f1f0!vZ$<JS1d!v{$>f1g03TmS1efdO1O3Q1dg01oZS1fg00;=S1gf2!ug>fO4O1S1hg06=hS1i!sG3!sa&fffGfFfEfDfCfBfAf@f?f>f=O@S1jO4f<f2O1O2O2!{D%i202a0pB1120i212m2!s2$1g06?8fcg00>NS1kQ1=!w21!s%GI!s%@!v|$l!z]/m!zl/!s$?S1nO2S1oQ1efaO1!vS>d!w^$`f_g01M<S1pQ12!~d%O2S1qO1S1rf^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGf9f8OQg016kS1s!xa$BQ1s!#4+&!s/~!s/Gg002YQ16!w&$!{@,tO1S1uQ1>O2S1vQ1v!sZ$!#73$;O1S1wO1S1xQ1xQ!zo&EfKg01`;S1yg01aES1zQ!xw$fvO2S1{!s3%Q1Yg00AIS1|Q1=fqO2Q1S!sy&}O2S1~O2fpfo!zE%!sZ%!wv>w!~a'of=f<f;f:f9f8f7f6Q1eftO1fbfaf`f_!w{-5f4f3f2OOf1Q1{f0g008;S20Q1>O1S21fAg01bOS22Q1gO1O7!}2&0CFS23f0O1!s5$3HdS24fqfofnfmflfkfifsfrfhfgfAO<!v6$fQ1gfAQ1~g01HHS25g020hS26g02bXS27fcO1Q25Q26Q27fd!s3/e!s3/fO1Q1pQ26O1O3!s$&4!tV$4PhS28Q1gQ1rfjfAO4fLfAf=O2!s$,i222fcpB012!s4$31F!s3$3O2i242t6!s4$4O2i252t5!s4$5O2i262t4!s4$6O2i272t3!s4$7O2i282a7!s4$8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a2!s4$=O2i2>2a1!s4$>O!s<%0O2i2?2t!s4%?O2i2@2t!sJ%@O2i2A2t0!s4$A!sX&1g00FhS29Q1gg06@US2:!#4:6I!s54J!{a$2;!#3;%2<!#3L12=!#7@$!{0+Q1h!t$1tO1S2!y\$?O1S2@O1S2A!wI%Q1oQ1eg01Y`S2BQ10g049^S2CfdQ!#<-&2Q!#8y5fO4fcn010!s#$2000!z@$h!{@6!#4;CQ1jf<OQf:O3f0!#45~!#45SQ!#3k+!#3[0MQ1yQ!#3Q'xO2S2D!wG-|Q1=fsO2Q1}O2S2EO2frfq!#3DIy!#3D?vO1fdfc!w-2!#3D-2Df0Q21fAQ!#320Q!#3,'Q24fsfqfp!#3+%kfuftfjfi!#3$22E!~W>!s3+g!s3/h!~q:Q!~l+l!~l$N!~l3!|5$!s-'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<O!}}+!s-$!}w-!s-$?!s-&@!s-&AO2!z3~!z3K!z<CN!z<0yO2S2F!z<3t!z<+GO2fsfr!z<JzO4O1S2H!z?<wO1fe!zA4!z?0F!z?%B!z?@t!{y$!zA%lfvfufkfjfB!z?/BQ2G!z2K!s3+i!z?DmfBO4fOfB!z?~!z?\Q29Q1gQ2:Q!#8#3!w|>j!w|%IQ!#8#0Q2BQ10Q2Cfh!#7u@jO4fg!#7u32Iff!xZ4!#E:CQ!#IL<j!#EV,!#IT,O@f@OQf>!#8N$!}/~!}/cP!}/0{O2S2J!}/3v!}/+KO2fuft!}/J|!#8E?yO1fg!wT4!}+0J!}+%D!}+@vft!~k$qfpfnfxfwfmflfD!}+/DQ2K!|j>!s3+j!s3/k!}+DofDO4fQfD!}+~!}+V!z'~!z'bQ!z'0|O2S2L!z'3w!z'+MO2fvfufA!z'H}!z'@zO1fh!z,4!z'0L!z'%E!z'@w!{e$!z,%ofyfxfnfmfE!z'/EQ2M!yvK!s3+l!z'DpfEO4fRfE!z'~!z'T!#8%Xn!#8%$N!#8%;l!#8%@nO4fk!#8%4Nfjfi!xT2!#I-0!#815!#8%=n!#Va5FfEO@fDOQfB!#8%~!#8%G!|s:S!|s0~O2S2O!|s3y!|s+PO2fxfwfC!|sGp+01@!|v@|O1!wL6!|v0O!|v%G!|v@yfw!~Z$tfsfqf{fzfpfofG!|v/GQ2P!|\>!s3+m!s3/n!|vDrfGO4fTfG!|v~!|vN!yu~!yuYT!yu/!y#%2S2Q!yx3z!yx+RO2fyfxfDf@!yxIA!yx@}O1fk!yz4!yx0Q!yx%H!yx@z!{]$!yz%rf|f{fqfpfH!yx/HQ2R!ykK!s3+o!yxDsfHO4fUfH!yx~!yxL!#7hXr!#7h$S!#7h;p!#7h@rO4fo!#7h4S!#`p'!xN,!#Up4!#7p1!#7h=r!#Z>8O@fHOQfF!#7h~!#7h>!|h:V!|h3BO2S2T!|h3|!|h+UO2f{fzfFfB!|hIC!w}%V!|k;!~,%1!wJ4e!|n1T!|n%J!|n@|fz!~U$wfvftf~f}fsfrfJ!|n/JQ2U!|T>!s3+p!s3/q!|nDufJO4fWfJ!|n~!|nF!ym~!ymPW!ym3CO2S2W!ym3}!ym+XO2f|f{fGfCf?!ymGD!#7W>!#7x$1!~86!yj0W!yj%K!yj@}!{U$!yl%u!zk$f~ftfsfK!ym/KQ2X!y`K!s3+r!ymDvfKO4fXfK!ym~!ymD!#7UXv!~V%Y!#7U;t!#7U@vO4fs!#7U4Y!#^-,!xK'!#M{4!#7]1!#7U=v!#Yv8O@fLOQfJ!#7U~!#7U5!|]:Y!|]3EO2S2Z!|]2!#AO%!|`&[O2f~f}fIfEfA!|`GF!|`CCO1!w?2ifh!|`1Z!|`%M!|`?!|R%}!~M$zfyfwp+01B!}i$fvfufM!|f/MQ2[!|L>!s3+s!s3/t!|fDxfMO4fZfM!|f~!|f>!ye~!yeGZ!ye3FO2S2\!ye6A!ye+]O2!#5S&JfFfB!yhGG!~a%^!yk%>!yk8DO1!~-4i!yk1\!yk%N!ykCA!{V$!ym%x!zo$!yp$fwfvfN!yk/NQ2]!y^K!s3+u!ykDyfNO4f[fNf>!yk~!yk:!#7K=Q2H!#7';x!#7'@zO4fw!#7'4H!#S-'!#n;-!#M84!#73/!#7'=z!#Xx8O@fPOQfN!#7'~!#7'+!|;:\!|;3HO2S2_!|;6C!|;+`!|;%!#5'%LfHfD!|>GI!#7$+@!|;8FO1!w:0!|?%!|;0_!|;%P!|;C!|&$A!~1'}f|fzp+01E!}J$fyfxfP!|A/PQ2`!|#>!s3+v!s3/w!|AD{fPO4f]fPf@!|A~!|A4!y`~!y`>]!y`3IO2S2a!y`6D!y`+b!y`%!#4x%MfIfE!y`GJ!y`,Af=!y`6GO1!}v2mfl!y`1a!y`%Q!y`CD!{Q,!ye,{!zm$!yh$fzfyfQ!yc/QQ2b!yVK!s3+x!ycD|fQO4f^fQfA!yc~!yc2!#GCX~!#;`$c!#7>;|!#7>@~O4f{!#7>4c!#R^,!#7F&!#C84!#7F1!#7>=~!#XN8O@fTOQfR!#7>~!|S;_!|S3KO2S2d!|S6F!|S+e!|S%!#52%OfKfG!|SGL!|S,Cf?!|S6IO1!#;O5!|S0d!|S%S!|SCF!|X+C!|]3}p+01Hp+01Gf|f{fS!|Y/SQ2e!|?>!s3+y!s3/z!|YD~fSO4f`fSfC!|Y~!|Y+!yX~!yX5`!yX3LO2S2f!yX6G!yX+g!yX%!#5#%PfLfH!yXGM!yX,Df@f<!yX4JO1!}c0!yZ%!yX0f!yX%T!yXCGp!{I+!y]2f~p+01I!y]$f}f|fT!yX/TQ2g!yKK!s3+{!yXCp!zy$TO4fafTfD!y[~!y[&!#F~?V!#6f:!v>$!#6i?!vj$O!#Qk$!#6o4V!#K9,!#bW+!#C%4!#6w/!#6o<!t;$!#Wk8O@fXOQfV!#6rv!|7:b!|73NO2S2h!|76I!|7+i!|7%!#4]%RfNfJ!|7GO!#;V$j!|:%FfBf>!|:4LO1!#:{3q!|:1h!|:%V!|:C!{r$!|?$!~0%p!|D0Ap+01Kp+01Jp!#@_%V!|@/VQ2i!{~>!s3+|!s3/}!|@GBfVO4fcfVfF!|@~2!yS~!yS+c!yS3OO2S2k!yS6J!yS+l!yS%!#4X%SfOfK!ySGP!#6d+G!#=@%!yP1MO1!#AO5!yP0k!yP%W!yPC!y$$!{D%p!yU5Bp+01Lp!yU'!#=W%W!yS/WQ2l!yFK!s3+~!ySGCfWO4fdfWfG!yS}!#6e?^!#6e>E!#6eCG!#6e$D!#6e4^p!#AO6!#[4,!#<35!#6y/!#6q@G!#WY8O@f\OQfZ!#6qm!|;:e!|;3QO2S2m!|;6L!|;+n!|;%!#4V$fUfQfM!|;GR!|;,IfEfAf=!|;2OO1!#:o1uft!|;1m!|;%Y!|;C!{p$!|@$!~1%p!|E0!|@$Np+01Mp!#RA+Y!|;/YQ2n!{y>!s3'p!#y9$!s60A!|AGEfYO4fffYfI!|Aw!yH~f!yH3RO2S2o!yH6M!yH+p!yH%!#4N$fVfRfN!yHGS!#=2$q!yK%J!#=4'!yK/PO1!#A>3u!yK1o!yK%Z!yKC!x{$!#<l+!yP2Ep+01Op!yP'!#=K$fZ!yK/ZQ2p!y>Q!s6/B!yNGFfZO4fgfZfJ!yNu!#VPW!vS$!wo%r!#7+>I!#7+CK!#7+$H!#7+4rp!#Al>!#7@0!#3H4!#7@1!#78@K!#WS8O@f`OQf^!#78d!|e:h!|e3TO2S2s!|e6O!|e+t!|e%!#4x$fXfTfP!|eGU!#7/+LfH!#P-%!|b/RO1p!#;-1!vn%!|e0s!|e%\!|eC!|B$!|j$!#@-+!|o,!xD$Qp+01Pp!#RF+\!|e/\Q2t!|HD!s6/C!s62D!|hGHf\O4fif\fL!|ho!y@ui!y@3UO2S2u!y@6P!y@+v!y@%!#4m$fYfUfQ!y@GV!y@,M!#=K,!y@,S!y@%!#AM3yfx!yC1u!yC%]!yCC!xs$!#=1+!yH2Hp+01Rp!yH'!~p%f]!yC/]Q2v!y3T!s6/E!yCGIf]O4fjf]fM!yCm!#F`?j!#6Z>M!#6ZCO!#6Z$L!#6Z4jp!#;<>!#Q\;!~{5!#6k/!#6c@O!#WG8O@fdOQfb!#6c[!|@:k!|@3WO2S2w!|@6R!|@+x!|@%!#4H$f[fWfS!|@GX!|@,OfK!#O|'!|@,U!|@%!#Jq=!|F0w!|F%_!|FC!{{$!|K$!#@1+!|P,!xH$Tp+01!#x<$p+01Hf_!|F/_Q2x!{~D!s6/F!s62G!|FGKf_O4flf_fO!|Fg!y8ll!y83XO2S2y!y86S!y8+z!y8%!#4=$f\fXfT!y8GY!y8,P!#<n/!y8'V!y8%!#@n:!y=%!y;0y!y;%`!y;C!tN$!#<Z+!y@2!~b$Up!y@'!~l%f`!y;/`Q2z!y'T!s6/H!y;GLf`O4fmf`fP!y;e!#6S?q!#6S>Q!#6SCS!#6S$P!#6S4qp!}@:!#J}@!xbA!#6g/!#6_@S!#W58O@fhOQff!#6_R!|D:n!|D3ZO2S2{!|D6U!|D+|!|D%!#4;$f^fZfV!|DG[!#K$$}!|G%RfN!#Ou,!|G'X!|G%!#JAD}!|M1{!|M%b!|MC!|&$!#Wq$p!|W5!xR$Wp+01Vp!#RJ+b!|M/bQ2|!|,D!s6/I!s62J!|MGNfbO4fofbfR!|M_!y3co!y33[O2S2~!y36V!y3'30!y3%!#43$f_f[fW!y3G\!#6Q+S!#<e0!y0&Y!y0%!#PPI!y30~!y3%c!y3C!xc$!#<Q+!y82!~d$Xp!y8'!~n%fc!y3/cQ30!x{T!s6/K!y3GOfcO4fpfcfS!y3]!#U~[W!}|$31!#6u>U!#6uCW!#6u$T!#6u33!xT$!}X<!#716!#FmE!#71;!#7%@W!#V~8O@flOQfj!#7%I!|k:q!|k3]O2S32!|k6X!|k+3!|k%!#4Q$faf]fY!|kG^!|k,UfQ!#On-!|k&[!|k%!vhL!|n032!|n%e!|nC!|K$!|s$!#@1+!xX,!xS$Zp+01Yp!#RF+e!|n/eQ33!|ND!s6/L!s62M!|nGQfeO4frfefU!|nW!x}Zr!x}3^O2S34!x}6Y!x}+5!x}%!#4C$fbf^fZ!x}G_!}y%!tz$o!#fI$!#<y+!y$&\!y$%!#P^JBf6!y$/4!y$%f!y$C!xX$!#<_+!y,2!~Z$[p!y,'!~d%ff!y$/fQ35!xpT!s6/N!y$GRffO4fsfffV!y$U!#F<?}!#6E>Y!#6EC[!#6E$X!#F<4}p!vx?!#A3;!#F_@!#6YG!#6Q@[!#Vl8O@fpOQfn!#6Q@!|I:t!|I3`O2S37!|I6[!|I+8!|I%!#3v$fdf`f\!|IGa!#6H+XfT!#Od-!|F&^!|F%!vfLf8!|F/7!|F%h!|FC!{{$!|K$!#?w+!xV,!tx$]p+01\p!#R<+h!|F/hQ38!{~D!s6/O!s62P!|FGTfhO4fufhfX!|FO!xlQu!xl3aO2S39!xl6\!xl+:!xl%!#3b$fefaf]!xlGb!xl,Y!#<80!xl&_!xl%!|YLf9f5!xl,9!xl%i!xlC!xD$!#;p+!xq2!~D$^p!xq'!~N%fi!xl/iQ3:!x\T!s6/Q!xlGUfiO4fvfifY!xlM!#6+>36!#6+>]!#6+C_!#6+$\!#EK46p!#9`/!|h<!#::1!#En@!#6@P!#65@_p!#VE:O@ftOQfr!#687!|A:w!|A3cO2S3;!|A6^!|A+<!|A%!#3]$fgfcf_!|AGd!|A,[fW!#OB-!|A&a!|A%!vdLf;f7!|A,;!|A%k!|AC!{v$!|F$!xT7!xO$`p!w-'!#Qr%k!|A/kQ3<!{yD!s6/R!s62S!|AGWfkO4fxfkf[!|AG!x[Hx!x[3dO2S3=!x[6_!x[+>!x[%!#3L$fhfdf`!x[Ge!x[,\!#;f0!x[&b!x[%!|FLf<f8f4!x['=!x[%l!x[C!x3$!#;F+!x`2!~1$ap!x`'!~;%fl!x[/lQ3>!xKT!s6/T!x[GXflO4fyflf\!x[E!#T^[c!#Ic$?!#69>a!#69Cc!#69$`!#694?p!w8'!#9j+!|w<!wB$!#EbE!#6MP!#69@cp!#UaFO@fxOQfv!#6E-!|_:z!|_3fO2S3@!|_6a!|_+A!|_%!#3j$fjfffb!|_Gg!x'%B!|b%^fZ!#Nl-!|b&d!|b%!veL!#eF$!|b'@!|b%n!|bC!|?$!xU<!xP$!w/$bp!#QG+n!|b/nQ3A!|BD!s6/U!s62V!|bGZfnO4f{fnf^!|b?!xM?{!xM3gO2S3C!xM6b!xM+D!xM%!#3\$fkfgfc!xMGh!#6-+_!#;e0!xJ&eO!#^MP!#zG%3!xJ%C!xJ%o!xJC!wz$!#;E+!xO2!}y$dp!xO'!~'%fo!xJ/oQ3D!x:T!s6/W!xJG[foO4f|fof_!xJ=!#Dn?B!#5[>e!#5[Cg!#5[$d!#5[4Bp!{f0!#9T+!|@A!#E9@!#5oP!#5[@gp!#TwRO@f|OQfz!#5g$!|77}!|73iO2S3E!|76d!|7+F!|7%!vI%fmfife!|7Gj!|7,af]!#N;-!|7&g!|7%!v`L!$4t%5!|7%E!|7%q!|7C!{l$!xP<!xK$fp+0!#e&%p+01Zfq!|7/qQ3F!{oD!s6/X!s62Y!|7G]fqO4f~fqfa!|77!x96~!x93jO2S3G!x96e!x9+H!x9%!~x%fnfjff!x9Gk!#:q$I!x<%b!#:s0!x<&h!x<%!{{L!#y;&OOf2Q3G!x<%r!x<C!t9$!}k<!}f$!|E$!xA$!}p%fr!x</rQ3H!x+T!s6/Z!x<G^fr!$g$%frfb!x?5!#5H?I!#5H>i!#5HCk!tH%h!#5H4I!v=1!#?p$p!voD!#DH@!#5\P!#5H@kp!#T;XO@p+01AOQf~!#5Q$!|5,!s?$!|83lO2S3J!|86g!|8+K!|8%!vG%fpflfh!|8Gm!#5K+df`!#Mh-!|5&j!|5%!v^L!$3m&OOf4Q3!%s1%t!|5C!xS$!xN<!xI$ip+01hp!#P@+t!|5/tQ3K!{mD!s6/[!s62\!|5G`ft!zk%Bftfd!|5/!x-0B!x-3mO2S3L!x-6h!x-+M!x-%!{T%fqfmfi!x-Gn!x-,e!#:U0!x-&k!x-%!{kL!#w[&OOf5Q3Lf1Q21fu!x-61!x-/!w^$!}[<!}V$jp!x3'!#:l$fu!x-/uQ3M!wvT!s6/]!x-Gafu!x-%Cfufe!x+-!#RWZo!#9_$N!#5X>m!#5XCo!tc%l!#5X4Np!#3l&!v],!w2$!#5l;!#DEE!#5lP!#5X@op!#SZX!#5X$EOQp+01C!#5[$!|M'D!|M3oO2S3O!|M6j!|M&!|J%!v<%fsfofk!|JF20!|J,gfc!#M4-!|J&m!|J%!vSL!$2n&OOf7Q3Of3Q21fw!|J/g01[kS3PQ1E!u[220O2S3Q!u[6k!#3&'R!u^%!xy%ftfpfl!u^G1!u^,h!#840!u^&n!u^%!y8L!#t=&OOf8Q3Qf4Q21fx!u^,!uT$dQ23f5!#3'-lp!{-?!{%$np+01mp!#I4+y!#3'-y!v60l!v6&!~e0^!~u2_!s62`!s62a!#3=Fefy!}X%Gfyfi!#3;&S3S!#3@\23!#3@$T!#3@=21!#3@B23!tf$20!#3@4!zP$o!vr1!wG$!#3T;!#B=E!#3TP!#3@?23p!#Q?X!#3@$IOQS3Uf1O3!&YO&B2mspB012B!z:&4!z:/!ul$!#6=;!ug$!vA,!uq%fx!z:/xQ3R!#9g3!z8S!z$Ddfx!z$%Ffxfh!#?E0!|]&3S!z2&3U!#3I2!zS$V!#3I5m!#5~/!xu%fvfrfn!sS&3T!~~%jff!#ME-!~~%20!~~%!xlL!$1_&OOf:Q3Vf6Q21fz!#5^-f0Q23f7!wh/!zj$!ze<g!{v$!t[$p!#Fe+|!wh/|!ui0o!~|7a!wZ2b!s62c!s62d!wzGhf|!wz%Jf|fl!wx04!u#+!};<h!x#$!uT'!#D-&}!uO/}!uO/!%o&$!uO3!u?G!s6/e!uOGif}!uO%Kf}fmO!#A`_27!#5F$W!#5F>5!#5FC7!#5F$4!#5F4W!#3Z&!vk,!w@%!#5Z;!#B'E!#5ZP!#5F@!w>$!#Q=U!#5F$MOQ!~L36O2S3X!~L521!~L/!u{&fzfvfr!~L'W!~L%n!~N1!~L&4!~L%!urL!#mA&OOf>Q3Xf:Q21f~!~L34!wa+!w\<j!tL$!x6'!wf-@!{t-p!#R~$!ue-3!{w7e!{W2f!s62g!s62h!{wG!tt$A!{z%N!s2$fp!~L,!tm+B!tm04!tm7!t]G!s6/i!tmG!vh$B!tm%!yR$Bfq!}j`;!}j%Y!}j?9!}jD;!}j%8!}j5Y!{~'26p+025!xn0!}~8!#@UE!}~Q!}jA;p!#MOX!}j%Q!}j5:O2S3!%tD5!$9H$!}j+!u{%f~fzfv!}j'Y!}j%r!}l1!}j&8!}j%!urL!#d:&OOfBQ3Zf>Q!#9u$C!}m2!{:+D!t|06!{:7!zr7!s6/j!s62k!{:F!xi%E!{:%R!s2$ft!#<M'!sN-!u4$F!sN%!wJ$Ffu!{`^?!{`%[!{`?=!{`D?!{`%<!{`5[!yt'2:p+029!x2$p!{t?!#:oE!{tQ!{`A?p!#IoX!{`%U!{`5>O2S3!%v?5!%$J$!{`+!u{+1Cf~f!sf&Q3[!{c%v!{e1!{c&<!{c%!uuL!#ly&OOfFQ3\fB!{c&G!#:R2!yv-3p+01H!yv%!~Q$If!$w`%Np+01Jfyf0!#^Y$!y}$fy!tj&@O!'#b$!|X,J!z8ABO4O1!wbA!#xWT!wq%O@!u6%!wu$JO1O!#c>,>fz!u$&A!u$4K!u$AC!u$ECp!#B5X!u$'!y|$K!|x$!~0[D!~0%]!~0?B!~0DD!~0%A!~05]!x\$p!|I&2>p+02!{F$<p!~I:!#;:J!~IL!wJADp!#F^X!~0%Z!~05CO2S3^!~06>!~00!u{+!#a5$!tU$!$46&3]!~6%{fw!#`E$!$C:&!zH'p!u{O!#`N&OOfKQ3^fG!~6&L!#:s2!{V$|!t4&C!{V4N!y`AF!{VEFp!#?tX!{V'!w@$N!zF%!tg-O!tgAG!tgEGp!#AbX!tg'!y-$OO1!}=\H!}=%_!}=?F!}=D!#7/$2E!}=5_!{Q'!~0&!y^$p!}Q?!#<oJ!}QL!wHA!{k$!#F1U!}=%^!}=5GO2S3`!}=6B!}=0!u{+!#_2$!}B%!}='_!wN$p+01@!}B1!|2&E!}@$!u~M!#jj&OOfOQ3`fK!}@&P!#E5:Q!yLAI!{@EIp!#J-X!{@'!w+$RO1g04I`S3a!{9$!us$IO1!s3$GQ1>p+01Df0O3i2C1bpB012Cf5!wS,IO2S3bg03V<S3c!sd&O6!sc,CQ3bO3Q3P!|A+p+02JO2S3dQ1>!|f\M!|f%e!|f?K!|fDM!|f%J!|f5e!w&'!{#$2Gp!#5<%2Ep!}#:!#;MJ!}#L!xnAMp!#G<X!|f%c!|f5LO2S3!%uJ52G!|f0!u{+!#ZW$!tU$I!|f'e!#:}$!u6$Af|fx!#qk$fh!yq&J!|f%!u~L!#qt&OOfTQ3ffP!|f&U!|f/!zT$0g06B!to,!#5h;!wg$!xA,!#=C+T!z#:LO4S3gfCp+01]O?!';J$b7S3h!~%&T!zg'3gO1S3iQ1]!#O=$1XQ1RQ3iO2!'=f$@PS3jQ1YQ!sJ%2g00@lS3kg00k]S3lp,2RT!tc$!sB$lkS3m!{@%TQ1qQ1UQ!'P-$3iQ1WO4g00PVS3n!s]/O3!{s'dQ!to+UQ3e!tc3e!sJ&!t^%!sE$2Q3kQ!tT->O2Q!tO:e!tO$Q!tJ->!tJ'!~/\N!~/%o!~/?L!~/DN!~/%K!~/5op+02Jp!~4N!#F[O!{4G!~/ANp!#RJX!~/%d!~/5MO2S3p!~/6H!~/0!u{+!#Vn$!#OE$!~/'o!wN%3!t9$Bf}fyfu!$0{&!~0$K!~0%!v#L!$1+&OOfUQ3pfQ!~0&V!#;p1!z|+W!yMAO!#;p$!{D/!sWAP!y~%q!{g0q!{g7A!{g=q!{g4A!{g+!tUIQ!tU%r!tU0r!tU7B!tU=r!tU4B!tU%!}<\R!te%s!}<?P!}<DR!}<%O!}<5sp!{P&2Mp+02Lp+02Kp!}P?!#FZO!}PG!}<ARp!#QQX!}<%h!}<5QO2S3t!}<6L!}<0!u{+!#Yd$!}A%!}<'s!wN&!sz'PO2S3up!$Ad&!}N-!}L&O!}L%!v7Lfi!}N%OOfYQ3tfU!}L&Z!#F>2!{?ESO!$0K%!{<&!sTAT!z-%v!{_7E!{_=v!{_4E!{_&!tEIU!tE%w!tE7F!tE=w!tE4FO2O3!||\V!tU%x!||?T!||DV!||%S!||5xp!{8'Qp+02Pp+02Op!}8?!#FkJ!}8L!||AVp!#Q8X!||%l!||5UO2S3!%Uu52P!||0!u{+!#a`$!}%%!||'x!||2T!#c~$J!|~5!||&!%eC$!v7M!$YY$faOOf]Q3yfY!||&^!#;J2!{/EW!#;E&!{+3H!{+;!svAX!sv%!{L2IO2O3g04dUS3zp+01a!slAY!{>%{Q1]Q1YQ3{!{G$S3|f9g01;SS3}g00SnS3~g00ThS40Q40p,5lv_ofg01?dS41O1!s8-A7S42O1O2S43!s=-BJS44!s=%5!s=,0B3S46!|A$!#<H$1Yg01<:S47!sK'Q4!'Y[$48Q!s;/2!s;%9O2S4:!s@04!s@%;O2S4<!s@06!s@%=O2S4>g01<ZS4?g00R>S4@Q10Q3~Q47Q3jg01=?S4AQ45Q4<g01>;S4BQ4@!s%&!'r`&g01>aS4CQ47!s%&!u6$?AS4DQ43Q4:Q!s]7Q!sX1Q4D!uc0Q48g01=aS4E!sS$8O2!un0Q49Q!sA&9O2OB!uq0Q4;!sC';!sC16O1Q4=!sC'=O2O<p,3HlvO4S4FQ4>Q3}Q3~p,6cfk!w{%C]S4G!xL$!s8$Q!wq,47!sN+Q4G!vv%H!w3%!sQ-1S4IO2S4JQ4?Q!w%1Q4A!sh1Q4H!tj'H!ug$!sn,Q4I!sA'!su$KO<p,5Hfk_dO4S4LQ4J!u2'!s\'4!u+<!sH-O1S4M!sz&N!tq:!sU-Q4M!tU'M!tp7!te,eO4S4OQ4N!te32!teD!{>&P!te&Q!teB!x}$P!te'P!teAcO4S4RQ4Q!te31!teD!}:&S!te&T!teB!{+$S!te'S!teAzO4S4UQ4Tg01E4S4V!~Y4W!~|$R!{q$S4XQ!sI$!th1Y!sI'SO2S4ZQ!sl/!vr&[!sI'9O2S4\!sl0!sI&]!sI'PO2S4^!sl0!{7&_!sI'=O2S4`!sl0!sI&a!sI'!vJ$b!sI$!|;3c!sJ'HO2S4d!t80!zY&e!sI';O2S4f!t80!sI&g!sI'MO2S4hg01EYS4iQ1_Q1aO2S4j!#VF%1_O2S4k!sU&!$|I$!s?%bO!'wh%S4l!s/'m!sN'!s\$ng01FAS4og01F]S4p!t,%!$Ey$0000i2D2HapB012DS4qQ4nQ4o!si'!t-+pB1!sF$rQ!to&H!'{e$4sO2S4tQ!tl+4s!tl,^Q1_!s7$S4u!tw,v!s/'w!t:&!tb%4s!tb,!t\'x!t\0!sk,!t\'yf1Q4Eg01GAg01Gg!um'O2Q4keS4zO1S4{Q4vf4Q!s3%|Q4lQ10Q1pg01HhS4}O1Q11Q4}O1g01O8S4~Q10f1O2S50g01OVS51Q10!sE$SFS52g01PXS53!s;'QCS54g01QbS55Q55g01RBS56g01SjS57!#9a$U[S58!tH$8O2S59g01V>S5:g01TUS5;Q10Q!s<$U8S5<Q10!#F+$3S5=O4g01VeS5>O7g01XLQ!tK&Q56O2S5?g01Xnf0f2Q4EQ2Bg01Z@S5@O2Q1G!s6&`f0f2O2Q5@O3dg01[L!tZ$Rf1O3O4S5Ai2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!'qi$HQ10Q3jf0Q1Yf!u/&!+#$$Hf!#A@A!'N\$5BO1i2I7__arith!t1$Ii2J7__sat15!s7$Ji2K!s7&3!s7$Ki2L!s7&2!s7$L!s='M!s=&4!s7$M!se'N5cstr7!s5$Ni2O!s5$6!s5$Oi2P!s5$!t:%Pi2Q!s5$!sh%Qi2R!s5$!tG%Ri2S!s5$!tE%Si2T!s5$1!s5$Ti2U!s5$0!s5$Ui2V4cstr!s4$Vi2W6Hfk_z!sD%Wi2X!s6$c!s6%Xi2Y!s6$e!s6%Yi2Z!s6$d!s6%Zi2[4Hlv!s4%[g04ehS5CQ3|!}I$:O1S5DQ!#>P$!#<J$!#:i$!#90$4UQ4TQ4WQ4XQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4jQ4mQ4qQ4rQ4tQ4wQ4xQ4yQ!|n$Q!|g&pQ!|_2NZS5E!zk&!|U%Q52!z~,4Q!|A$Q56Q!|7$Q!{a%1RO2S5Fg02lmS5G!s<&5DO2S5HO4Q5>O7Q5?Q5A!u}$E!s+$F!s+$G!#4'%5DO2f!vD%IS5I!s/$J!s+$K!s+$L!s2-M!sD-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[S5J!#~E$3jQ1Rg011;S5KQ3|!uD&L!#6+$5L!s6$O2!x%~!x%4g04fOS5M!#LmCl!}[%!$gu$S5O!tz$!#7;%5O!s1,!uH$P!s4'KQ1YQ5!%,N$S5Q!uW&!+;[-f2!#7<$5RQ4vf5!s3&SQ4l!+<j,!yi5!x{$!#7M$2O2f1Q!yx&O4S5TQ!#7T+P4S5U!z&7g01RbS5V!zF9!z]@FQ5:Q!#7o%!+/~%2S5W!zR&g01WE!se7f4O6O7S5XQ20Q55!{lD;!#9'$WiS5Y!s7$=Q5WO3!|,'HQ1ZO1S5ZO2S5[O3Q5GQ!#99&!sJ']!#94$\!ti&O8!|?;!#7i$i2\4__x!$|G$\i2]4__p!#8,$]!wT-!{/&f1O2f2O2S5]!|~$YQ3kQ1Yf!%oA$S5^!#9c$ZO2!s<%1]O2S5_!#=V/H!s+$\!s+$]!#^4$!yJ$!zJ@30!zJ%`!t7&a!z4&b!zR%5bQ5`fFO!#7]$Ii2^!#8X%!#84$^!s+$!~M%!~_;!sJ%!~eri2_1H!s1$_!#7C~!#7C@!|[4Q50!#7<+U!{tYGQ59!yy&S5c!{EJ!|T%=!s^+d!z\CS5e!u6$XQ1Rf0O2S5f!#3m&^!yk1S5gf0Q5Bp!#v,$!sk$!#8L~!#8L?O8g04g@S5!#pu&aQ1Yg04hMS5i!#=J&!+E>'5jO2Q1n!$L-$1!'CA$@!#;R%kQ1pQ1AO1O3S5lO4g04hmS5m!s~&bQ1YQ5i!#7pCZO4O!}Z%Q!t<+S5nQ5lg01L1S5og01KRS5pQ5oO1f0g01leS5qQ3~Q!s;&!s-'O2S5r!wL$H!u8$!s-'O2S5s!#Pq7!sh+!sX'!#Pq$!s^-t!sI45tO<S5u!#@a~!#@aNQ!#@\V!uV,v!{_$v!#@QB5s!#@I+w!s/$!z{~!z{<4!x&$0Q5o!xa,g00THQ1AQ5lO2O2S5xeO8Q1GQ1?Q1DO1S5yg04jBS5z!zY'g015dS5{!za$nQ47!sq&!y`-4g018MS5|Q1Dg02QXS5}!t3$!sF%g02R7S5~!s9$oQ5lO3O3O2S60O3Q3a!w&$Y!{hJ[!{h761!|u$!so$GQ5yQ!u4+dQ5{f0!ty/Q60O3i2`1zpB012`f0Q61g04KiS62Q61!$6W&!sl/cQ5{!sA$!sm2Q3P!+>2$kGS63!u2D\!u2+S64!#Se%5jO2S65!u3&!#=5&0O2Q1Xf0!sK&!+?u+[O1S66O1S67O1S68O2S69O!%;W&`S6:g031eS6;!#6^%63Q64!#<S$6<!#F'$6<Q69O2g04kdS6=!sF%!}W~!}WA5eQ5g!#PuA31O4O1S6>p!$#&$!{G$!#8d~!#8d?Q5JO4g04lES6?!v\&69Q5J!vbyiQ1_Q!xX%@!#ZF+68!#ZF'69!#Z;'6A!s/'B!#Z;/68!#Z;36C!#Z;/!sk,!#Z;%6D!x,Gf7!#Il$6EQ6A!#@1v\Q5Gg02mTS6F!#79,_O2S6GQ16Q1`O1O3!#?q&6H!#@QI=!s~$4m1!s4$HQ!t+%!sy%67!$ar$S6I!#HLI!#@k&Yf!#I0$Q1bO2S6JQ1XQ5^g03fo!y<%O2S6K!#A$0!{bC4!{b%Lp!$R{$!tE$Ii2a!#G@%!#X]$a!s+$!{sG^!sV-!#9hr5O4Q5i!{y$jO2S6Mg04mTS6N!s9%!#>C~!#>C}!#Fl$!#Wi$jO2!#>;B!#FV%j!#Wf,6!w%%!#>C~!#>C:3O6!#9M'Q6M!#8P%M!zI$O2Q!#zG$e!#:V@]!z@%P!#zG%6P!#:/%!#9z$QO1S6RO2S6Sf=!xQx6@Q6BQ6CQ!#4BHQ!#4;G!xa@9!xa$!#T@06RO2O3S6T!xoB!#e%6!sb$!#e%H35!w4%UO!#bm$!#;,$!~>~!~>MQ5CQ6S!#>kz!xTY5!v>~!v>SS6V!#ac,Q5K!vL%O2S6W!}/&W!#a^~!v`G!#aeD32!z?%X!zt$S6Y!#ae-6YO2Q!#aZ16L!sP$!#aW5Q5RQ4vQ5SQ4lf8Q4zO1Q6A!#aS;Q!#a5+!#>k;!#_hNQ!#_c$6T!#_c%!#_P&!#_:J!#_2$!#_&2!#^q3!vE%Z!#^q+!#^gg!%4H$6[!vz,S6\!wQ%6\Q6[fI!#^d+b!#>J%8!s7$b!s+$!#^jLa!s\-!{xr!s+$_!#8c~!#8cp!z3:!#^VO!#8o'S6]!#^VC6^!s_$!#^L&6Z!#^L16_f0Q6Up!$BZ$!sa$!#5G~!#5GQO8Q!#^Y'e!#To%6S!#TG+Q5lO4Q!#]|'f!#U:I^O4O!|e%!#U:-`Q5l!#Wr,f0Q5qQ5rQ5sQ!#\Ny!#:0Yw!w7-!wg~!wgH4Q!#[$'!#Ww-fQ!#Zn$6`!#Zn8Q!#Z9V_!w}8a!#Z9:h!#Z98!#Z4+aQ62Q6a!#Z/6gQ5{!sA$!#Z/7Q!#Z&E`!t{+S6bQ65O2Q6:Q!#Y,/!#nR$S6c!#=R%cQ69O2Q6=!sA%!z1~!z1S6^Q6_!#E-B8!#9G$dp!$F6$!y7$!#E3~!#E3R6VO4Q6?!v{&69Q6V!#9/~!#9/~!#9/&!#W4J6TQ5GQ!#VlO!#VZ$6ZQ!#VM4Q!xR%G!#8~~!#8~Y!#Uw&b!#Uw%eQ6N!s4%!|\~!|\TO!ux-!vP~!vPH!#Tn0e!#49%e!#Tn%fG!${3+i!#5G@aO!${3Cap!$V|XO@O4g01ccS6f!%Mi%\p+02Zp+02Yp+02Xp+02Wp!$W2&Tp+02^p+02]p+02!tn$Rp+01jO<S6gfYO2g01e3S6hQ6gO1Q6f!u^,k!u^Ac!u^Ecp!$YfXO@O4S6ifIO2Q6hQ6i!th$p!v'&1lO1!sA&!s9/O1!,Ab'p+02dQ!,B]+!s6&Q!$]r]!,=f$6!':}>2d!$]rCf!$]r$!,,g46jp+02bp!y3'`p+02_p!x+0!xY$[p!x^'!xY2Up!x^'!xT+!$^eK!$hw$!x:A!wE$!$_1UO!s7$<!$]r4eO2S6!'cu52`O!$]r-!u{+!$hh$fp!#}\$!s\$6!'j,$!sz,d!$]r$!$^D,p!$rb'p!$^-'!$]~%c!$]~$!vCL!$^e&OOfmQ6kfi!$]~%!&En/p!$a\$!z4'e!zD%!#Ad$1N!yB$!z@Zh!z@%l!z@?f!z@Dh!z@%e!z@5lp+02dp!}m'!zJF!#3};!zJ[!z@A!~L$!%-BO!zJ%!z@%>OQS6m!zC/f0O2S6n!z@6!&G[&O2S6op!u~/!$p7$hp+01!+&0&6lO2S6p!zF0fO2S6qp!%=a&Xp!%Uv&Pp!%7$2!zI$!&Gj$!vLP!%7Q&OOfoQ6nfkQ!$},&!zL-i2c3ra!,?a$cS6r!#5x/eQ1RO3S6s!s90!yV&3S6t!zi&!vT1Q1NO2S6uQ!v8?!v,%!ux~!ux5u!ux9p!%]:$!uW'f!uj&v!}I'R!s+$B!%7E$2A!,Oq$Q!%M+'1Q1ef3!%DQ/!,O]>p+02m!}^%w!{3Amp!$y0R!{L%O@S6!%s&$2C!,P&0pB112!s+%1S6y!#3n[!&A3$6z!#3n%S6{O2S6|!#3t1f!%z;DkO4S6}p+02!&=246zp+02gp!#9O&!xr$!#4'@!#;J6!#4'_!wgAkp!w]Op!#4''O@S6~p+02AOQS70!|I&6!'XF52e!#3m+7!zx$!uw+!$r{$kp+01g!#3m&zO2S7!#;5+f1O2S73p!%Hr&[p!%Y{&Sp!%g#&!|4$G!|p&!&F/$!vBP!%Y{$fvOOfrQ6ufn!|p&3!#3j0d2HP!z6$di2e2r!$/I$eS74!|g,@!|g%S75!|j1Q1R!|k2Q5N!w_Alp!|CTp+02CO@S76!|H%B!|H%S77!|K878!%C#$g026lS79g03=LS7:g028?S7;Q16!,K~,!$?:$7<O1S7=O1S7>g028gS7?Q7>Q1HQ1mO1S7@g029JS7AQ7>Q7@O2O3S7BO2S7CO2!%E7'f0!y>'!|k'S7D!#ZJ%CS7E!%Dh-!yb$RQ7CO2O2Q7EQ4EQ1>Q7DO2!~O&7DQ7DO3e!z:2!s5'RO2S7FO2!si&g02U`S7G!s{+6g02:=S7Hg02:eS7IQ!uz$;QS7J!uR$=Q7BO3O3S7Kg02<<S7LQ7:!uW$BO3O6S7M!tX'KQ7DQ1>eO3S7Ng02=QS7O!#4O+!#3f&p!zg%!~~~!~~N!}~-P!}{&!}^?!}S%7F!}I~!}IFQ7?Q1w!$Fo&I!,Sv3!,hL-7!s%=!,`l,S7QO!,T9/O1S7R!s95SQ7AQ1wQ7S!{C%Tg02>fS7UQ7I!td$u!td'tO1S7VO1S7W!sZ$!s?$!sy$2O3!sQ'R!sA-Q!sA'BO4S7X!sn$9O1S7YQ1yg02?RS7Z!y~$!s+?g02@?!,\V$7[Q5|Q1>fvO2Q7[O4!s5%!wm$O2S7\!s;2gO2S7]!ss'[!s?+2R!sf&S7^!sV-2dO2S7_!tQ1!s\-V!s\+`!s;%!}l$S7a!sR6N!sR&O4O4S7b!sV&6uO2S7c!ua7!sb,1G!t6+d!s^&1oO2S7e!t66P!sR+f!up/!sV$g!u@<T!s\+h!sZ,WO2S7i!sT2f~!sQ+j!uB%kO4S7lQ21!w}=!uB-K!se+m!vR'2O2!ta6Q!sO+n!wY/cO2S7o!u?<U!s\+p!tB,[O2S7q!t[6C!sT+r!uB%s!tb'1O2S7t!uB>!~Z,!sj+u!sc'FO2S7v!tl6O!sR+w!wc/kO2S7x!uJ<S!s\+y!sZ,SO2S7z!wc3z!sQ+{O4S7|!uL%}O4S7~!&+g'1!,tr-!,u>+80O2S81!#>]6Q4EQ1?Q1xO1S82!t:$xQ7TO2S83O2S84Q1GQ82g02@lS85Q1g!{@$Q83O3dS86!$pw&2AnS87O2S88Q!$pz%2BNS89Q7TO1Q87!sU$:!t='2g02CNS8;Q1!tj$<O1S8=Q5|Q8<Q1UQ!s?$Q7XQ7YO4O2S8>!#;z$8=g02D:S8?!s~&>!s~$@g02DkS8A!x,$>g02F=S8B!&HT%!z{<!w\6fwO!#3v2PO2S8C!s;2hO2S8DQ7yO4S8E!x@,eO2S8F!x_<W!x4'8G!t>&!uu$HQ7w!x?$8IQ!#3:CH!sj+JQ7eQ!|S1!su$K!s\'!|8-XO2S8L!su6@!su+M!tQ%NO4S8O!~TKL!se+P!s;%!zI&5NO2S8!~I$^O4Q!#6j+`!sb,\O2S8R!s{6D!s{+S!tb%T!t&0!#Hr-f!#Hr'O2S8U!t|>!~6&i!~6,8VQ7vQ!#6M0lO2S8W!sa'!#62,!{z$X!sz2f{!sr+YO4S8Z!t}%[O4fsQ81fo!}$&4!#H_,2i2f1tpB012f!#BV$f0O5Q!#BL$7PQ!~-$!}d7!#>x97!s57!#>l1!-%w4!s/%9O1S8\O1S8]O1S8^O1S8_!#>r,8`!#?,2!s$3S8a!#?=%8aO2O3S8bg03LkS8cg03MWS8d!#?B+2>O1S8e!#>w+!t-$!#?:+!#?U-!tV$!sA'6Q1IQ7<O1S8fO1S8g!#5A+8]!tU%hO1S8iQ7AQ8gQ8i!tZ%jO4S8kQ7Y!~f$~frQ2BQ1>g03NIS8lQ1=Q7FQ7DO3S8m!#6C6!s+%PO1S8nO1S8o!un,pO2S8q!s[4!sa+LO1S8rO1S8s!s[,tO2S8u!#Su0S8v!#7A:!#79'8bO2S8w!#5\%2Q!#71$81O2Q8wO3dS8xQ!#6y&Q89Q8b!#6t+y!sp$!#6\3!v6$!#6\$z!#6\&Q8?!sa&z!sa${g03O6S8!|N$!#6O=8EQ!#5L'8GQ7a!#5#'}Q7cQ!#3Z$~Q21Q8[O4S90fsf0!|+;g1y!|+$g!ws%Q8mg02MJS91Q1=Q81Q7JQ8g!s2$jO3O3S92Q!sB+!wU%7YO2S9!sB$!&Dz-101Q8vg03PHS95Q8mQ80Q8pQ8tQ7Y!yN$j!$ea%!xL$96!s4'tO2S97O9O4!#OG%79Q72Q7;Q7>Q!#PW$2AQ!#PJ$!%-,%98O2S99!#PJ65OO2S9:!#PE'9;!#PE26zQ9!$Jv$9!%@W$>Q6{!#PE'6{Q6{!#PE572O2S9<!sa'7G!sn+6Q7HQ7I!u&$!#P%&98O3S9=O3S9>Q7L!sB$>!s<$O6S9?!t:&9!t=$!#P#$9@Q!#Oz-!sG&:O2S9A!#P,+iO1Q5Np!#g7&!#P2J!#pV;!#P2ZQ76p+02BOQS9BQ90fsQ8u!z25!#NNB!#6<1!s%5!s>$2@!#5i,9CO!#5|29D!s95E!#67%9E!yG%FQ!#NI-!#5}-!sd$!#5}+5D!sA-C!sA&98O4S9G!#5B&!}A%~!#=]+8TQ!#;e18V!#;_%9:O2!#;M$8WQ!#:b%9HO4fs!#5i5!#4|+O2S9I!}{7!#4h/9FO2S9JO2S9K!#4k0uO2Q9JO3dS9L!#4k/9F!#4k'9M!#4k8!u_$O4O2S9N!#4k-!sa$9N!sa$OQ!#D?&Q!#D:Xx!#D:3QO2S9P!s;2iO2S9QQ7hO4S9R!s>+2fO2S9S!t%8!{9$!#>y&9TQ7a!wF$O4S9U!#D0DI!s`+VQ7eQ!#R80!w]$!#@O'!#BL,YO2S9X!su6A!su+Y!tQ%ZO4S9[!#D0JM!se+\!yf&!#d?%w!#44$yO4!#8k/!s_+]O2S9!#Tb51E!sx+^!t_%_!t#0!#D,-g!#D,-9`!ty>!#4L%j!#D,+9aQ8H!#Gf01mO2S9b!sa'!#Gf,UO2S9c!sz2f|!sr+dO4S9e!t}%fO4S9gftQ9Ifp!|,&5!#;&-!#D'&HQ7IQ8QQ!#7+$hQ9:f0O5!#cc&5VaS9iQ9:!ue$6!#A6$9jQ7?Q9jQ5jQ7A!s/%!#3E$kO2S9l!#9f7iQ1YQ6w!$p@$9m!$3:$9nO2S9o!#9|&!#q#%5OQ!$?H$!#I@+if!$`>%2S9pQ!sX+`!#:7%!t2+5O!sM+qO2!#:2%!#8m$rg05C;S9sQ5Og05DVS9tQ5O!$4Z~!$4Z4!%H>'!vf$uO2S9v!$lv+9uO!%H>0!sH%w!$m%'9x!s/'y!$m%/9u!$m%39z!$m%/!sk,!$m%%9{!$6889xQ6EQ4lf:!$l{$9|!$;xg!$NKD!%7h9d!$ljE!$l_,!{+$}!$<j&7O8!$NtC9~Q!$<q'!%5c$S:!$wd+Q1Yf2!zs%:1!wd%:1!vl$!$Xl0!$OI%:2!$C@B!,B,$:3p!#?-&WO3S:!$UT'h!$UT%9!s7$!%Gd$!$:[Xb!sh-!$:gr2O2!&3x&!}2,9r!}2&Q9qO3eQ7Hg05X4S:5Q9:g05X`Q9j!}F$kO3S:6O3S:7g05YKS:8Q9:Q9kO2O6S:!#|z$>Q:7Q9q!#C~%::!#C~5!tI%9mO2S:;O2S:<!#D1+jO1Q6wp+02ip!#D6M!$5f@!#D6UQ6xp+02COQS:=!#7b%!#:w-9_Q!#9&19a!#8|%:;O2!#8j$9bQ!#8#%:>O4!#7|9!#lDQ!s+48f!#DD%:?!#DW3:@!s95A!#Dj%:!#K3$:Bg05Z`Q:5!#SP5!sf$!#Dl+!#E/-!t<$2O3Q9kO4S:C!#Dl/!v60RQ!#@Y'9!#Z+&9o!#Df%O4S:DQ7cQ9ZO4Q21Q!vH&!#Rz5IQ8rO1S:E!uD+2S:F!#;m6!#Dt/:BO2S:GO2S:H!#Dt/9IO2Q:GO3dS:I!#Dt/:B!#Dt':J!#Dt8!ug$O4O2S:K!#Dt-!sa$:K!sa$L!#Dtby!#Dt3RO2S:M!s;2jO2S:NQ7pO4S:O!s>+2gO2S:P!t%8!{|$!#?h&:Q!#@\&O4S:R!#DtDJ!s`+SQ7e!#C-$!s}+2O2S:T!s\&!#C;-ZO2S:U!su6B!su+V!tQ%WO4S:X!#DtJ!#pT&S:Y!yt&!#52%B!#Dt$hO4!z@5p+!+,y$:Z!sx6F!sx+[!t_%!#Eu0!#Dt-h!#Dt-:]!ty>!#57%k!#Dt+:^!t~1QO2S:_O2!#He01nO2S:!#3r'!#He,VO2S:!#s^2f}!t,+bO4S:c!u8%dO4fuQ:Ffq!|=&6!#E+8:5Q:;Q!#84$eQ9o!#E+/[LS:fQ9oQ!&|2$!$$g3YQ5iQ5Q!#DS$:g!$\l$:hO2S:i!#WY':j!#WY29n!$$K&oO2S:k!vj%lQ!sP9n!sE%mQ:!#Yh$>Q:m!#X-':mQ:mO3eQ:lg05HZS:nQ1nQ9n!#;@$!#XC09oO2Q!t=%Q7GQ9n!s3%!#X@&!u^%3S:og05\^S:p!uq'O6S:q!t@'oQ:m!#;4&r!#;45:_O2S:s!#;%+kO1!%GC%jp!#;-M!$InE!#;-P!$0Z@np!$J:Ip!$0d0O@S:tp+02DOQS:u!{w6:OQ!#4D':Q!{i0:gO2S:v!#<-%O4S:wQ7cQ:W!#8j%!{+=!#<4<I!#<467!sG38^!#;f&x!#;y4y!s95z!#<4&z!#<4${g05^2!#Yz+!#<4/y!#hy;!t<$!$%P,HQ8\O1S:|!sI&:|O2O3O4S:}!#<O;!vn8:i!vc-~!vc6!#<O2IQ!#<G/;0!#306!#<G0{O2S;!sS$!#h&0:FO2Q;1O3dS;3!#<G0{!#<G';4!#<G9}!#<G&;5!#<G/{O1Q;5!sa$6!#<GT{Q7z!#;}$7xQ7`O4S;7!#6H'2hO2S;8!sX1!#;p,Z!#6Q&;9Q8HQ7!#VZ$;:!#;p3mQ7e!#9g$!sb+3O2S;;!sG&9TQ7qQ!$#?%;<O4S;=!#;,A!$--%S;>!|8/!$C-@!'JZ$;?O2S;@O2Q7pO4!y:5p+01_O2S;AQ7d!t`%B!#;-;i!#;-%S;CO2S;DO2S;E!u$9!#;4-l!#;4+;F!t'3;!'w|$S;GO2S;HO!#[8%!$,i'8GQ7iQ7jO4S;I!to%JO4fvQ;0fr!z[&7!#Xk;:v!#7e$;KQ:i!#:e+Q79Q:i!#kF/!$3V$!s/$!~'$;LO2S;M!#;%+!$2x%;N!%My$Q;N!$om'27f0!$og,!uX%7JQ1@Q1=g05L^S;O!s1%MGS;PQ1@g05MeS;Qf0O1O4O3S;RO2S;SQ21i2i1xi2j2bsn10112i00021112j00!t'%g05^^Q5kO1S;TO2S;U!#<H';V!#;v2:hQ;MO2O2Q;Vg02X3S;WQ:gQ1nQ!-x{+Q:h!sR&!uv%!$sz+5iQ;G!$sO,;X!#[$%!v$88Q6n!v%-!uG$!u<6!u#+`S;YQ3PQ5!$-@$DQ5lO2S;ZQ5y!t22f0!st@i2k1o!sy$kS;[!uz&;T!x+&;NQ8H!tD,CQ4EQ;NQ;U!#3d$!s1$!sE$e!w~+Q!wy$Q!wt$Q;QQ5l!wp%g05_f!wB$O6S;\!xs-!w9&;XO2S;]!u|,fCO6!{Q$X!v{$f0O!%d4$!,i92!#7V$!wr&7G!x#+6!#tM%:i!#q4+;LO3S;^O3S;_g02TJS;`!sG$>!sA$!#U8$;Ng05RVS;a!tq&6Q;_!%Zx+DQ;R!v,$jS;bO5S;c!uy%S;d!v3'c!v6$NeS;eO3S;f!#@i5;HO2S;g!#@i+lO1Q;?p!$M:&!#@nJ!$c^J!#@nK!#@i@op!$d&Np!#@n'O@S;!u?$EOQS;i!#5T5;7Q!#9=';9!~l&;]!#II%O4S;jQ7cQ;<!#<y$!#4}=Q!$'8;7!#@^>7V!#@93;k!s95l!#@L%;l!#5G$mg05SlS;ng05a<Q5@!#@95!sn$!sT$o!sD37WO2O3Q;LO5S;p!#@7;!v<2;U!v4+q!v4'S;r!v7'S;s!'4Q'1!/$@7O!uE't!uP,uO2S;v!#8m6S;w!#@M/;mO2S;xO2S;y!#@M/;0O2Q;xO3dS;z!#@M/;m!#@M+{!#@M8!uu$!#@M$|!#@M-!sa$;|!sa$}g05TXS;~!|^$!tn%!t{%!~K%;]Q!~=$<!#9P'Q;b!#5#%8B!$:a$NlS<1Q1BO2S<2Q1UQ!s4$g02OUS<3g05V1S<4!x%$>Q;of0!#=B6!s+-8YQ8X!#AW$8WQ8GO4S<5!#@T+iO2S<6!#>$7p+02[!#={&<7!#={25iQ5a!#9:+O!#r7&O4S<8!#Aw28PQ7e!#@=$!t&+4O2S<9!sG&:QQ8RQ!$7B%<:!|U%!uP<[Q!$<+%S<;!tf05`O2S<<O2Q7`O4!}j5p+!+SL$<=Q8J!t:%>!#AQ;!'aa&S<?O2S<@O2S<A!t]9!#AQ-m!#AQ+<!#BV05aO2S<CO!#Wb%!$<C'9TQ8LQ8MO4S<D!td%EO4O5fw!yO'0Q93O3S<FfsQ21O5p+028O!+J|&i!#GT%;wO2S<Gf0g02YfS<HQ<GO1O;!#80%;iQ!}1$!|U7!#4E<!#4T7!sD5!#4]1=!}n&<I!#4M,<JO1!s$AS<K!#4p%<KO2O3S<LQ8cQ!$8?'!#4f-!st$!$PK8<IO1S<M!sD'8gQ<MQ!$7m$!s<%S<NO4S<O!#5%%!v5$!$2x%l!w7$TQ7FO3S<!,?\%Q2=O2S<Q!#Mt5!#4S,<RO2S<!&W+1S<T!#4d6!#4a/<LO2S<!#@G%!#4^+vO2Q<UO3dS<V!#4^/<L!#4^'<W!#4^8!uR$O!|r$X!#4^-!sa$<X!sa$YQ!$7+C<5Q!~}+<7Q;U!~B+ZQ7cQ<:O4S<[Q21Q<EO4S<\fwf0!zc$!za$!#I;3g!w,4:O3S<]!{O'v!$70+<NO3O3!s?,93O3!$6w0S<^Q<TQ95Q<PQ;uQ2=Q<R!$6u%<N!$6g%!x$%_!s4&<RO2O9S<`O4g069PS<a!|%&!xu'<Q!#9[7<bg06:^S<c!/8^~!/8^V!s/-!+>98!#SLD!#e7&p+!+C|$<d!#hX02>O2S<!$V@,<6!#57%!$Fg-3;O2S<!$V6<mO2S<h!s_&i!yb$!sJ'8F!s=&!$U}$<k!#hz;:Z!sP&lQ!$Wy-:!$0P$S<m!u,/FO2S<n!t_<kO2S<o!s_&pQ!#eb+[Q:a!s=&q!t_%rO4S<s!#i0JbO2S<t!sh&u!#8R-!#z'@BO4O1S<vO2S<wO!$X7,;8!ss&x!w6/:O2S<y!uU<lO2S<!#Xk$S<{Q!#l&'7[Q:U!s=&!$UK$<}!#;K:3<!#;K'~O2S=0O2S=1!uu>!#;K$3?!#;K'!t$3<v!$sl&=!s'$3!sg,9S!td%=4!x3/BO2S=5!u\<jO2S=!zM&=7Q:N!u\-!#p_$S=8O4S=9!ua$=:!'1s$JQ<Qp+01F!~J&!-Wj,!$qv$fAQ=0!{<$!w1$!-{0%<wQ!-HY:3?!#Ct$mp!$np&!#MBA!+yd/<!-c2%!/,/,S=;!'J>,Q=2f=O3S=<Q1!+/433<!ts$p+039p+038p+037p+036p+03!sI$!yI$!xB$3p+032!/,f%p!%44$!$qC&BQ<~!'Sz-2n!'T202o!s6130!s621O!'TR3S==!&z;%!t1'v!#O/?3Bp!%,iM!#PU,O@S=>!$rN$XfBO1!#Em$!#q{%=!-t[&!%}$&!,k~c!s-&!/6GUi2l2r!&U/$lO2i2m2m!&=f$!yS$7Q<cQ1!#9S~!#9S~!#9S2!$=Z&p+01eO2S=@!#9S1=O2S=AQ<xO4Q!#4}'<{!#8o/7_!~%&B!}|%C!#8o;9]!sP&DQ7eQ!#3Q0EO2S=!#cd&=7Q!$=,+[Q9c!s^&F!t0%GO4S=H!#8@JaO2S=I!sh&J!#8@LAO4O1S=KO2S=LO2Q!#:^/39O2S=M!v0'pQ!$Bc+[Q9!#O<$S=N!t~%O!#7i;;!#7i&=PO2S=QO2S=R!uF>!#4}%>!#7i;=K!#7i'SO2S=TQ<j!w,/AO2S=!x''<fQ9Q!u,-!#=?%=VO4S=W!u2%X!#7:$I!#7:%E!#7:%I!#7:6Qp!#5@'!#7:%=L!#7:<>!#7:$!#75Fp+02d!#7:6!tY2S=Y!#7=/Sf=!+?H7!#9/$!#7565p!#7'&!#<Q$p+032p+03!t9%!#7='cQ!'O1,2IQ=P!#70/m!#7@1!#7PF!'dl7!t1/K!#7@@Ap!#7;Sp+02X!'GZ%!#`n$I!#7@-S=ZO2S=[!#5s%!#7C~!#7CI!s-$lQ6u!#7,~!#7,R!#6|Z!$jb&p+!+p0$=!${,12<O2S=]!#4#$!#3r-!#6|/!#GK%=!#`e$=_!#6|;8R!sP&`Q7e!~u2DO2S=a!~u,!$j2+[!#]:&S=b!t0%cO4S=d!#6|A<=!s[&e!#6oL@!#6o$fO2S=gO2!#8o038O2S=h!t0&=7!#ZA+7[Q8L!t<&i!tq%j!#6o;:!#6o'kO2S=lO2S=m!u99!#6o-=!#6o<f!#6o'nO2S=oQ=B!vx/@O2S=p!vx'xQ8DQ<;O4S=!#L+$=!+Sp%H!#6^%D!#5'%H!#6^2Q6uQ=l!#4e+!#6_&g!#6_<=!#6_$!#m,K!#6_:!/'&3!#6\%n!#6\::p!#6W9!sD$2p!#6W&;p!#6W%30!t6$!#6\'b!#5Q/HQ=k!#6</l!#6L1!#6lF!#6\@HQ=!'eG@3@p!#pCX!#6\&V!t5$!#6\0sO2S=t!#5+%!#6\~!#6\Gp+023!#6V~!#6VI!#6MZ!%,_&p+!,,4$=u!#6M1;O2S=v!#3]$!#3P-;!$@o52b!#gO&=!$oA$=x!#6W;7q!sP&yQ7e!~]2CO2S=z!~],!%+M+[!$/D&S={!t0%|O4S=}!#6WA;A!s[&~!#6WL!'{F$>0O2S>1O2!#8J037O2S>!#Ww&<f!$+:+7[Q7i!t<%>3!tq$>4!#6W;!'xG&S>5O2S>6O2S>7!u99!#6W-<!#6W;>!&uh&S>8O2S>9Q=!$d$/?O2S>:!u,'mQ7]Q;>O4S>;!ty%<!#6W$G!#6W%C!#4{%G!#6W6>6!#4`/2!/A_$>1!#6Z<!'zD$!$>LL!#6Z:G!#6Z8>8!#6Z:9p!#6U93!#6K'!#Xd$p!#6U&o!t6$!#6Z'a!#5O/GQ>!,KT/2k!#6:1!#6jF!#6Z@GQ>!'Us@3?p!$#rX!#6Z&U!t5$!#6Z/>=O2S>!#5J&!#6Z~!#6Z?p+01o!#6R~!#6R@!#hC[SQ!#dR%!|~,:O2S>?!#3B$!#35-!#6<7a!#6<&>@!}D%A!#6<2<|Q7e!~1%!#ax'<mQ:NQ=8!sY%BO4S>C!#5e8<l!#5TL>!#5T$DO2S>EO2!#7G036O2S>!$nn&<xQ:`Q!#h#%>G!#5C;8!#5C'HO2S>IO2S>J!vl7!#5C0;!#5C<D!#5C'KO2S>LQ=wO4Q!#lF'=4Q<dQ:YO4S>!%6w$>!'aC$1F!#56%!+-u%2F!#567I!#3</!%e&$>f>Q>E!#59<;!#59$!$`bK!#59:F!#599K!#59:8p!#5492!#5&&!#d}+!#54$n!t6$!#59'`!#4-/FQ>!+v2/2!+9q1!#5IG!#59@FQ>D!#59@!{|$!$6$U!#59&!'T>%!#59/OO2S>P!#59~!#59>p+01k!#51~!#517!#cp[VQ!#a:%!#4S+9O2S>Q!~n%!~a/!#5$7`!#5$'R!}6%S!#5$2=NQ7e!}n%!#_H'=4Q9QQ=!$^b$>TO4S>U!#5$8=D!#5$L=!#5$$VO2S>WO2!#AO035O2S>!$~8&<mQ9bQ!#dg%>Y!#5$;7!#5$'ZO2S>[O2S>\!vl7!#5$0:!#5$<!-gj&S>]O2S>^Q>@O4Q=!$0t&<jQ=@Q9\O4S>_!tl%`!#5$$E!#5$%A!#3F%E!#5$7[!#3'/!#L+$=!xD$Q>W!#5'<:!#5'$!%3rK!#5':E!#5'9]!#5':7!#4~:!su$op!#bn-!#4~$m!t6$!#5''_!#3x/EQ>Z!#4S/!+H-1!#5;G!#5'@EQ>V!#5'@!w6$!$D$U!#5'&S!t5$!#5'0aO2S>b!#5'~!#5'6Q;H!#4y~!#4y-!#ad[J!#_;&!#4C+8O2S>c!~^%!~Q/!#4p7_!#4p'!$V8$>e!#4p3iQ7e!}^&!#]I'j!#]I&O4S>fO4S>g!#4p9`!#4pL<!#4p$hO2S>iO2!#64$!#4p'4O2S>j!s}'4Q8WQ!#b[%>k!#4p;!+Q<&S>lO2S>mO2S>n!vl7!#4p09!#4p<h!#4p'oO2S>pQ>RO4Q=!$mG&=BQ=\Q8PO4S>!#D`%!#`[%D!#4p%@!#33%D!#4p7m!~p0!&$l$<!xD$Q>iQ1oQ>o!#4q79!#4q$!#4lF!xe$!#4q:D!#4q9oQ>o!#4r86!#4m9!#Pv$np!#SJ/!$&J+D!#4r'^!#3g/DQ>l!#4B/!+V21!#5&G!#4r@DQ>!-iB@3!w8$!$QoU!#4r&R!t5$!$$^1>s!#4o~!#4o-Q;T!#4g~!#_u^d!#]B&!#41+7O2S>t!~L%!~?/!#4^7^!#4^'u!|l%v!#4^2>3Q7e!}L%!#[P'=B!#[P&O4S>wO4S>x!#4^9y!#4^L!+d&$>yO2S>zO2!#5z$!#4^'3O2S>{!s}&<jQ7xQ!#`b%>|!#4^;!+`r&S>!s'$~O2S?!$OX7!#4^08!#4^<y!#4^&?1O2S?2Q>dO4Q=!%hO&=^Q=uQ7mO4S?!#`]$?4!#4^$CQ<Qf~!~u&C!#4[7~!~Y0!&=h$;!xA$Q>zQ1oQ?1Q;T!#4\5!+bj$!%xEK^!#4\:C!#4\8?1Q?1!#4\85!#4W:op!#4M%!#Rp,!$#l+C!#4\']!#3Q/CQ>}!#4+/!+kl1!#4lG!#4\@CQ>y!#4\@!w9$!$_HU!#4\&Q!t5$!#4\1?5!#4\~012=p+01_!#4Vx!#]y[!$EF'!#3x+6O2S?6!~;%!~-/!#4M7]!#4M&?7!|[%!$Xh3<qQ7e!};%!#Zg+^!#Zg&O4S?9O4S?:!#]y9|!#4ML:O4O1S?;O2S?<O2!#5i$!#4M'!xR$!%:o&=B!#_J,?!$Xp;3!+tW&S??O2S?@O2S?!$XpD37!#4M;?;!#4M'BO2S?CQ>uO4Q>?!tg'wQ<tQ:SO4S?!$Xx$?!+lX%BQ<Qf}!~f&B!#4M6?@!~J0!&K2$:!xA$Q?<Q1oQ?BQ;Tp+01j!#4P37!#4P$!#4KF!xf$!#4P:B!#4P9BQ?B!#4P84!#4K:np!#4A%!#R@,!#}]+!$Cc+\!#3E/BQ??!#3x/!+yN1!#4`G!#4P@BQ?;!#4P@!w<$!$lmU!#4P&P!t5$!#4P2F!#4Pzp+01[!#4Ho!#]8[^!$@n&!#3j+5O2S?G!~,%!}x/!#4?7\!#4?'H!|M%!%xl3=FQ7e!},%!#Y~'=w!#Y~&O4S?JO4S?K!#Af9N!#4?L9!#4?$LO2S?MO!#?p%!#4?'1O2S?!$O3&=^!#^a,?!$@y<!,'_&S?PO2S?QO2S?!$@yE6!#4?<L!#4?'SO2S?TQ?7O4Q>!$@`&>@Q=IQ9VO4S?U!tl%!+9C$1AQ<Qf|!~U&A!#4?7Q!~90!#]0%!xA$Q?MQ1oQ?S!#4?%ip+01e!#4B16!#4B$!#4=F!xi$!#4B:A!#4B9SQ?S!#4B83!#4=:mp!#43%!#Qj,!#{E+A!#4B'[!#37/AQ?!$@h0!,0Y1!#4RG!#4B@AQ?L!#4B@!w?$!%;tU!#4B&O!t5$!#4B2W!#4Brp+01W!#4:f!#\Q[S!$={&Q<9!}j%!}]/;UQ<!#@z%X!#3a3bQ7e!|O%!#Xo'>@!#Xo&O4S?YO4S?Z!#3a9i!}S06dO2S?[O2!#4Z$!#3>'0O2S?!#hd&=w!#]/,?]!#3>;2!#3>'^O2S?_O2S?!%fxD35!#3>;6d!#3>'aO2S?bQ?HO4Q>!v/'>RQ!$t2%S?!%HX$?d!#3>$@Q<Qf{!}Q&@!#3>7_!}51!#[V$p+024Q?[Q1oQ?a!#3>%!&YR$p+01`!#3A/5!#3A$!$YYK!#3A:@!#3A9aQ?a!#3A82!#3<:lp!#32%!#PP,!#yM+@!#3A'Z!~60@Q?^!~i0!,EM1!#3QG!#3A@@Q6!/Ut@!#kU$!%\:U!#3A&N!t5$!#3A2e!#3Ajp+01S!#39]!#Z{[r!$:T&Q;;!}\%!}O/;UQ;!$ej$?f!#303{Q7e!|A%!#WA'>R!#WA&O4S?gO4S?h!#308>3!#300[O2S?iO2!#4%$!#AB'oO2S?!#\O&>@!#[Y,?!#gh<1!#30'lO2S?mO2S?!#ghE4!#30<!,8@&S?!t_$pQ<7O4Q>!&D>&>!#^a$dO4S?!#gh$?rO4f~Q<Qfz!}=&?!#3,7m!|y1!#Z$$p+023Q?iQ1oQ?o!#3,%gp!+u=&!&Q;$!#30,!,Hi$!$UIL!#30:?!#309oQ?!#go91p!#3'9kp!~y&!#O3,!#wR+?!#30'Y!}}0?Q?!#go0!,Qg1!#3@G!#30@?Q6[!#30@!so$!&,OU!#30&M!t5$!#302!#gocp+01O!#3$T!#YM[V!$t/&Q:!#Gw%!}>/;UQ:Q!{P%t!~w48Q7e!|0&?!|0,!#Uk%O4S?uO4S?v!#X}9q!#KdL6!#Kd$wO2S?xO2!#4;$!#3B'nO2S?!u^'>R!#ZN-z!#3B;!,Y>&S?{O2S?|O2S?}!vD7!#3B03!#Kd<w!#3B'~O2S@0Q;9O4Q?!%'8&>uQ:ZQ:[O4S@1!tl$@2O4f}Q<Qfy!}O&>!#3B7|p!}30!#Xu$p+022Q?xQ1oQ?~!#3B%!&|L$p!,3W&Zp+01V!#3E'3!#3E$!$R2K!#3E:>!#3E9~Q?~!#3E8!#su'!$w77hp!#N9/!#u~+>!#3E'X!~:0>Q?{!~m0!,^>1!#3UG!#3E@>Q?!&r`@!#hT$!&buU!#3E&L!t5$!#3E1@3!#3EZp+01K!#3=K!#XB[Y!$oR&Q9W!}=$S@4Q!}3/;UQ9T!{E%5!#373VQ7e!{}%!#Tc+u!#Tc&O4S@6O4S@7!#K:9!%WB06UO2S@8O2!#40$<!$U6&>d!#Xn,@9!~_;2!,gH&S@:O2S@;O2S@<!uo7!~_12!#>{<U!%Xx$@=O2S@>O2S@?Q:QO4Q?G!sr&?7Q9]Q9^O4S@!$GN$@AO4f|Q<Qfx!|l&=!~b7@;p!|P0!#W@$p+021Q@8Q1oQ@>!~b&ep!,53&]p!,Gb&Up!,}a$!u8'p!$N=N!~e;=!~e9@>Q@>!~e8!#q~+!$rb7gp!#M`/!#t/+=!~e+W!}Z0=Q@!-gI/2!,lN1!~uH!~eA=Q6!,tv@!#fi$!~`Qp+02LO@S@!,`;$!%R'$=!~h3C!~hSp!$XK$!~`A!#Vh[M!$k:&Q8K!}$$S@D!}'0;UQ8G!{:%E!#pg3;Q7e!{r%!#S|'?7Q!%I0+@FO4S@G!~W:b!~W1LO2S@HO2!#3P$<!$_S&>u!#Wd,@I!~W<n!~W+JO2S@KO2S@L!uo7!~W11!~W=!#bv$S@MO2S@NO2S@OQ9T!#Z3$!uc&H!%M%&S@!to&QO4f{Q<Qfw!|^&<!~W8!y3$!|B,!#VY$p+020Q@H!~W$N!~W&!#VY$p!'1%5!u8,p!$K[Q1L!~Z9<!~Z:NQ@NO3S@R!~]7!#p3'!$n`7fp!#M8/!#r<+<O<S@S!~`&V!}U0<Q@J!~00!-'f1!~pH!~`4S@T!t426!#c6A!uU$!~^Qp+02KO@S@UO4S@Vp!%]f&<O1O2S@WO2S@XO2S@YO2S@Z!~r%!$}/Kp!$+S$!~j8!#VA[j!$gD&Q7g!}2$S@\!}50;UQ7`!{D%]!~a3;>Q7e!{|%!#SU'?HQ!%o>+@^!%V#:={!#JHL!-/~$@_O2S@`O2!#3z$<!&s=&?7!#W],@a!#3%;!-%g&S@bO2S@cO2S@d!v17!#3%00!#3%;@!,RP$S@eO2S@fO2S@gQ8G!#Z+$!sr%<7!%s}&S@h!to%iO4fzQ<Qfv!},&;!#3%7cp!|f0!{?$3p+01oQ@`Q1oQ@f!#3%%!#VU,p!'$j0!u8,p!$IYQ!'%I%!#3+6;!#3+9fQ@f!#>`8!#nr'!$k/7!~r$!#Lw+!#p{+;!#>`'U!}p0;Q@b!~N0!-0d1!#36G!#>`@;Q@_!~{A3p!~vTp+02JO@S@j!#>`$I!t8$!#>`2k!~lCf~!~a1!#Uz[b!%MZ&Q:`!|a$S@l!|d0;UQ7p!zs%m!~X3:YQ7e!{S%?!%V},!#Rk%O4S@nO4S@o!~[:8!#>;0XO2S@pO2!#3Q$=!sw'?H!#Vv,@q!~8<!->4&S@rO2S@sO2S@!&~+Eo!#>;<X!~8&uO2S@vO2S@w!%c7$!%Nb';9Q:UQ:VO4S@x!to%yO4fyQ<Qfu!|9&:!~88sp!{u0!#UK$p+01nQ@p!~8$v!~8&!#UK2p!,;|,!u8'p!$FwQ!,2B/!~;4:!~;:vQ@v!~;9!#ml'!$h17!}u$!#LP+!#ou+:!~;+!#=,0:Q@r!}c0!-<11!~KH!~;A:Q6X!~;A2p!~6Tp+02IO@S@z!~;%H!t8$!~;3{!~;;fz!~3$!#Tp[d!%GD&Q9b!|S5;UQ7!#9t%|!~#39\Q7e!{B%!#R0';9!#R0&O4S@}O4S@~!~#:V!~#1>O2SA0O2!~x%!%bw-!#Uf+A1!~#<!-LE'A2O2SA3O2SA4!ul7!~#1n!~#+SA5!~&4!&qT$SA6O2SA7O2SA8!%oO$!%H{':QQ9XQ9YO4SA!#p?$A:O4fxQ<Qft!|$&9!~&7A3p!{d0!#Tk$p+01mQA0Q1oQA7!~&&!#Tk7p!-b,$!u;'p!$DEQ!-SH$!-aU$f|!~&39!~&9A7QA7!~&9!#lf'!$e07!}s$!#K{+!#no+9!~&+S!|w09QA!-+|/2!-GE1!~:H!~&A9Q6>!~&A!v%$!}}Qp+02HO@SA!-4T%G!t8$!~&2A<!~&3fv!}z$!}q4<\fwQ<Q!%k:6!y`,<@p!wB0!#Ot$p+01lQ<<Q1oQ<C!y`&!#Ot7p+01!-Ti%2!-WI$!$=UO!,wn-f{OO!u$%0!u$5!y`/<CQ<CO3SA=!yc7!#g+'!$]z7!yT$!#F]+!#i5+8!yc+R!xX08Q<!$AM0!-`{1!ysH!ycA8Q5`!ycA0p!y^Tp+02GO@SA!%^5%F!t8$!yc3!%^8'frQ6;!yR&<b!y6,;Dp!vm0!#J%$p+01kQ;@Q1oQ;H!y6&!#J%7p+01!-]Y%2l!y6%!$6IN!-`0$Cf~fzOO!%q:<A@!y6/;HQ;HO3SAA!y6&r!y6/!#aU'!&3_<!#A[+!#c^+7O<SAB!y9&Q!x-07Q;C!xa0!-gF1!yIH!#V74AC!t43?Q;hO4SA!wZ$E!td%1O2SAEO2SAFO2SAGO2SAHO2SAIO2SAJQ4EQ1EQA@O2Q6;QAAQA!,Bx$!&72$Q6;!v?'AHfj!sI$BQAGf<Q6;!u`%A!yP$<!sA$CQAEfb!s1$!tR0f;f:O4!s$,SAK!s5/!s$?!&8m%!&8b~!&8b[!&7b%Q<bOReO!/?9&!%xa,!%zQ$5@Q<QQ!%}u3AL!&EJ73eOBOBi2n3sf!&ne$nOB!s-9!t?&7PQ1!'8`-Q87Q8qQ!'7A2!'_88!t<$!su%!~H$!vN$gf0p+025O!2'|$_!#6@$!'iN,!'l#'AM!'iS&!s9%Q!'_o&Q!'_d4!s[&1O3Q!'^K9ANQ7MQ7NQ!'ZM6Q6}!'ZK~!'ZKXAO!#5_%!'ZKEDp!'ZK~!'ZKET!'KL$!#I-,!'Ro-sQ!'PY2u!';C&Q7xQ!'Ne%APO4SAQ!'C]9O7Q86Q8:Q8@!&SX;!'H^-!'2#7!',W%!'1w,AR!'E[?!zc$!'EV4AOQ!tw<Q8bQ!'B''!sL$!&,5-!'cR%SAS!|W7SAT!up9xQ8yQ8{!&/C8!'4n$ARO4SAU!'>q<!uB$!&-k&ASQ92Q!'>53ATQ95QAS!'>0596Q!'=rA6!&QR&!+]Q%AVO2SAWO!&eU9N!+AE$AXO2SAY!&P$'AZ!'=}5AWO2O2QAZ!'&l/!sB%!+^'$SA[O!&e0&A[QA[!'>8/9<!si'!'>,$!s3$!'>,6AVO3SA\O3SA]!'>,+AVO3O6SA^!t/']QA[!&dw%A_!#3Z/!'=z&!'sT9lO4!'>7~!'>7XA`QAUfsQ8q!'>7z6!'eR,SAa!&;j3Ab!s95c!&;}%Ac!yd%d!'>7;!sd$!'>78!t:$2O3QAVO4SAe!'>7VAYO!'>73Af!'>77!&xI$nO1SAg!uB+2SAh!'>?CAdO2SAiO!'L%1qO2QAiO3dSAj!&;v/Ad!&;v'Ak!&;v8!ud$O4O2SAlO!&;v,!sa$Al!sa$m!#6K59gftQAh!'7;H!|:%nQAY!&]N,9iQAYQ!'6eA!~\%o!&q8$ApO2SAq!'6e1A!&Zc&1>Q9pQ!sF+!'6S3AX!'6S&ArO!'6S&AYO2SAsQ9sQAXQ9tQAX!'6I~!'6I39vQ9yQ9zQ!'4wBQ!'4p~!'4pE6]!+JNF!'4bO!'4_%!'4U3!xc%tO2Q1XQAt!'4U;Q!'3v&!s+$!'3k~!'3ksAs!'3k&Ar!'3k$Q:5QAY!&zH$AuQ:8!|+$!'3Q$Av!#9J&uQAr!#9J&w!#9J/!'3;&!#9J9mO4!'3P~!'3PXA!%fo&!'3PI!v]%AoO2SAyO!'3[3AzO4!#4D9Q:BQ!'1JRAqO!'1J'A{Q!'1J,!t7&!#8#2IQ!#7w0|!'1B7!'1+1Ah!'1+'A}Q:JQ!'05=!'+r-:\Q!'&}1!'&]1!,RH$!|Z%~!#@e$^!#u+%!$`H$B0O4fuQA|!'%zEAy!zX%B1QAq!#7k,:fQAq!'%u?A~!#7c$B!&k:%B3O2SB4!#CQ'B5!#CQ2Ap!'$S%SB6Q!sE8!'%j%B7QB5!#84%B7!#C`'B7QB7O3eQB6Q!'%e$Ap!'%e6!xN$!'%e+!tE'!#Cx&!uN%3SB8Q:p!u\'O6SB!'=n&B8QB7!}C&B!'=n0!'%U&!}C:n!#Cg$!'%j~!'%jJ!'$j+B;!|#6!'$j=B!wI$<O!&},'B=Q!&},,!yt>Q:{Q!&~>RB4!t7->!t76!#BD5!s%'2<O1SB?O1SB@O1SBA!}[-BB!&~V7!&~@1A|!&~@'BCQ;4Q!&}I=!&{H-;BQ!&yL1!&y+7!}[$BDO2SBEO!&y++!&xs%BFO4fvQBB!&xsEB<!zs&GQB4!&xs0B4Q;MO2Q!&vT4B3!&vT+Q;WQ!}a$!&vO-B3!sM&!&vO5BD!&vO,BHQ!&uZ';ZQ;[Q!&s\6BHO2SBI!&s\,?!&s\$BH!&s\A!xt$!&s\+!u/'!&s\&B4!&h7$BJQ;`QB4!&sI2Q!&sD,BJ!&h[,O5SBK!&s8%BL!sS&BKQ;!~:$M!~:0!#aB&!~::oO4SBN!#aZ~!#aZUOQSBO!|y6!&r>7BIO!&r>'BPQ!&r>,!zH>Q;mQ!&p91!&oa$BFO4SBQ!&oa5IQ!}@,SB!{i$S!#j^7BTQ!&o91BB!&o9'BUQ;{Q;}Q!&n=;BI!y+&V!&n=7!&n,,Q<3Q!&m{B!&aP1!#<`2i!s+$`!~1&W!&m?8BXQ!&a{%!#31+<>Q!&k+1!&jd1BWO2SBYO2SBZ!&jg'!&jV%B[!&jV/BB!&jV$B\!&jV?BTO2SB]f0Q<HQB]!&jQ,BOQ!wy$!wW7!&jQHI!s%-!sD2!sY-8h!xk%^!#78'1SB!'{|,!s$9SB`!#UM%B`O2O3SBaQ8cg05ahSBb!&jQ5B!'{G-!&jQ0!tI$!&jN+!z\/!s%%8\!tI1c!&jo%B!#Vp$BdO4SB!#V1&!vS$!'{^%5bZSBfQ<PO1SBg!#:>>!v6+!2l@$SBh!uh5iO2SBj!sl7IQ!#:t$!&{]'SBlO2SBm!#am1Bn!&kVCBaO2SBo!#V^1BSO2QBo!|{$p!#V^/Ba!#V^'Bq!#V^8B!#V^'Br!#V^-!sa$Br!sa$s!#c98!&j~$B[O4SBt!&j~IBfQ<]O1SBu!{q'S!&jx+BdO!&jx+BS!&jx6BvQBnQ95QBgQBRQBiQBl!#ce%Bd!&jj%BiO2!s1'lO2O9SBw!#cx-BEQ!'6',!'2y8!'5{%!s%+!+%C+B!&cq'Q7J!|w$!'15-wQ!'5~,ByO2SBz!'2g8!si$g05c8SB!0l-'!#:P630O4SB|O2SB}O1SB~O2SC!,%'&CSC1!#>m3D!#<q&C1Q;W!#@O$!#>m/D!sM&!#>m/BWQ!'6'=9Q6nQ!ur$!uG@Q!uBB1O4SC2O2SC3O1O2SC!#K/&`!'6X-g02fdg04^MSC5Q!um$C!%;R$!'6i6!t_;!t&+k!v@&B~!xb,8H!sF,!'6a&C0O!'6a&C0QC0!'6a&!xR6g05dA!th$!'6h'eI!s6%6!'9X-BY!vS$g05f^!$'6-!#}V$C!-p~%g03cKg03dX!xn;C7O1O2!#~7&g0225SC8QBxQ!,c|$Bxg051d!se8p+02HO5SC9!-\/$!#~y%Q3!1w@-!tW+ilQ!t;1!tt/[e!to:!sU9lJ!sUE!tI'!$--%g00O\!s\%Q1!,},&4GE!so;3!ty;gL!tyPmU!tyH3u!u/5+02O!s{9nb!tRF!x40Q!,i$$BxQ!wt$!wv,C5Q3f!s[A!#4_-B!'O|'SC:!sr3!u0/N!u06p+02K!s>13d!uV644d!w&O462!sUH3b!u^1p!,,o$!wK-!2@t+C6!v0KC!3@A'SC;!v0;g050!$Z&4!$5`,O5!tz$!$0=2!s$NSC<!#9Q0!s%~!s%~!s%~!s%IC!30+%!s$~!s$~!s$?SC=QC6QBxQBYf>Q!+On$26O1Q5|!{Z%O2SC!+OM%!sA&g05QHQC<QC=O2QC>O3eQ4EQ4@QBx!sO%!s1$g02eXQC!zy$e!#`$%!,vd%`Q47QC!$qq$1SC?!#`=+YQC?O3eO<!#U[%W!#U[BE!#U[0D!#U[1E!#OU$C@Q;`QBE!#U[<7QC@QBxQ1DQB!+@v$jSCAO5SCB!#?T2BNO!+i~$CCO3eSCD!#=^&BQCCQ;NeO3SCE!'J15<CO!,#d&B|O1Q5`p+!&k^Mp+!&hEWp!#Uq?QA>p+02FOQSCFQBtfwQBm!#H'4!'HAB7!#OC0!#L0$!'vr1SCG!z=5H!#N|%CHO2O3SCIQ;ng05h4!'H7+1HQ8]O1!#Nf+!sn$!sT$J!#}s28eO!'H<'CK!#W%/<[!#Sg>!s+&[QC0!$U<$!#S_4CLO4f!1DE'!#Wa-!'Jd+2SCM!#Ka6SCN!#Mt/CIO2SCO!#Mt2mO2QCOO3dSCP!#Mt/CI!#Mt'CQ!#Mt8!ue$O4O2SCR!#Mt-!sa$CR!sa$S!#Xh48!|9'Y!|9&TQBxQCA!#F@%!#Xc=CJ!#Xc'!$Wc-A1Q!$VP1!$V07!$0T$O2SCU!$V&'!$Uq%CVO4O5fx!th'm!#Wh$CWft!#Wh'9!#Wh3CNO2SCX!#Wh$CXO1O!+I6&B}Q!/827A7!}F+C2O1Q!,|n$!%&G;!$T`;!}KoQA;p+02GOQSC!z{-!w#A!z{+8H!z{%!vr6ZO4fxQCM!$Ye6!$%|/>Q79Q<!+Ku$Q!#r#,A!sM+SC[!#On25`!+LM&C[!#8:%<CO2QA=!+L}3<<O2!+Lz,!s`'!#py&<<!+<f$C\Q7LQ<<!+Ll,C]!x#&C\Q<C!#p|%C^!#6h%CY!vJQ!zQ%C3!$]n&C_!vU7`!vU<Q9FQ!+IO1!tHAC_Q!$^V,!t/'a!t/$!#3[2!#3a'?O1SCbO1SCc!#3k-d!$^t7!+IA1CM!+IA'CeQ9MQ!+HJ=!$m^-@qQ!$lKAk!#S|<2O4SCf!xL%!vu$g!zT$!$lH%!$l7%ChO4fyQCd!$l76!#o,1A0!y#&iQA7!$2R17!$2R<@u!#yb$C!s'$k!$2G26!$2G/!sF+!$2G46!$2G&C!t8$!#x|$7O2SCmQ9sQA6Q9tQA6!$2G~!$2Gc9~Q!+<tDLO4!$]l,\O!-[R$!$/v~!$/vyCm!$/v&Cl!$/v,7!$$D$CnQ:8!yP$!$/v$Co!#3[&nQCl!#3[&p!#CE5@v!#8}+fO1Q6Xp!%H,>!$qc;!#9&nQ@zp+02HOQSCq!~%HCgQ!$vh,!}F'r!}F<!$/TA!$zo1!#6S%kO2!$zw&CsQ7cQ@n!#oF$!t7&!#Az4!#550t!$x/7!$/T1Cd!$/T'Cu!$/TA!u%0!%0L0!#4L%O4SCv!ty$!%/w/@aQ!%-AA!#5b=3O4SCw!#5b'Q!%-;,!%-&%CxO4fzQCt!%-&6!$0F1@v!{$&yQCk!$0F0Ck!$0F?@e!#5b%z!#}1$C{O2SC|!#=f+}!#=f2Cj!$0F&C~Q!sE8!$0F%D0QC}!#63%D0!#O/'D0QD0O3eQC~!$0F%Cj!$0F6!y@$!$0F+!tE'!#>K&!uN%3SD1Q:p!u\'O6SD!t6+1QD0!}k&D3!}k7f!}k,wO1Q@!|x$!%_9;!%/e;!}poQ@!t5$IOQSD4!z_E!y~/CzO2SD5O2!zr'D6!zr/!ye>!$07A!tB8C|!t7-7!t76!#@E5IQCbO1SD8!~--D9!%6I7!$0#1Ct!$0#'D:!$0#A!u10!%G708H!%G7&D;!u%$F!~-0IQ!%ELA!~->!s{$<O2SD=!~1+!%EI+!%E8%D>O4f{QD9!%E86!#@j1D5!{F&?QC|!$0q0C|!#s@C<!+&=/!+#:CCSD@!~#4{!#Y4&D@Q;WQCz!$1e1C{!sM&!$1e5@M!$1e,DA!#r1>=!+%6R!$2W;<!u3&DAO2SDB!s{,fH!#[z$DA!#[zA!{<$!#[z+!uy'!#[z&C|!#Rg$DCQ;`QC|!#[z<;QDC!tN'!$2W$DD!$2W%DE!sS&DD!$2W$DF!#4K6NO2SDG!#4N%D<O1SDHQ6Lp+!%xn=!%I;:!#4VoQ@Up+02JOQSDI!}&E!|I%DB!%,m%O4SDJ!}2/!{z>!$2K5!%QG$D>O4SDKf{!#>l5!#3d+SDLO2SDM!|{7SDN!$2K2D9!$2K'DO!$2K:<!xx&DB!xx&P!xT-!$2K[!%`?15!$2K3@=!$2@1!%`_%DQ!vi$6!#4u/9Q!%^tA!#4u=5O4O2SD!,Az&Q!%^n,!%^]%DSO4O5f|!v#'9!#Yx$DTfx!#Yx'=!#Yx3D!{5$U!#Yx$DU!$2b,DIQ!x8$!wn7!$2bK!s85!$a?=Z!#9u'1SD!++#,SDW!s3,!s$9SDX!#bs%DXO2O3SDYQ8cQ!$2l7!st$!$2l8!tD$!$2l866!t:,Z!$2b%DZ!t:%[O4SD\!{v&!vS$!$-L%!$2U:!uu'!$2H5D]O2SD^Q<Q!$1v1D_!%XM7!#c$-DYO2SD`!#c$1DMO2QD`!|N$a!#c$/DY!#c$'Db!#c$8!uM$!z:%c!#c$-!sa$Dc!sa$d!$1v8!%hk$DSO4SDef|f0!%f66!$1v2!$1n&DM!$1n+D[O!$1n+DM!$1n6DfQD_!$1n%DLQD]Q2=!$1n%D!#]s$0QD]O2Q<_O9SDg!$1f'D=Q!#bF7@>O2Q1o!-:H&!&>4<!%eu:!#8-oQ@Bp+02KOQSDh!y{$e!%j$;SD!+VZ'Q!'x4$!uN%!#:R$D=!#:J~!#:JWj!|D+!%`p8SD!'&%$!'yu~!'yu~!'yu;={Q7x!#7u$=!,K+,?y!#_l$Dl!&=v-@O2!#9+2?!&uI%;UQ=!&?b$D!%P`3!sS+!'I$%SDnQ7eQ<{!%~T-K!t&6!+M}%DoQ;;Q=!$F6$Dp!+3gC7]!%Oa4:3O2SDqO2Q<i!uI/?O2SDr!tH4N!tH&sQ>tQ=~O4!%PX4!&$%'!37z'DtO2SDu!u?3!s{'!#<ODG!#5;$!,X30!t@,:3!&$A&DwO2Q<!+79/GO2SD!,Pj3?j!u?&yQ7gQ!'I\$O4SD!%L:$1O!&u_%!0'x%2O!#7{,1y!'ft$Dup!'R}%3?!'W;%Dq!''G6Dvp!&X}>!~<3!'w%CD{!%9i-Dw!''@:Ap!'E9%!'ve,!'V}+9p+03Cp!'u0%!&uV%!'v~,i!%8Q'fBQD!2IH/33!$5_,p!&77$!s605!s626!%?o?fBQ:3!%?l@Gp!$|]R!#5I$!&$3&]!'vx3D|O!%FK1!s-&!'GI~!'GI/!s-&!'f['!s-&!x}$<!'Ga~!'Ga@!#6Jv8Q:!#3?$Q=5!#3n$!#3a'DsQ;UQ<!$l8$D}!#5y2<uQ7e!~02J!#3O'DyQ:TQ!++_%D~!#5WC!+2b/!#3F$!#l2@FO4O1SE0O2SE1O2!#7A03>O2SE!tZ+oQ?6Q<l!#5i?!3ML'E3O2SE4!#5i\FO4O2SE5!#5i9E!'VC'E6O2Q=7O4Q!+3<'Dl!'Id+O4SE!0gu$1N!#5K%J!#5K%N!#5K5E4p!#3['!#5K%E!'V+7E5p!#BxN!&&{:!tR-SE8!#5N-E6!#5N:@p!#5I9!'eu+Bp!#5v&!#4N$!t9$!#5Q'h!%F|/NQE!2$X/32!#541!#5dF!%NE@NQE!'V$AFp!#F9X!#5W&\!uX%!#5Z0E!#4r&!#5Z~!#5ZOQ!'u7~!'u7~!'u70=VQ9Q!#5G%U!#3;$!#3--;UQ<!#s-$E!+k]3=JQ7e!}f%!#5G'I!#5G+lQ9WQ!+&=%E;!#5GC!+-V/!#5GFE!#5G$<O2SE=!#B&23=O2SE!t,'DyQ?GQ=D!#5G??!#5G'?O2SE@!#5G\E!#5G$A!#5G:<!#5G'BO2Q<fO4Q!+/}'<i!'J'+O4SE!30v%M!#5G%I!#3s%M!#5G2Q6uQE!#3U,!#5H&=!#5H7Ap!#NyN!#5H:!3]i3!#5E%B!#5E:?p!#5@9!'d`+!th$!u>$!&w=+M!#5E'g!#4:/MQE!%\d/31!#4}1!#5UF!#5E@MQE<!#5E@Ep!#R7X!#5E&[!uX%!#5E1D!#3m%!#5E~!#5EGp!%`l$!'sx~!'sx~Q<;Q8D!#56%p!#3&$!~u/;UQ<!&,r$E!&;I3=eQ7eQ!+Mz/2H!~t+<iQ8KQ!+$\%EF!#56D\!#56Q!0d-$EGO2SEH!#AO&!#56'<O2SE!#ke&DlQ<9Q=`!#56?!0`s&SEJO2SEK!#56\D!#56$L!#56:G!#56'MO2!+??$!+-7+{!'JI+O4SE!'dQ%L!#56%H!#3a%L!#567Kp!#3F-2H!#59$H!#597Lp!#~'N!#59:L!#599M!#59:>p!#549!'d`+!#T6$p!&x4/L!#59'f!#4-/LQE!&;u/!+If7!#5IB!#59@LQEG!#59@Dp!#`EX!#59&Z!uX%!#591O!#3i%!#59~!#59?p+024!#51~!#51@!#5$Z;>!#^\'>:!~t%!~g/;UQ=!|j&P!#5$3~Q7e!}G%!#\V'<{!#\E+SEQ!#4v:Dn!#4hL!4-]$ERO2SES!#@p&!+]0'<i!#aA+!#4[;=!#4['TO2SEU!#4[\C!#4[$V!#4[:R!#4['W!+Iw&!++;+p!'JF+O4SE!+GO%K!#4[%!0nm%2K!#4[7Up!~h/!%zF$Cf>QES!#4^7Vp!$>PN!#4^:K!#4^9W!#4^:=p!#4Y9!#Ov$p!#_~/!sX$3!t6$!#4^'e!#3S/KQET!#4--!+WVG!#4n2!#4^@KQER!#4^@!-fY$p!#mxS!#4^&Y!t5$!#4^2Y!#4^~!#4^>p+020!#4V~!#4V7!#4MB!+ee-<}Q!+btA!}W>B!}W%!,=c&Q=3!+7e%5Q!+ak%E!2P_%!+akCQ6u!+al/p!%}i&!'|;$!+au9EZp!$ZZN!}1;!4<53!+aak!t+$!}#+d!{t0JQ<~Q!+`o/!s<&vQ!+_r'!sf%!{52\!{5~!{58Q@N!{'~!{'0!zzC!+\G-=OQ!+Z,A!zz>A!zz%!'Pv&Q!+Z&&=UQ!+YS%E^!zz%!+YSC!zz$Q!y30!%~x$!'v5$!+Y]$Q=S!z{3]p!$lwN!z{;I!#9-8=SQ=SO3Q=ZO2SE_!yI~!yI0!'d`~!'d`H!+R[-=jQ!+PNA!y8>@!y8%!+$%&Q!+PK&=pQ!+P,%Ea!y8%!+P,Sp!-^g&!'nU$!+P6$Q=n!'`s2E`p!%IxN!y9;!+P1;Q=nO3Q=sO2SE!'xd~B!']=&d!y3y!y&D!+I-,>4Q!+FyA!y&>?!y&%c!y&'!+Fv&>:Q!+FX%E!'?t%!+FXXp!'f|'!+F^$Q>8!&94%o!y,/cp!%OzM!+F\TQ>8O3Q>=O2SEe!y,{p+01`!x}p!xtC!+@=->GQ!+>RA!xt>>!xt%f!xt+!+>O+!+>>%E!2=q%!+>>]p+02:!+>A$Q>K!xt&np+01j!xw,f!xrKp+!+>BVQ>KO3Q>OO2SEh!xwsp+01\!xog!xfD!+7{,>YQ!+68A!xf>=!xf%i!xf+!+65+!+5|%E!&az$!+5|iQ>]!xf&mp!'Wr+!xi&!xdLp+!+6$VQ>]O3Q>aO2SEk!xikp+01X!xa^!xXD!+/c,>kQ!+,xA!xX><!xX%l!xX+!+,u+!+,d%Em!xX%!+,dk!xX&lp!'Q41!x[$lp!#}0N!x[;!+,j0>!'A4g!#CuU!x4D!+#9,>|Q!'}NA!x4>;!x4%n!x4'!'}K,!'}:%E!21E%!'}:kp!&A+'p!'J816QEnp!#swN!x4;!'}B0!'yU\p+01P!x+L!w{C!'vg-?>Q!'t|A!w{>:!w{%p!w{+!'ty+!'th%Eq!w{%!'thpp!'Bq:QEpp!#jdN!w~;!'tp0!'q'Tp!#p{$!'39`!'n=-?OQ?!#SF[9!wm%r!wm+!'lO+!'l>%Es!wm%!'l>up!&f75QErp!#asQ1Q!wp9!'lF0!'hYLp!#Or$!'+7W!'f;-?]Q!'dsA!w_>8!w_%t!w_+!'dp+!'d_%E!2AO%!'d_zp!&d60QEtp!#fOQ!&df%!wb7!'dg0!'`zDp!#=:$!&}0N!'^\-?kQ?!#?+[7!wQ%!$Ox'!']9,!']$%Ew!']$~!&Sp0QEvp!$YlQ!&TH-!wQ5!']00!'YC<p!z&%!&vFE!'V}-?zQ!'U:A!w@>6!w@%!-[;'!'U7,!'T~%Ey!'T~~!'T~'p+01RQExp!$^%Q!/Rf3!wC3!'U-0!'QA4f{!w8$!w/1Di!uP,!'KlhDRp!$`NQ!1S}%p!&ux'OO!$bh$!uP'!'Kq0!'H%+fw!&kI+Dk!u?-!'BTgD=p!$bbQ!/M/-p+01@OO!$b`<Ez!#Mu$!'BK'wO1Q@ZO2SE{O2SE|Q!&hW$Ez!&hC$@RQE{!%00%@N!&hW'!s\%fo!sI$SQ@YfA!&hW%VQ@!th$A!sA$TQ@Wfg!s1$Vp!'@<,f@f?O!&h+,SE}O4!s$I!$g'~!$g'bQDk!&hP$DHQ3c!$|B$E~O!3Fi&DIQ!$pe087Q!$p/6F0!%'D7!&gJ-!&hY;B~g06<[QB|!0'_~!0'_~!0'_'!0lqTg03W!&Mc$!0Ig,1\O1O3SF1O2Q5:!0d@+!0>dDGQF1!sS&O7SF2!&P$'F2!0JRGdQ3jg03TPQ4uO1SF3!0UQ+4uO2O!1H9&F3f1!s?%1!s?&!/s:1!#9S8!1o8%VO!/sQ~!/sQX2SF4O6!&p-1BOQ!&,0/Q87QBjQ!&'f3F5!&qG=!sx%!&q@AA!t8$!&gu,5@!&q@un20!su%10211000!s'$p+02f!%1v$!&qi4e!/mg$!%O,$1QQ!/_D$6sQ!/^w;QO2SF6!/^w~!/^wUF6!/^w>!/^g1!/\E'!/X#'F6!&q]F3p!&q]~!&q]/F6!xy9!/WG$!x7$eSF7Q78!&un/!/OH$!uDIF!uD~!uDF!&s{6!s+%!'^f&F6O2SF8Q7kO4SF9Q21Q7}O4SF:!/CQ57Q!/3|,F;O2SF<!&qB8!/C3%!%'H%F6!/C-'F=!&tNA!s+%8IQF8!/1c$F>Q!/1c%fsQF<!&t2O7PQ!u?$!tu7!%1zBI!%-q817!%1z0!%214!/:G/SF!%mh,SF!-eV3!s$3SF!-ef&FAO2O3SFB!%2#/!&lA-F!-ed0!%2B-F?!%2#9!s%/l!tI3C!%26%FC!tI%DO4SFE!yU&!vg$!&9\'8mO1SFFQ8uQ8q!#7p2G!/9;CFBO2SFH!%1`1F<O2QFH!y>$!-eX0F!-eX+F!-eX9!tw$O4O2SF!-eX/!sa$FK!sa$L!-%0>8}!z2,M!z2'SFN!&x|IFF!%1X%F<!%1q+FDO3O3SFO!sB,9!s7$P!&yK1FGQ95QFFQF;Q8tQ8p!%1t%FDQ97Q96O9O4Q9?Q!/5O'9BQFN!/3O:!%fe4!uH%!/0Y%!/0:99L!%eGA!s+%9UQF8Q9ZO4SFQ!s|$fO4SFR!/$4D!/#~+:9Q!-ri'!-p^'!st%!-p%>!%Zv::D!ta'!sh-!-lz9:I!%YnG:RQF8Q:WO4SFSQ!-\[@!uY-!-dS+:qQ!-a6'!-^61:w!t&'!t#B!%R_;:~!sh6!-ZB9;3!%QOG;:QF8!-BS$FTQ!-Ed@!ug-!-SU+;dQ!-J4'!-G41;j!t&'!t#B!%H$5!sh&q!tl,U!sk'SFV!-:69O7SFWQ;z!&Rz<!-B'9!%GGK<8QF8!&Qz'!-<g'!-<YAFWO2SF!%x?%FX!-<T0!uD<Q<LQ!-9k'!sL$!-8k9<VQ<WQ!-7G@<Z!u/'SFY!u2'SFZ!&K$C!-64$<`O4Q!-5T-!t^%!'C@8F!+^}$!%:X~!%:X~!%:X%<k!vP$rO4SF\Q21Q!-+{F=;O3Q!-#b~!-#bR!s-$!%/h/!-#V~!-#V~Q1>Q=CQF8Q=GO4SF]!wZ$!,yCE=YO3Q!,sy~!,syYF6!wP~!wPT!wGJ_!wG$cO4SF^!wG$!,n+KF6!,n+~!,n+L!,j=~!,j=~!,j=~!,j=F=x!xi$|O4SF_Q21Q!,d>LF6!,d>~!,d>O!,`O~!,`O~!,`O~!,`O5>AQF8Q>BO4SF`!x[$!,[cKF6!,[c~!,[cR!,Wt~!,Wt~!,Wt~>Q>S!xM$TO4SFa!xM$!,S0KF6!,S0~!,S0U!,OA~!,OA~!,OAm>e!x=$fO4SFb!x=$!,JUKF6!,JU~!,JUV!,Fh~!,Fh~!,Fh\>v!x,$wO4SFcQ21Q!,A|IF6!,A|~!,A|W!,>7~!,>7~!,>7M?8QF8Q?9O4SFd!wt$!,9KHF6!,9K~!,9KZ!,5^~!,5^~!,5^<?I!wf$JO4SFe!wf$!,0rHF6!,0r~!,0r]!,,,~!,,,~!,,,'?X!wX$YO4SFf!wX$!,%4HF6!,%4~!,%4`!+}G~!+}Gv?f!wJ$gO4SFg!wJ$!+yNEF6!+yN~!+yNc!+ua~!+uae?t!w9$uO4SFhQ21Q!+qEFF6!+qE~!+qEf!+mX~!+mXT@5QF8Q@6O4SFi!w'$!+ifEF6!+if~!+ifi!+ev~!+evC@E!vu$FO4SFj!vu$!+b+EF6!+b+~!+b+l!+]|~!+]|2@]!vg$!&Jk%!+YgFF6!+Yg~!+Ygo!+Uwz@m!vS$nO4SFk!vV$!+R,EF6!+R,~!+R,r!+N=i@|!vH$}O4SFlQ21Q!+JKFF6!+JK~!+JKr!+F[LFZ!+F[BF6!+F[~!+F[r!+Bh8F[!uC,!+Bh~!+BhlFmO3Q!+?]'FmO2Q!+>J~!+>J~!+>J8F[!+>J4FVfvQ!+>,?!$KdG!+=~$!$<4,5@!$<+6!+=~b!+=i3F7Q!+=/1!+;<$!$F?H!+;<~!+;<1!$F?I!$E{$APO4SFn!$Cb9O7Q!$E?C!$E-$!+::%!$E-QAOQ!tJ<QFBQ!$Ak+n!$Ak-ASO1SFo!$Ak8p!u=9IQFJQ!$@G:!$=l$ARO4SFq!$@6JoQFOQ!$?g4pQ95!sC$!$?g=A^Q!+71'A`QFq!+5#:AdQ!+2f1!ty&!+21$!+1b9AjQAkQ!+0>7FR!+0>D!+00+AvQ!'~]'!'|S'!$?E$!'{kVA{Q!$?E,!sh'!'z}8!'zcC!$?4$!'ysH!'ye+B9Q!'vb'!'tX1B=Q!$>J,!'s~VB>!sh6!'rx9!'r^C!$>{$!'qkH!'q]+BLQ!'m~'!'kq1BPQ!$>{,!'kJP!$>j$BFO4SFr!'fO9O7SFsQ!'jf>!'jXbBXQ!$>j,!'h{'!'hmAFsO2SFt!$>j%t!'hm0!uD<QBaQ!'ef'!sL%!'d#8BpQBqQ!'b[:!$>Y$B[O4SFu!$>YC!'am$BwO4QCDQ!'D7'CFQFu!'B<:CIQ!'@<1!tB%!'?Y%!'?:9FvQCPQCQQ!'=n8!'=`W!#H>$!'<p'!'<bAFvO2SFw!w]&w!'<b9!':g-!t-&!':+GC]Q!'8+4!sg&!'7>O!sZ&!'6i$!'6:9!'5xC!#Nr$!'4hH!'4Z+CoQ!',c'!''h'!sq&!'';UCs!#PR&!sh/!'&M8!'&3ICv!#Tz-!'$_H!'$Q+D2Q!&}N'!&{S1D6!t#J!#72;D7!sh6!&z'9!&yiID;!#[I&Q!&o>@!ud-!&x++DEQ!&rg'!&pf1DJ!t#J!#7@6j!sZ'SFx!&k,9O7SFyQ!&o[>!&oMbDQ!#bS&Q!&f&%O5f|Q!&mKAFyO2SFz!~a&z!&mK0!uD<QDYQ!&jD'!sL%!&iI8DaQDbQ!&g}:!#dK$DSO4SF{!&g}C!&g?$!&fo9!&dz$F{!&dz<F|!&dz1!&c4$!u4$!%#R9F}Q<!$OZ~!$OZ~!$OZ+DmQF8Q!&a#&!&]JFD{O3Q!&XA~!&XA~!&XA~!&XAhD}!wW$!&W#%!&SVFE8O3Q!&N>~!&N>Y!$OT~!$OTzE:QF8Q!&L|&!&ISLF6!&IS~!&ISE!&Eg~!&Eg~!&Eg~!&EgFEE!x_$!#=q%!&@|LF6!&@|~!&@|H!&=8~!&=8~!&=8~!&=85EP!xQ$!&<$%!&8rLF6!&8r~!&8rK!&5-~!&5-~!&5-z!$hi$!&3yLF6!&3y~!&3yN!&21~!&21~!&21g!$i4$!&0|LF6!&0|~!&0|O!&0f~!&0f~!&0fV!$iZ$!&/YL!$iZ1p!&/Y~!&/YB!&/C~!&/C~!&/CG!$hP$!&-6L!$hP6p!&-6~!&-6@!&,x~!&,x~!&,x6!$gF$!&+kL!$gF;p!&+k~!&+k>!&+U~!&+U~1>Q!$f<$!&'HL!$f<F!&'H~!&'H7!&'2~!&'2p!$e4$!&%}L!$e4I!w5&!&%}~!&%}~!&%}m!$d-$!&$pI!$d-Lp!&$p~!&$p~!&$pb!$c$$!&#cI!$c$Qp!&#c~!&#c~!&#cO!$az$!%~VI!$azVp!%~V~!%~V~!%~V<!$`t$!%}II!$`t[p!%}I~!%}I~!%}I%!$_n$!%|<F!$_n`p!%|<~!%|<r!$^h$!%{/F!$^hep!%{/~!%{/SF|!uP,!%{/~!%{/~!u?%}!u?-!%{/~!%{/jF~O3Q!%zm'F~O2Q!%yZ~!%yZ~!%yZ1F}!%yZ'!%yR3Fxf{Q!%y5`Q!%qp;FrfvQ!%qSj!$G6,87!$Lmu!%qSK!sO9i2o3Kpm!t8$oi2p3Khd!s3$pi2q2K!%vj$qi2r2H!+=s$ri2s3Hb!3=k$si2t3RD!s3%!3vS$ti2u2S!3a]$ui2v2H!+>Y$vi2w2RD!s2$w!s+-ui2x3_H!0O;$xi2y3_H!1Zi$y!2FU$!u--12!vW&!uL%i2z2_!3-^$z!sRE{4Hac!2T\${!sT+1!sT3i2|1!%xy$|!}6$f0O6i2}3Ea!u[%}i2~3Hpm!sn$~i303HhdpB0130!tQC!s+$}!sL?212|i312Hr!sx$1!uQJ322FR!sX$2!sR'1!sR<32HI!sR$3!u{=!sR'43H!8pi$34!sSCp+01E!z/-!tV'1!v&>2!s{7!+,B$!sL-3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH0!sLH?!sLH@!sLHA!sLH1!sLHdi352HBpB0135i363He!}[%6i373HA!}b$37i383HA!s_$38i395Hself!s5$9i3:3H!2To$3:i3;4H!2at%3;!t1$Bi3<1P!s7$<i3=2Pm!s2$=i3>4pad!t0%>i3?4pad!t1%?i3@3rst!s3$@i3A4pa!s4&Ai3B3eo!tJ%Bi3C3how!s3$Ci3D4skip!s4$Di3E5star!s]%Ei3F4out!sC%Fi3G3in!s3%Gi3H3nx!sN%Hi3I3Bu!#5Q$Ii3J3s1!tp%Ji3K3s1!to%Ki3L2s9!s2$Li3M2s8!s2$Mi3N2s7!s2$Ni3O2s6!s2$Oi3P2s5!s2$Pi3Q2s4!s2$Qi3R2s3!s2$Ri3S3s2o!s3$Si3T3s!1:[$3Ti3U3s0!s3%Ui3V3ra!s3%Vi3W2!v8&Wi3X2Σ!s2$Xi3Y3Σ!t{%YpB012mi3Z1!wA%Zi3[1s!s1$[i3\1!wt%\i3]2l!s~%]i3^2!vK&^i3_2g!s2%_i3`2s!s2%`i3a1O!s1$ai3b2O!t<%bi3c2rv!s2$!#:5$e!s+$ci3d2g!y=%do").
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
