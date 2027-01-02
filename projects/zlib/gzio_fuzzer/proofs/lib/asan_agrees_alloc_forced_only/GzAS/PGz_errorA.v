(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzKeepA KitA WalkA RtCalleesA IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import KitAW GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import GzLeafA GzWalkAS.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGz_errorA () := KReplay.lz_vm "#%Y`K47Corelib4Init5Logic2or02I!s@8eq00!s@,7Numbers7BinNums1Z00K!sD?2!sD=8positive!sKI1!sKG3C46Stdlib5Lists4List2In!ul29Datatypes4list!tO/!sF81!vT<!s@:eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9ALLOC_RASI!t%h2Gz6GzDefs4gzst!xV/!u|8!sF>prod00I45stdpp9bitvector;definitions2bv!yC@N!zA4!t/,6option00!vst3rtsI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!v=4!xy%3and00C5!zU&6ZArith6BinInt1Z2le!sB<3opp!sC=pow!s|>tC!t[8notC!yRr;Z_MEM_ERROR!~i@1!tHs6g_self!vA=add!wZ,!~o%7ListDef6Forall!w{:2or00C!zK;3fst!sC=snd!u_l5GzRel5fp_ofC!|k@;bv_unsignedC:!tMg4GzAS:PGz_errorA5GzErr7ge_at14!t\A7Z_to_bv!#9I9x00C!}%:5!|q$7Prelude5bvmap!vmi3Lib6MState2MS!szm5Frame3mk!{dA3!y'l;GzContracts3gz!~d=6shiftrK!#6SB2!tii6Common8PropExec7seg_rom!x,nImageA5asegs!s}m2FP4frm0!|F~r3geIK!#<,@!#5vs=GZ_STATE_SIZE!#?utrt_credit!~E3Peano2le!#6B=6length!tct7rt_live!y4m4Step8rw_cellsI!#3>lCells4cell00K!s}x5!z0<3na!#Ft>!sE$1!tcy1!|u~r5ge_hd!#?Osx_ha!yjk!s},3g_x!szs5g_err!{dnExec3evt!w|~!w|$g2!v%s7set!v'm!s~,8set!x~x!u#$msg!#CF~!#CF$S1!#J=78eq_ind_!vQm9GzEnvLaws8env_laws!t&v;law_mem_inv!t,v7law_stk!t%v=!t%%ack_sep!w=wlaw_perm!u3{own_write!u3|ush!xC{po!w:w?law_frame_local!t1v>!t1,refl!u;~me_trans!u;~me_mono!u;~me_above!u;{client!}yz@!t0-!|x%!#T&?D!#U`,_in_rang!sYB:bv_modulu!xUm!#Q\-5keeps!#:u~4ge_K!u2i3Lib3Mem7!#9Go!#bP-ART!tym!#V}%stk!#iq64inclI!#I]?!#e%t9rt!}'%s!#?L13Nat3add!t@t6rt_sp!u@j3GzA<!z|-A9live_keepC!#gOX5wview!z]q2wa!swq3mrd!#[qC!#Df86!#Df$!#`|74Tru!#j::5False!#m'-!s_4!t?99!s_$_ind!sE87f_equ!#<gj!y~-;af_acc!#V`q3Mem5wr_a!#kbi1A6Shadow3acc!uzt=af!uv$!#9O%!#kC;sub!#3`tSTACK_WIN!t%t8SEGTOP_A!#3Kl4KitA=acc_zero_byte!#7J'9micromega;ZifyClasses7rew_if!#o9<6of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_leK!#>'wgz_fn06!tM>9is_nonneg!u_<>pow_po!sND:pow!sJ&!#;,;:comparison!#w0=7!sL%eI!vz5:ZM!w,,!s\$!vK$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#7B4!#hJ,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203!spE!sIF1K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#;83!sF31!t@A=!t@0C!y}<4find!{W<=mod!|q$bound!{1@1!wwI5!#4f<modulo!ty69SatDivModCZ_mod!~'&!s,&!td@3!|QF8!sJF5!sJF!z#F4!#>Pp8bytes!#>Sk!s}'@!s}'_ov_read!#9BA;!#:1%_rev!#F}Y=!t8&_!tI$!#C8+!$&p1firstn!sE;5skipn!#7d<add_0_r!#?v<div!#E>73and01!t#=div_pos!sG<Bdiv_lt_upper!|Z<!yB27!sIE!|[=3mul!sC<?!#~3$_!u,%w2!#@]q:keep_intro!t$r4kee!$'qm!#Rv$:munch!#^bm!t%,5!t%$!u#twmono!u#y!t%$!#Y|~@ge_!#p'&_sam!#M:i!$,/26v_srliK!$>lC1!#^hA!$3l%_obligation_1!w<m7ZBridgeBinr64!#_z+lit!t3u6zr!t#$!$5m?3Sem5alu64K!sN@5Instr5aluop07!$6iH4zext!x^y8alu!x`$!vUm8StepFast;sf_evt_step!v3Hinstr09K!v3Itree02!sSO1!#<SY:fetch_wo!#Zd=!#E3$2!t0Z8is_ecallI!vFM!$=>BDecodeC:d!s-$_any!xRv8sf_congTK!uoY>!$Hv&result!$6gj!{M35v_!#dJk3!$4#&F!#3}'!#5C&ad!#}wk!t4+D!t47!#3jM!vpz7alu!tXL!zo%:!#:Q{addi!#:-@9bv_!$HP%!#37Hsext!#r8Dextract!$S@?!#3|K6BvBase@le!#ID$_to_wor!zun3Mem3sxb!#F`;9add_assoc!tCqAsext!vL'!#`<%!vz?6b!}gn!yG39b_adds!#<Bk!#5g/<sf_load_goal!|'N6!sRHmsize01!u-v?sf_install!u6$!#:#@3Sem4core00K!sOJ1!}/I9bvmap_se!wcw7sf_ref!w^O5!sRG;branch_cond02!$H#;4negb!u}I6bv_eqb!#=H}1!#FND2w0!|0z!vN&pc!#FT}addi!xWN8!#CAZstore_ok!sfZ<write_to_mem!#8yQ=Z_to_!#8~&!#KgElow32!#9Fqle4!#A%r!$O8&_!vz'_at!$L`x!$FXl!$aF$7pad0_14!s}l!$JZ&x_pos!s|s6g_mod!$GSs4g_f!$OOtg_path!s}vsize!s}vwan!$l?s8g_direc!t#t7g_level!s~s:g_strateg!#Q4m!}w%7cell!#l2o!s~%5c!y#m!#5%'>!#4x$!#IN$4'!t+m!#<E'=sf!#6,%!#EPQ7!#EPM3!u/v@!#EP,!u7$!wAr7zhandl!s}s5z!y=q!z;%:!#;>%!z@v!#<C'boun!#PcnTac5dfact!u$rD!$Cl%!{=&c!#@s$!t2qA!#?Q3!x@s6!u-x!x<,!$U7m!u',8cell_up!#^qr4ztg!%%588!#{N$fl!#{zA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$7SDapp!sKB9and_morph!u1Ceq_iff!}0nMem:!$qc$_!#HTo3Tac?!}+&tx!#z1$K!t+p4ibnd0!$cq<!$W~$!sD76eq_sym!#4nqib!~Yp3Tac9!v_+!$#w5!$:U:!$6}D5Psatz06!sOK2!tLN1!$0|E6!vDq4zs!$$%n3Tac@!#5r'!$\M$!y^95proj1!sA=2!tcq:zsep!#@nr!$#c$6inside!w^sins!syq=!$+_$!#X>$h!v}sins!v}y;!$+e$!#<V$!$'h}9geI!t4%!#bQS!$5y<3eq!#l\<6eqb_eq!vOi!uK3:ge_gzw_inj!$6OD6!$82<eqb_neq!$@tH1!uBn8GzWalkAS>a!%-7%!yvs3Mem3zxb!sxqAz!#pz2!#OGM!#?'m!#mq/load8!#Wbo3!#R[2addr_ztobv!t/v6!t/$2!#S]M!#S1v:sf!#AP$MR!t+v7sf_btg!wfk!$>{&6gzw_wz!u#m4Exec8evt_done!%TS9x!%TSu8entry_st".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Local Ltac zs0 := zstep; zfix.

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

(** A C int compared through its 64-bit pattern (GzP.GzLibP's). *)
(* (rdnow, below in the section, re-reads a shadow byte after head stores.) *)
Lemma ge_mod64_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  v mod 18446744073709551616 = k mod 18446744073709551616 -> v = k.
Proof.
  intros v k Hv Hk E.
  pose proof (Z.div_mod v 18446744073709551616 ltac:(lia)) as Dv.
  pose proof (Z.div_mod k 18446744073709551616 ltac:(lia)) as Dk.
  pose proof (Z.mod_pos_bound v 18446744073709551616 ltac:(lia)) as Bv.
  pose proof (Z.mod_pos_bound k 18446744073709551616 ltac:(lia)) as Bk.
  set (qv := v / 18446744073709551616) in *. set (qk := k / 18446744073709551616) in *.
  set (rv := v mod 18446744073709551616) in *. set (rk := k mod 18446744073709551616) in *.
  clearbody qv qk rv rk. lia.
Qed.

(** gz_error's two runtime-call sites are allocation sites (free's return 0x88700, malloc's 0x88788). *)
Lemma ge_site_f : In 0x88a7c ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGz_errorA ()) [] "##]`p%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q!s%4g002ES15Q!s%34!s+'!sO-jS16O1O1O1S17!s,%8!s6%!s$'S19!s71O1Q13!sk'!t154!t:75Q17O1S1:O1S1;O1S1<O1S1=!t3,>!t33O1S1?O3g003OS1@Q12Q1?g003fS1A!s4$3!t>75Q19O1S1B!sr3CQ!s]3!u5/!sU4D!sU:4!u^4!sD/8O1S1E!sj'F!s{1!t',G!t'7!t`/!s2+!si$S1H!sl7IQ!v#<!s%+!s_8J!tM:5!uI4!sz/!w}$K!sl,L!t%5O1S1M!t'=!s2/LO1S1N!sg7O!uM:!sj5!ti+EO1S1P!ss5!s{,Q!w8@!s+%NO1S1R!sV%S!se1T!uK=!sP2U!u47!u7/RO!tk4V!wVF!|w2!wN&S1W!su3!s?'X!tWC!xY5!s>%:!sh'YO1S1Z!s2%[!t39\Q!}B?!s8+[O1S1]O1S1^!sj5_!tw:!sp+!sZ6`!}T@!s%%]!s]3O1S1a!t;=5!sh4Z!s\'b!sq7c!w#F!s_8d!ug@!wW5Y!sa,eO1S1f!sy5g!tZ=!s/%!sZ6h!{yFe!s]3O1S1i!s_@!u?25!t\1!s8+!#9l'j!s,%k!t-,l!tC5!s?%m!w8C!s/+!si<n!|y=!u5/!u;55Q!tx%!sm%o!t-9!sC%p!v>=!u%55Q!ss1S1q!sv3r!|s=5Q!sU5s!|&=!wh55Q1PO1S1t!sl1!sv/u!#4L?!vE2!sn+S1v!s,%w!st1x!v;@4Q!s]%!sZ1y!uH=!t+2z!vI:!s2/!u'/=O1S1{!t@3!sv,|!#35E!s>+!sn>}!sn'?!to=!sz+!#AA5!tU@!u\2!s5%<O1!s$=!vn=!uL2WO!u5$~!siF!tQ5~O1S20O1S2!tMF!tJ'!sRJ!sU+0O!t'L!s]-!t|3kO1S22O1O1S23!sp'S24O!t\L!t$$!sWF5!w0:5Q!tG'S25!s/'6!sqF5Q!sMB!t:25Q!t-%S27O1!s_F!sY%!sRC!uJ/!uY55Q!v{%!tF%!#K#1O!tL<!w}/!sl%!sa$S29!sdD5!u519O1S2:!sZE!vq+!sR2g004FQ12O1O3!s$AS2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3O3Q10Q11!uv$CQ1?O3Q!#My&Q2[!sE0D!sE3Z!sE0G!sE3Y!sE0I!sE3X!sE0J!sE3W!sE0M!sE3V!sE0O!sE3U!sE0Q!sE3T!sE0T!sE3S!sE0U!sE3R!sE0V!sE3Q!sE0X!sE3P!sE0\!sE3O!sE0_!sE3N!sE0`!sE3M!sE0a!sE3L!sE0c!sE3K!sE0d!sE3J!sE0g!sE3I!sE0h!sE3H!sE0i!sE3G!sE0m!sE3F!sE0n!sE3E!sE0p!sE3D!sE0r!sE3C!sE0s!sE3B!sE0u!sE3A!sE0x!sE3@!sE0y!sE3?!sE0z!sE3>!sE0|!sE3=!sE0}!sE3<O3g004f!sG'?!sG3;!sG$5!s6&O2!#5'B!s$G!t,+g005ZO3eo").
Qed.

Lemma ge_site_m : In 0x88ae4 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma ge_gzw_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  bv_unsigned (gzw v) = k mod 18446744073709551616 -> v = k.
Proof. intros v k Hv Hk E. rewrite gzw_wz, unsigned_lit_wrap in E. apply ge_mod64_inj; [exact Hv| exact Hk| exact E]. Qed.

Section GzErr.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGz_error = 0x889f8.
Hypothesis Hcpc_f : cpc_of CFree = 0x58868.
Hypothesis Hcpc_m : cpc_of CMalloc = 0x5886c.
Hypothesis Hcpc_s : cpc_of CStrlen = 0x47180.
Hypothesis Hcpc_p : cpc_of CSnprintf = 0x471c4.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_f : 80 + cstack_of CFree <= stack_of FGz_error.
Hypothesis Hstk_m : 80 + cstack_of CMalloc <= stack_of FGz_error.
Hypothesis Hstk_s : 80 + cstack_of CStrlen <= stack_of FGz_error.
Hypothesis Hstk_p : cstack_of CSnprintf <= stack_of FGz_error.
Hypothesis Hstk_rt : 80 + RT_STACK <= stack_of FGz_error.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws asegs addr env frame client.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr_e : mcost 1 <= cr_of FGz_error.
Hypothesis Hlv_e : (1 <= lv_of FGz_error)%nat.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hmalloc : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hstrlen : strlen_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hsnp : snprintf3_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
(** gz_error's own rodata literals are addressable ("%s%s%s", ": "; ART's ACC_LITS rows, by [af_acc_lits]). *)
Hypothesis LITS : ro_litA RT 0x21240 7 /\ ro_litA RT 0x21260 3.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).

(** The zero shadow byte of [a] in the state block, at the current memory after head stores since [m0]
    (PGzseekA's). *)
Local Ltac rdnow KART Hin a :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    lazymatch goal with MU : munch [(?L, ?H)] ?m0 mc, WM : wmono asegs ?m0 mc |- _ =>
      let HA := fresh "HA" in let Hac := fresh "Hac" in
      pose proof (art_live_store RT AF _ m0 mc _ GZ_STATE_SIZE L H KART Hin ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia)
                    MU WM) as HA;
      pose proof (af_acc_live RT AF _ mc _ _ HA Hin) as (_ & Hac);
      unfold GZ_STATE_SIZE in Hac; rd Hac mc a; clear HA Hac
    end
  end.

(** ** The model, cut where the machine code meets its callees (GzP.GzLibP's) *)

(** The old message: freed (unless the old error was Z_MEM_ERROR) and forgotten. *)
Definition ge_head (g : G) : M St G :=
  match g_msg g with
  | Some (p, _) =>
      gbind gops (if negb (g_err g =? Z_MEM_ERROR) then gfree gops (Some p) else gret gops tt)
        (fun _ => gret gops (set_msg None g))
  | None => gret gops g
  end.

(** The rest, once x.have is settled. *)
Definition ge_k2 (err : Z) (msg : option (list Z)) (g2 : G) : M St G :=
  let g3 := set_err err g2 in
  match msg with
  | None => gret gops g3
  | Some m =>
      if err =? Z_MEM_ERROR then gret gops g3
      else
        let path := snd (g_path g3) in
        gbind gops (gmalloc gops (zlen path + zlen m + 3)) (fun p =>
        match p with
        | None => gret gops (set_err Z_MEM_ERROR g3)
        | Some q => gret gops (set_msg (Some (q, path ++ [58; 32] ++ m)) g3)
        end)
  end.

Definition ge_k (err : Z) (msg : option (list Z)) (g1 : G) : M St G := ge_k2 err msg g1.

Lemma gz_error_split : forall g err msg, gz_error gops g err msg = gbind gops (ge_head g) (ge_k err msg).
Proof using. reflexivity. Qed.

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

(** ** Inside gz_error's frame *)

(** The kept regions: the z_stream and the caller's [Orest]. *)
Definition ge_K (A : Z) (Orest : list (ptr * Z)) : list (Z * Z) :=
  (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest.

Local Notation FRC junk s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 junk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The head with x.have [hv], the error [e] and the message pointer [w]. *)
Definition ge_hd (g : G) (hv e w : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) :
    list cell :=
  gz_head hv nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
          (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e w (pad0_14 g pad0) pad1.

(** gz_error's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world
    (at the entry: [c], [s], [m], [Σ0]) framed below gz_error's frame, the kept regions unchanged, the runtime's
    invariant, and the live set's bookkeeping since the entry ([O0]). *)
Definition geI (A : Z) (Orest : list (ptr * Z)) (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT)
    (O0 O : list (ptr * Z)) (Σ : rts RT) (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -80)) tp lo /\ frame c s st m m1 sp [] /\ keeps asegs (ge_K A Orest) m m1
  /\ mem_inv asegs m1 /\ ART RT Σ m1 /\ stk asegs m1 lo (bv_unsigned sp + -80)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O.

Lemma disj_K_head : forall A Orest, Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  disj_all [(A, A + 136)] (ge_K A Orest).
Proof using Hlv_e lv_of.
  intros A Orest H. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma ge_K_sub : forall A Orest O, In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  forall x, ~ outside (ge_K A Orest) x -> ~ outside (fp_of addr O) x.
Proof using Hlv_e lv_of.
  intros A Orest O Hin Hinc. apply not_outside_sub. unfold ge_K. apply Forall_cons.
  - exists (A, A + 248). split; [exact Hin| cbn; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
  - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
    unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). apply in_map_iff. exists pn. split; [reflexivity| apply Hinc; exact Hpn].
Qed.

Lemma ge_sp80 : forall (sp : word), 80 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80.
Proof using Hlv_e lv_of.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** At the frame push. *)
Lemma geI_init : forall A Orest sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo -> In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> ART RT Σ m1 ->
  stk asegs m1 lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] Hin Hinc MU WM Hmi HART Hst Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -80)) tp lo Henv ltac:(rewrite ge_sp80 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact Hfr1|].
  split.
  { apply (disj_all_keeps asegs _ _ m m1 MU WM). unfold disj_all, ge_K. rewrite Forall_forall in Hss.
    apply Forall_cons.
    - pose proof (Hss _ Hin) as H. cbn [fst snd disjoint_from] in H |- *.
      unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
    - apply Forall_forall. intros [x y] Hxy.
      assert (Hxy' : In (x, y) (fp_of addr O)).
      { unfold fp_of in *. apply in_map_iff in Hxy. destruct Hxy as (pn & E & Hpn). apply in_map_iff. exists pn.
        split; [exact E| apply Hinc; exact Hpn]. }
      pose proof (Hss _ Hxy') as H. cbn [fst snd disjoint_from] in H |- *. split; [lia| exact I]. }
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity| apply live_keep_refl].
Qed.

(** After stores into the state block's 128-byte head. *)
Lemma geI_write : forall A Orest sp tp lo c s m Σ0 O0 O Σ st m1 m2,
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 -> In (A, A + 248) (fp_of addr O) -> In (A, 248) (rt_live RT Σ) ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  munch [(A, A + 136)] m1 m2 -> wmono asegs m1 m2 -> mem_inv asegs m2 -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m2.
Proof using Hlv_e lv_of AF Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O Σ st m1 m2 (He & Hf & Hk & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp
         & Hlk) Hin HinL HE3 HsA MU WM Hmi Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  assert (MUw : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -80))) :: fp_of addr O) m1 m2).
  { eapply munch_weaken; [| exact MU]. intros x [_ Hx]. pose proof (outside_mem _ _ _ x Hin Hx) as H.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c st m1 m2 O _ tp lo He MUw WM Hmi) as [He' Hf'].
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ [] [] Hf' ltac:(rewrite ge_sp80 by lia; lia)
                                               (fun x H => H)))|].
  split; [eapply keeps_trans; [exact Hk|]; eapply disj_all_keeps; [exact MU| exact WM| exact (disj_K_head A Orest HE3)]|].
  split; [exact Hmi|].
  split; [exact (art_live_store RT AF Σ m1 m2 A 248 A (A + 136) HART HinL ltac:(lia) ltac:(lia) MU WM)|].
  split.
  { eapply (stk_transport_disjoint asegs); [exact Hst| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
  split; [exact Hl|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [exact Efr|]. split; [exact Esp| exact Hlk].
Qed.

(** After a callee's return at gz_error's frame. *)
Lemma geI_call : forall A Orest sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 Kc,
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -80)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -80)) [] -> keeps asegs Kc m1 m2 ->
  (forall x, ~ outside (ge_K A Orest) x -> ~ outside Kc x) ->
  ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -80) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Kc
         (He & Hf & Hk & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' Hk' Hs HART' Hmi' Hst' Efr' Esp' Hlk' Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ [] [] Hf' ltac:(rewrite ge_sp80 by lia; lia)
                                               (fun x H => H)))|].
  split; [eapply keeps_trans; [exact Hk|]; eapply keeps_sub; [exact Hk'| exact Hs]|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk').
Qed.

(** At free's entry (0x5878c, called from 0x886fc): the old message [p] in a0; the state block in s3, err in s6. *)
Definition ge_atF (g : G) (p : ptr) (err : Z) (w2 : word) (A : Z) (Orest : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m : mem) (Σ : rts RT) (O0 : list (ptr * Z)) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (a3 a4 : word),
    ms = entry_st (wz 0x88a7c) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 w2 (wz (A + 120)) (wz (addr p)) (gzw err)
           (wz (addr p)) a3 a4 a5 a6 a7 (wz (A + 128)) (wz A) (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880))
           (gzw err) s7o s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x58868 m1
    /\ geI A Orest sp tp lo c s m Σ O0 O0 Σ s m1
    /\ rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells asegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0
                            pad1).

(** At 0x88714 (the old message gone: there was none, or it is freed and its pointer cleared), at runtime state
    [Σ] since the entry's [Σ0], what the gz layer owns being the state block and [Orest]. *)
Definition ge_at14 (g : G) (err : Z) (w2 : word) (A : Z) (Orest : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 : list (ptr * Z)) (Σ : rts RT) (st : St)
    (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte)
                   (ra' t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 w2 (wz (A + 120)) (wz A) (gzw err) a2 a3 a4 a5 a6 a7
               (wz (A + 128)) s3 (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) s6 s7o s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz 0x88a90) fc None m1 (seg_rom asegs)
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1
    /\ rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
    /\ rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells asegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst pad0 pad1).

(** From the entry with no old message: to 0x88714. *)
Lemma geA_w0n : forall (g : G) (err : Z) (A : Z) (Orest : list (ptr * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  env_A Σ c s m ((g_self g, GZ_STATE_SIZE) :: Orest) sp tp lo ->
  rw_cells asegs m A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGz_error -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc ->
  evt asegs (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: Orest) Σ s nxt inp outp start
               skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw err) w2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x889f8 m).
Proof using Hlv_e lv_of AF Hlaws client Hstk_rt.
  intros g err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 w2 EA HA0 HA1 Henv Hhead Hlo HART Hcall Hfc.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold entry_st.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB asegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv asegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hhead1 : rw_cells asegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst
                                         pad0 pad1)).
  { eapply (rw_cells_transport asegs _ m m1); [exact Khead| exact MU| exact WM|].
    cbn [cells_size csize Nat.add Z.of_nat disjoint_from ge_hd gz_head]. split; [lia| exact I]. }
  pose proof (geI_init A Orest sp tp lo c s m Σ _ m1 Kenv ltac:(left; rewrite EA; reflexivity)
                (fun x H => or_intror H) MU WM Hmi1 HART1 Hst ltac:(lia)) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 128). hb (A + 128).
  unfold ge_hd, gz_head in Hhead1.
  (* s0 := msg; the shadow base; the message field's check passes; the message field (none) *)
  do 9 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. first [if_lit | br K2].
  apply evt_done. unfold ge_at14. do 20 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact HI|]. split; [lia|]. split; [lia|].
  split; [exact FR| exact Hhead1].
Qed.

(** From the entry with an old message [p] (its error not Z_MEM_ERROR): to free's entry. *)
Lemma geA_w0s : forall (g : G) (p : ptr) (n err : Z) (A : Z) (Orest : list (ptr * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 -> - 2 ^ 31 <= g_err g < 2 ^ 31 -> g_err g <> Z_MEM_ERROR ->
  env_A Σ c s m ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) sp tp lo ->
  rw_cells asegs m A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0 pad1) ->
  0 < addr p < 2 ^ 63 -> lo <= bv_unsigned sp - stack_of FGz_error -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt asegs (ge_atF g p err w2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) nxt inp outp
               start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4
               t5 t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw err) w2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x889f8 m).
Proof using Hlv_e lv_of AF Hlaws client Hstk_rt.
  intros g p n err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 w2 EA HA0 HA1 Herr0 Hge Henv Hhead Hp0' Hlo HART
         Hcall.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold entry_st.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB asegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv asegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hhead1 : rw_cells asegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past
                                         rst pad0 pad1)).
  { eapply (rw_cells_transport asegs _ m m1); [exact Khead| exact MU| exact WM|].
    cbn [cells_size csize Nat.add Z.of_nat disjoint_from ge_hd gz_head]. split; [lia| exact I]. }
  pose proof (geI_init A Orest sp tp lo c s m Σ _ m1 Kenv ltac:(left; rewrite EA; reflexivity)
                (fun x H => or_intror (or_intror H)) MU WM Hmi1 HART1 Hst ltac:(lia)) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 128). hb (A + 128). rd Hacc m1 (A + 120). hb (A + 120).
  unfold ge_hd, gz_head in Hhead1.
  (* s0 := msg; the shadow base; the message field's check passes; the message field (the old message) *)
  do 9 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. br K2.
  (* err's check passes; err (not Z_MEM_ERROR) *)
  zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia. zstep. zstep. brf K4.
  { exfalso. apply Hge. apply (ge_mod64_inj (g_err g) Z_MEM_ERROR Herr0); [unfold Z_MEM_ERROR; lia| exact K4]. }
  (* s3 := the state block; a0 := the old message; s6 := err; jal free *)
  zstep. zstep. zstep. zstep.
  apply evt_done. unfold ge_atF. do 4 eexists. split; [reflexivity|].
  split; [exact HI|]. split; [exact FR| exact Hhead1].
Qed.

(** From free's return (0x88700): err and the state block back in a1 / a0; the message field's check passes; the
    field cleared; to 0x88714. *)
Lemma geA_wafree : forall (g : G) (p : ptr) (n err : Z) (A : Z) (Orest : list (ptr * Z)) (w2 : word)
    (sp gp tp : word) (lo : Z) (c : Cl) (s s' : St) (m m1 : mem) (Σ0 Σ1 : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 junk : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest)
    ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) Σ0 s m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells asegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ1 = rt_frames RT Σ0 -> rt_credit RT Σ0 - 0 <= rt_credit RT Σ1 -> rt_sp0 RT Σ1 = rt_sp0 RT Σ0 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + 0)%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σ1) ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest)
    ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post asegs (env_A Σ1) frame (wz 0x88a7c) (wz (bv_unsigned sp + -80)) gp tp w2 (wz (A + 120)) (wz (A + 128)) (wz A)
    (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) (gzw err) s7o s8 s9 s10 s11 c s m1 lo []
    (fp_of addr ([(g_self g, GZ_STATE_SIZE)] ++ Orest)) (fun _ => [(g_self g, GZ_STATE_SIZE)] ++ Orest)
    (fun _ _ _ _ => True) tt s' ms ->
  rt_after_f RT Σ1 (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt asegs (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) Σ1 s' nxt inp
               outp start skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11) ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g p n err A Orest w2 sp gp tp lo c s s' m m1 Σ0 Σ1 nxt inp outp start skip how eof past rst pad0 pad1 junk
         rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo HI FR Hhead Efr Ecr Esp Hlen Hlk
         Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp80 in Hstk2.
  change (ART RT Σ1 m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  replace (ret_pc (wz 0x88a7c)) with (wz 0x88a7c) by (apply bv_eq; vm_compute; reflexivity).
  cbn [app] in Henv2, Hkp2.
  pose proof Henv2 as [_ [_ [Hlive2 _]]].
  pose proof (geI_call A Orest sp tp lo c s m Σ0 _ _ _ Σ0 Σ1 s s' m1 m2 _ HI Henv2 Hfr2 Hkp2
                (ge_K_sub A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) ltac:(left; rewrite EA; reflexivity)
                   (fun x H => or_intror H))
                HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as HI2.
  (* the frame and the head across free *)
  assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { apply (rw_cells_agree asegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
      [exact Hfr2| rewrite Esp80; lia| exact I]. }
  assert (Hhead2 : rw_cells asegs m2 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past
                                         rst pad0 pad1)).
  { apply (rw_cells_agree asegs m1 m2 A _ Hhead).
    replace (Z.of_nat (cells_size (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst
                                     pad0 pad1))) with 136
      by (cbn [cells_size csize ge_hd gz_head Nat.add]; reflexivity).
    eapply keeps_agree_iv; [exact Hkp2| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  clear FR Hhead Hfr2 Hkp2 Henv2.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ1)) by (rewrite EA; inversion Hlive2; assumption).
  pose proof (af_acc_live RT AF Σ1 m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ1 m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (A + 128). hb (A + 128).
  unfold ge_hd, gz_head in Hhead2.
  pose proof (keep_intro _ HI2) as KI2. clear HI2.
  pose proof (munch_refl [(A, A + 136)] m2) as MUh. pose proof (wmono_refl asegs m2) as WMh.
  (* a1 := err; a0 := the state block; the message field's check passes; msg := NULL *)
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zs0.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m3 end.
  lazymatch goal with Hm : mem_inv asegs m3, MU : munch _ m2 m3, WM : wmono asegs m2 m3 |- _ =>
    rename MU into MUh3; rename WM into WMh3; rename Hm into Hmi3
  end.
  unfold keep in KI2.
  pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ1 s' m2 m3 KI2 ltac:(left; rewrite EA; reflexivity) Hin HE3 HsA
                MUh3 WMh3 Hmi3 Hlo) as HI3.
  assert (FR3 : rw_cells asegs m3 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { first [ exact FR2
          | eapply (rw_cells_transport asegs _ m2 m3); [exact FR2| exact MUh3| exact WMh3|];
            cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]. }
  apply evt_done. unfold ge_at14. do 20 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI3|]. split; [lia|]. split; [lia|].
  split; [exact FR3|]. unfold ge_hd. exact Hhead2.
Qed.

(** ** gz_error's post *)

(** The result relation (the statement's, with the state block at [A]). *)
Definition ge_R (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : G -> St -> mem -> word -> Prop :=
  fun g' _ m' _ =>
    err_result g err g' /\ msg_ok g' /\ (msg = None -> g_msg g' = None)
    /\ rw_cells asegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
    /\ forall p bs, g_msg g' = Some (p, bs) ->
         u8arr asegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
         /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                   ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest).

Definition ge_post (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (r : G) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post asegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo []
               (ge_K A Orest) (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
               (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

Lemma ge_er_k : forall (g : G) err hv e' mg, (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  err_result g err (set_msg mg (set_err e' (set_have hv (set_msg None g)))).
Proof using. intros g err hv e' mg Hh He. exists hv, e', mg. split; [reflexivity| split; [exact He| exact Hh]]. Qed.

Lemma ge_set_have_same : forall g : G, set_msg None g = set_have (x_have (g_x g)) (set_msg None g).
Proof using. intros g. destruct g as [self x]. destruct x. reflexivity. Qed.

(** The result relation for a handle left with no message. *)
Lemma ge_R_nomsg : forall (g : G) err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0,
  (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  rw_cells asegs m' A (ge_hd g hv e' 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 (set_err e' (set_have hv (set_msg None g)))
    st m' a0.
Proof using.
  intros g err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0 Hh He Hc.
  split; [exact (ge_er_k g err hv e' None Hh He)|].
  split; [intros _; reflexivity|]. split; [intros _; reflexivity|].
  split; [exact Hc|].
  intros p bs E. discriminate E.
Qed.

(** The epilogue at 0x8881c: the saved registers back, the frame popped, the return. *)
Lemma geA_exit : forall (g g' : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest O0 : list (ptr * Z))
    (Σ0 Σ : rts RT) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 junk : list byte)
    (rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest) Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 g' st m1 a0 ->
  frm0 fc -> lo + 80 <= bv_unsigned sp ->
  evt asegs (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ rao sp gp tp s0o s1o s2o s3o
               s4o s5o s6o s7o s8 s9 s10 s11 c s m lo g' st)
    (MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x88b78) fc None m1 (seg_rom asegs)).
Proof using Hlv_e lv_of Hlaws client.
  intros g g' err msg A Orest O0 Σ0 Σ nxt inp outp start skip how eof past rst pad0 pad1 junk rao sp gp tp s0o s1o s2o
         s3o s4o s5o s6o s7o s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7
         t3 t4 t5 t6 F fc Henv0 Htp (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _)
         FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 11 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs80; lia| rewrite Hs80; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [exact Hk1| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge asegs m1 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** The handle after the head's two stores: x.have cleared for a fatal error, the error stored. *)
Definition ge_g2 (err : Z) (g : G) : G :=
  set_err err (set_msg None g).

(** From 0x88714 with no new message to write (msg = NULL, or Z_MEM_ERROR): x.have cleared for a fatal error, the
    error stored (each behind its shadow check), the epilogue. *)
Lemma geA_t14x : forall (g : G) (err : Z) (msg : option (list Z)) (w2 : word) (A : Z) (Orest O0 : list (ptr * Z))
    (sp gp tp : word) (lo : Z) (c : Cl) (s st : St) (m : mem) (Σ0 Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp -> env c s m O0 sp tp lo -> tp = wz TP_A ->
  (msg = None /\ w2 = wz 0) \/ err = Z_MEM_ERROR ->
  ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 rao s0o s1o
    s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms ->
  evt asegs (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ rao sp gp tp s0o s1o s2o s3o
               s4o s5o s6o s7o s8 s9 s10 s11 c s m lo (ge_g2 err g) st) ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g err msg w2 A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof past rst pad0 pad1 rao s0o
         s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms Herr EA HA0 HA1 HE3 HsA Hlo Henv0 Htp Hex
         (m1 & junk & ra' & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & s6 & t3 & t4 & t5 & t6 & F & fc & -> &
          Hfc & HI & Hcr & Hlen & FR & Hhead).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  pose proof HI as (_ & _ & _ & Hmi1 & HART1 & _ & Hlive1 & _).
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive1; assumption).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 120). hb (A + 120). rd Hacc m1 A. hb A.
  unfold ge_hd, gz_head in Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (munch_refl [(A, A + 136)] m1) as MUh. pose proof (wmono_refl asegs m1) as WMh.
  (* 1.4: no x.have store; straight to the shadow check of err *)
  pose (hv0 := x_have (g_x g)).
  assert (Eg2 : ge_g2 err g = set_err err (set_have hv0 (set_msg None g)))
    by (unfold ge_g2, hv0; rewrite <- ge_set_have_same; reflexivity).
  assert (Hhv : hv0 = 0 \/ hv0 = x_have (g_x g)) by (right; reflexivity).
  (* the three ways at 0x88734: err's check passes; li a2,-4; err := err; Z_MEM_ERROR?  msg NULL? *)
  all: zstep; zstep; zstep; zstep; first [if_lit | br K6].
  all: zstep; zs0.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
         lazymatch goal with Hm : mem_inv asegs mm, MU : munch [(_, _)] ?mA mm, WM : wmono asegs ?mA mm |- _ =>
           rename MU into MUh2; rename WM into WMh2; rename Hm into Hmi2; rename mm into m2
         end
       end.
  all: unfold keep in KI, Kenv0.
  all: pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ st m1 m2 KI ltac:(left; rewrite EA; reflexivity) Hin HE3
                     HsA MUh2 WMh2 Hmi2 Hlo) as HI2.
  all: assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao))
         by (first [ exact FR
                   | eapply (rw_cells_transport asegs _ m1 m2); [exact FR| exact MUh2| exact WMh2|];
                     cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]).
  all: zstep; brf K3.
  all: try (zstep; brf K4).
  (* every way left ends at the epilogue, or is impossible *)
  all: lazymatch goal with
       | |- evt _ _ (MS _ _ (wz 559992) _ _ _ _) => idtac
       | _ => exfalso
       end.
  (* on to gz_error's message: neither Z_MEM_ERROR nor msg = NULL, against the premise *)
  all: lazymatch goal with
       | |- False =>
           destruct Hex as [[_ Ew2] | Em];
           [ subst w2; apply K4; first [reflexivity | vm_compute; reflexivity]
           | rewrite Em in K3; apply K3; first [reflexivity | vm_compute; reflexivity] ]
       | _ => idtac
       end.
  (* the epilogue *)
  all: rewrite gzw_wz in Hhead.
  all: rewrite Eg2.
  all: eapply (geA_exit g (set_err err (set_have hv0 (set_msg None g))) err msg A Orest O0 Σ0 Σ);
         [ exact Kenv0 | exact Htp | exact HI2 | exact FR2 | | exact Hfc | exact Hlo ].
  all: apply ge_R_nomsg; [exact Hhv | left; reflexivity | unfold ge_hd; exact Hhead].
Qed.

(** At the first strlen's entry (0x470a4, called from 0x8876c): the path in a0; x.have [hv] and the error stored. *)
Definition ge_atS1 (g : G) (hv err M : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = entry_st (wz 0x88acc) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz M) (wz (A + 120))
           (wz (addr (fst (g_path g)))) (gzw err) a2 a3 a4 a5 a6 a7 (wz (A + 128)) (wz (A + 32)) (wz 2147450880)
           (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880)) (wz ((A + 32) ≫ 3 + 2147450880))
           s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x47180 m1
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1
    /\ rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
    /\ rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells asegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1).

(** From 0x88714 with a message to write (not Z_MEM_ERROR, msg at [M]): x.have cleared for a fatal error, the error
    stored, the path's field read behind its check; to the first strlen. *)
Lemma geA_t14s : forall (g : G) (err M : Z) (A : Z) (Orest O0 : list (ptr * Z))
    (sp gp tp : word) (lo : Z) (c : Cl) (s st : St) (m : mem) (Σ0 Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  - 2 ^ 31 <= err < 2 ^ 31 -> err <> Z_MEM_ERROR -> 0 < M < 2 ^ 64 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp ->
  ge_at14 g err (wz M) A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 rao s0o
    s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms ->
  evt asegs (fun ms' => exists hv, (hv = 0 \/ hv = x_have (g_x g))
                         /\ ge_g2 err g = set_err err (set_have hv (set_msg None g))
                         /\ ge_atS1 g hv err M A Orest O0 sp gp tp lo c s m Σ0 Σ st nxt inp outp start skip how eof past
                              rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms') ms.
Proof using Hlv_e lv_of AF Hlaws client.
  ltac2:(KReplay.run1z (kr_t_PGz_errorA ()) [] "#?J|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g0075p,3ptrp,2DSp,2ISO3S10g000dS11Q!s%$g008LS12g008lS13!sY%Q11O2S14O1S15Q15g009LS16g009oS17g001`S18Q!s%1g002jS19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@Q!s%&1p,2Clp,2St!s'$Q1@g00:MS1AQ16Q17Q!sk%BO1S1CO1S1DpB1000S1Eg00:oS1Fp,2RTO1Q!s0-!s%>2Q!sn%GQ1GQ!tW,!s%?g00<DS1Hg00=KS1Ig00=fS1Jg00>Bg00>_S1Kg001BS1L!v'$!u{&MQ1Lg002ES1NQ!s%,!sD&OO1S1PO1S1QO1S1RO2S1SO1S1TfWO2g00?<S1UfWQ1SO2!s7%XS1Vg000JS1WQ11fXg00@1S1XO3O1Q1IQ1Ug00AMS1YfXO2Q1UfXQ1KQ!tX$Q!wG%ZO2S1[O2O2Q!sk&p,4addrg00AkS1\!yO3f[O4O1O3Q1UQ1YfY!s~$g00CBS1]fZQ!uj&!s%%Q!uR%^!s,%_O2!tM-N!sE$S1`O1S1aO2S1b!uM$C_S1cQ13!wi%O2S1dQ1dg00D@S1eQ1JQ1]f\Q1_O2S1fg00DZS1g!sT%f0O3O2Q!wS$E7S1h!s=,f\O2O2i202ivpB0120g00ETS1i!uX'!um$fZO3O3Q!t7&ffV!su'FiS1jQ1?fYO2!sr%!tY&W!ui18!uP$!xd,kO1S1lO1S1m!s7%nO1S1oO2Q!su%Z!x<&GSfaf`g00I7S1pQ1?f_O2f^f]f[fZfYfXfWfVfTfSf\fRfUfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9OYg00I]S1qQ1E!s%$qQ!{^&q!{C'!s/~!s/Pg00J7!~N$!v]$rQ1@O2S1sQ1s!sM$!~j%=O1S1tO1S1uQ1u!{W$WQ1HfNg00JcS1vg00L7S1wfAQ!vq$Q1]!w<&p!w:$MKS1xQ!wX%yO2S1zO2fofn!vY%!sZ%ftO2!sd+fs!x[1P!xA%{!s,%|!y+%!s\$s!t/%iS1}fuO1!wM,f8!st6!}A$~O1S20O2S21O2f7!sM'!ys2!s%DN!s%@`O1!s$%S22!s1'!s5%3!s5/!s$7S24O2S25!u6+g00OBS26Q21!~0'!{[%27O2Q24O2O2f6fSfR!zl&5f4f3f2OOf1!uT:N!s/1N!s;1!s2%;O1S28!tb'9!s/':!s,%!sD$<!s2%=O1S2>!u8+2S2?f0g00ObS2@Q1@O1S2AfCg00PDS2Bg00QbS2CO1O7O3Q1Ig00S9S2Df0O1!s5%TKS2Efsfrfpfnfmflfkfifhfqg003fS2FQ14g00UkS2G!#<-'Q!#6D5vO4g00VKS2HO4frO3fgfjfCO>!{,$Jg00WiS2Ip,2RTfhO2Q!s2'g!y{%Ig00YDS2Jg00Y^S2K!#5z$Z>S2L!sO/!s?$Q!s:'hO2!se,[WS2MQ2CfCQ1zQ2Fg00\oS2Ng00^FS2Og00_]S2PQ!s%7g00`<S2!#8/$2RO1S2SO1S2T!yD,UfBO2S2VQ2FQ!s|$`[S2WfSO1!s8%Q2WfT!s3/U!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/[O1g004FS2XQ2NO1O3!s$64Q!uy&fsg00b2S2Yfvg00cTS2Zg00dkS2[!x'7!t'$f?S2!xI8Q1Yfffefdfcfbfaf`f_f^f]f\O?O!{}$!s$'i212fcpB0121O2i221F!s3$!sA$32t6!s4$3O2i242t5!s4$4O2i252t4!s4$5O2i262t3!s4$6O2i272s!s^%7O2i282s!sB%8O2i292a7!s4$9O2i2:2a!sP%:O2i2;2a!t0%;O2i2<2a!t0%<O2i2=2a!sl%=O2i2>2a2!s4$>O2i2?2t!s4%?O2i2@2t1!s4$@O2i2A2t0!s4$AO2i2B3ra'!s5$BO2i2C4junk!s6$CO2i2D2m!sa%Dg00gUS2]Q2CQ1HQ1q!#C7&IQ1e!#@8%0Q1YO3S2^!s6+2ZQ!wt6e!#@?$!{]$!sQ$0g00hhS2_fdfeO2g00jJS2`!s_4dg00kbS2a!s@40g00m;S2b!s@3Q2@Q!#G`+2Q11O1O2O1S2cfeO5!s$$3g00nSS2dfef0!y95f[fZ!#>+%YfUfT!#6>,!#>+D1OZ!ym%E2h!#@u$EO2i2F3ms!w>%Ff;O3f0!#>>~!#>>eQ!#>%+!#=q0PQ1vQ!#=g6rO2Q1yO2S2eO2fqfp!#=Z/vO2S2f!#<g+uQ!#=C/uO2Q1}fw!#=>:uQ!#=-$gO2f7Q!#;H,Q26Q2gQ!#;60!wz,!#;6-2?f0Q2AfCQ2BQ!#9Z,Q!#9U'Q2EfuftfrfpfofnfmfkfjfsQ2FQ14Q!#9FAxO4Q2HO4ftO3fifl!#9A+!#90'jO2S2h!s5+i!#8X%Q2J!#8t1i!#905jO2O2S2i!sY&!#9-%2e!#6n&V!#7m}!s3,\!s3/]O1Q!#8&HuQ2Yfx!~}:xO4O1Q2!vq91Yfhfg!#7r4!#7n2!|j$1!s-&!s6'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=O!#6s'!s-$?!s-&@!s-&A!s-&B!s-&CO2!|Q$!~C~!~CxQ!~C;s!~C+jO2frfq!~C0w!#Hw-v!~@'2fQ1}fx!~9;v!~9&k!~98k!~92V!~;+!~97D!~9@vfufsfq!~;&lfkft!~9Iy!~9'uO3fjfmfD!~94kO2Q2h!~,,i!}t2kO!#C~&!{z&DQ2j!}q6!}d~!}d$!s3'^!}qJDfvQ2Yfy!}q:yO4O1S2l!}t7y!}t%i!}v7!}t~!}tnQ!#A5:!#A$Ci!#A$3Q2_fhfiO2Q!#@v5hQ!#@q6Q!#@l6cfi!#@T&Q2dfif0!#5v8!#@U%]!#W_'!#@WJ!#@O%!ux$E!s-&Ff?!#@B$!#4t~!#4tsS!#4t:u!#4t'mO2ftfs!#4t/!s?$n!#4O+x!#@90x!#@9$z!#4~:x!#4~%o!#4~7o!#4~1!wb,!#4~6F!#4~?xfwfufsfrfq!#Rk%v!#4~H{!#4~&wO3flfofF!#4~3mO2S2p!s5+lO!#@9:!s@%!s:1mO2O2S2q!#5F-FQ2m!#5F5!#5+u!s3'_!s3/`!#5FIFfxQ2Yf{!~6:{!#@9:{!#5C$kfj!#5G4!#5C~!#5Cf!}x~!}xK!~2LT!~2;v!~2+rO2fuft!~20z!#@$-y!#@$'nQ1}f{!~$;y!~$&s!~$8s!~$2!#6f+!~$7G!~$@yfxfvft!~&&ofnfw!~$I|!~$'xO3fmfpfG!~$4nO2Q2p!}t,q!}c2nO!#@$1GQ2r!|G'OQ2UfCO2!}Z~!}Z2!s3'a!}gJGfyQ2Yf|!}g:|!}g;|!}g%l!}i7!}g~!}gf!#?|\m!#?|7lfm!#?|8l!#?|Nm!#?|-mf0!vx9!#@&%a!#Y]'!#@+J!#?|8C!#?|$!#4g~!#4gjV!#4g:x!#4g'tO2fwfv!#4g/|O2S2u!#4B+{!#?s0{!#?s$}!#4q:{!#4q%v!#4q7v!#4q1!wW,!#4q6I!#4q?{fzfxfvfuft!#M{%y!#4qH~!#4q&zO3fofrfI!#4q3pO2S2w!s5+oO!#?s:!s@%!s:1pO2O2S2x!#59-IQ2t!#59/E!#59-!#4wu!s3'b!s3/c!#59IIf{Q2Yf~!~4:~!#59:~!#59$!#p4&!}C0!#59~!#59^!}w~!}wK!~$CW!~$&B!~$3y!~$+yO2fxfw!~$0}!#?i-|!#?i'uQ1}f~!}v;|!}v&z!}v8z!}v2!#6Q+!}v7J!}v@|f{fyfw!}x&rfqfz!}vHp+01@!}y'{O3fpfsfJ!}y4qO2Q2w!}m,x!}\2qO!#?l1JQ2y!}Y0F!}Y/!}L~!}L$!s3'd!}YJJf|Q2Y!v&$!}\9!vE&!}_8!va'1Y!#hD%!}d2!}b~!}b^!#?m\q!#?m7p!y:%!#?m4p!#?mNq!#?m-qf0!#l8'!vr1!#?s$e!#rT3!#?uB!#?m8G!#?m~!#?mP!#4b9Y!#4b%D!#4b2{!#4b'{O2fzfy!#4b-!zW%2S2|!#4@+~!#?g0~O2Q1}p+01A!#4r:~!#4r%}!#4r7}!#4r1!wR,!#4r6L!#4r?~f}f{fyfxfw!#Me%|!#4rKB!#4r&}O3frfufL!#4r3sO2S2~!s5+rO!#?m:!s@%!s:1sO2O2S30!#5:-LQ2{!#5:/H!#5:-!#4xu!s3'e!s3/f!#5:ILf~!#5:%B!#5:<BO4O1S3!#5=:B!#5=$q!}M7!#5=~!#5=V!~+~!~+bZ!~+&E!~+3|!~+'32O2f{fzfA!~+1A!#?k,!#:L$!#?n&|!}}&B!}}:!#:z%0O2S33!~$733!~$2!#6V+!~$7M!~$?!t;$f~f|fz!~,&uftf}!~'LC!~''~O3fsfvfM!~'4tO2Q2~!}w+30!}f2tO!#?w1MQ32!}c0I!}c/!}V~!}V$!s3'g!}cJM!wv&!}f$C!}f=C!#?z=C!}c%r!}e7!}c~!}cV!#?r\u!#?r7tfu!#?r8t!#?rNu!#?r-uf0!#`o'!vl1!#?x$i!$9c6!#?z?!#?r8K!#?r~!#?rG!#4c9\!#4c%G!#4c2~!#4c'4O2f}f|fC!#4c0CO2S35!#48/B!#?l/!#4f$!#?o&D!#4p=B!#4p%6!#4p76!#4p1!wP,!#4p6O!#4pBBp+01Af~f|f{fz!#Mt$!}M&!#4vIE!#4v%!so$O3fufxfO!#4y3vO2S37!s5+uO!#?~:!s@%!s:1vO2O2S38!#5A-OQ34!#5A/K!#5A-!#5#u!s3'h!s3/i!#5AIO!xG&Y!vP$!#5A<E!#5A=E!#5A$!}W8!#5A~!#5AN!~0~!~0Y]!~0&H!~02!{J$!~3+9O2f~f}fDf@!~3/D!#?p1C!~0'35!}~&E!}~>C!}~&:!}~8:!}~2!#6R+!}~7P!}~CC!~'+@f}!~'&xfw!}K$!~%LF!~%-BO3fvfyfP!~%4wO2Q37!#?|+8!}d2wO!#?|1PQ39!}a0L!}a/!}T~!}T$!s3'j!}aJP!x&&!}a$F!}a=F!#Jd$;!}d:F!}d%u!}f7!}d~!}dN!#?wGl!#?^3xfy!#?^8x!#?^Ny!#?^-yf0!#Rn%!vM3!#?d$m!$6_8!#?f=!#?^8O!#?^~!#?^>!#4K9_!#4K%J!#4K5B!#4K'<O2!}}$!~;%FfB!#4Q-FO2S3=!#3~/E!#?^3E!#?^'G!#4^=E!#4^%>!#4^7>!#4^1!wN,!#4^6R!#4^B!s'$Dp!#4c+~f}!#Ma$!}5&!#4aIH!#4a,DO3fxf{fR!#4a3!vf$?!s5+xO!#?d:!s@%!s:1yO2O2S3@!#5%-RQ3<!#5%/N!#5%-!#4gu!s3'k!s3/l!#5%IR!xM&Y!vP$!#5%<H!#?d=H!#4~$!}[7m!#4~~!#4~F!~-~!~-P`!~-&K!~-6C!~-+A!~-%!#HH%GfCf?!}a,G!#?Y1F!#?Y'=!}y&H!}y>F!}y&B!}y8B!}y2!#6K+!}y7S!}yCFp!}~'Cp!#4N+!#cf$zp+01D!}|LI!}|-EO3fyf|fS!}|4zO2Q3?!#?_+@!}_2zO!#?_1SQ3A!}\0O!}\/!}O~!}O$!s3'm!}\J!#>u$!}\&I!}\=I!}\>I!}\%!#<;7!}\~!}\F!#XM\}!#XM7|f}!#?m8|!#?mN}!#?m-}f0!#Re'!v`1!#5>$q!$$36!#?u?!#?m8S!#?m~!#?m5!#4\9b!#4\%M!#4\5E!#4\'C!#4\$D!~F$fIfE!$2<&!z,%2S3D!#41/H!#?d3H!#?d'J!#4i=H!#4i%E!#4i7E!#4i1!wC,!#4i6U!#4iBHp+01Gp!#4n/!#76$p!#MX&p!}C%!#4oIK!#4o,GO3f{f~fU!#4o3|O2S3F!s5+{O!#?m:!s@%!s:1!vt$S3G!#57-UQ3C!#57/Q!#57-!#4uu!s3'n!s3/o!#57IU!xV&Y!vP$!#57<K!#57=K!#57$!}Y5qfp!#57~!#57>!}~~!}~Gc!}~&N!}~6F!}~+H!}~%!#HF$fJfF!$2:&p!}O$!#?\0I!#?\'D!}q&KO1f>!}q:I!}q&I!}q8I!}q2!#68+!}q7V!}qCIp!}v'Fp!#4F'p!#cP-!#LW$!}qLL!}q-HO3!~X%@fV!}t4}O2Q3F!#?e+G!}W2}O!#?e1VQ3H!}T0R!}T/!}G~!}G$!s3'p!}TJV!x9&!}T$L!}T=L!}T>L!}T%!#<16q!}T~!}T>!#?]F3!#?D3p!#8Y&B!#?J7!sE$!#?MM!sp%!#?P+!s6$f0p!#G\0!#?a0!vT%u!$#m8!#?a=!#?Y8W!#?Y~!#?Y+!#4P9e!#4P%P!#4P5H!#4P'J!#4P$Gp+01FfLfH!$2$&!yp%2S3K!#3}/K!#?P3K!#?P'MO1f@!#4]9K!#4]%L!#4]7L!#4]1!w8,!#4]6X!#4]BKp+01Jp!#4b/!#XJ+!#MO,p!}4%!#4cIN!#4c,JO3f~p!yi$X!#4c2p!$54%3M!#4u'~O!#?\:!s@%!s:0!sf&O2S3N!#51-XQ3J!#51/T!#51-!#4ou!s3'q!s3/r!#51IX!xe&Y!vY$!#51<N!#fQ$O!#549N!#54$}!#JC6!#54~!#546!~#~!~#>f!~#&Q!~#6I!~#+P!~#%!#H3$fMfI!$1{&p!}P$!#?Q0L!#?Q'K!}r&NO1fAf=!}r8L!}r&Q!}r8Q!}r2!#6-+!}r7Y!}rCLp!}w'Ip!#4G'p!#cC4!}w$J!}rLO!}r-KO3p!~\'CfY!}u7AO2Q3M!#?]+N!}X5AO!#?`1YQ3P!}U0U!}U/!}H~!}H$!s3's!}UJ!#?X&!s-$O!}U=O!#?`=O!}R%~!}T7!}R~!}R6!#?XG;!#?X6!#_<$!#?X;E!#?XQF!#?X1F!#?X$!#9t1!#RU-~!#y1-fvfy!#tm8!#?l=!#?d8[!#?d~!#4Z:h!#4Z%S!#4Z5K!#4Z'R!#4Z$Jp+01IfOfK!$1r&!yk%2S3S!#4//N!#?[3N!#?['PO1fCf?!#4g7N!#4g%T!#4g7T!#4g1!w,,!#4g6[!#4gBNp+01Mp!#4l/!#XA+!#MN1L!#4gKQ!#4g,M!#4g$!yT$Ef[!#4g6CO2S3U!s8/BO!#?a9!sC,!s=4CO2O2S3V!#55-[Q3R!#55/W!#55-!#4su!s3't!s3/u!#55I[p!xn%Y!vb$!#55<Q!#55=QO4Q1!sg$!#JO:!#5;~!#5;-!}z~!}z5i!}z&T!}z6L!}z+W!}z%!#H9$fPfL!$1d&p!}K$!#?V0O!#?V'S!}m&QO1fDf@f<!}m6O!}m&X!}m8X!}m2!#5v+!}m7\!}mCOp!}r'Lp!#4B'p!#c54!}r$M!}mLR!}m-N!}m%!~W$Ff\!}m7DO2Q3U!#?V+V!}J5DO!#?V1\Q3W!}G0X!}G/!}:~!}:$!s3'v!}GJ\!w3$!}G&R!}G=R!#J,$Y!}J:R!}J+!#<28!}O$!}M~!}M-!#pk[p+01J!#pn6p!z:'J!#?v;I!#?vQJ!#?v1J!#?v$!#:<6!#@2?!v|%}!#g$6!#@2?!#@&8_!#@&v!#4}9k!#4}%V!#4}5N!#4}'Z!#4}$Mp+01LfRfN!$2>&p!z3$2S3[!#4R/Q!#?y3Q!#?y'SO1!$2P$!#525Q!#52%\!#527\!#521!vz,!#526^!#52BQp+01Pp!#57/!#Xj+!#Mv1O!#52KT!#52,P!#52$!#r?$f^!#526FO2S3]!s8/EO!#?y=!sC%!s=4FO2O2S3^!#5X-^Q3Z!#5X/Z!#5X-!#5>u!s3'w!s3/x!#5XI^p!xn%Y!vb$!~y=T!#?y=T!#5U'!#JkBy!#5[~2:!#?zq!}r:l!}r&W!}r6O!}r+_!}r%!#HO$fSfO!$2&&p!}C$!#?q0R!#?q'[!}e&TO1!$2/$f;!}e4R!}e&`!}e8`!}e2!#5c+!}e7_!}eCRp!}j'Op!#4:'p!#cV4!}j$P!}eLU!}e-Q!}e%!~O$If_!}e7GO2Q3]!#?q+^!}B5GO!#?q1_Q3_!}?0[!}?/!}2~!}2$!s3'y!}?J_!w3$!}?&U!}?=U!}?>U!}?+!#U1F!}B~12:!#XKGO!#?S6!yy$N!#?S;M!#?SQN!#?S1N!#?S$!{/7!#?gE!vc'p+01B!#g#8!#?g=!#?_8c!#?_m!#4b9n!#4b%Y!#4b5Q!#4b'a!#4b$Pp+01OfUfQ!$20&p!ys$2S3b!#47/T!#?V3T!#?V'VO1!$2B$f=!#4o3T!#4o%c!#4o7c!#4o1!vo,!#4o6a!#4oB!~{$!#SA$p!#Mq/!xp,!xk,R!#4oKW!#4o,S!#4o$!yP$Kfa!#4o6IO2S3d!s8/HO!#?V=!sC%!s=4IO2O2S3e!#5=-aQ3a!#5=/]!#5=-!#4{u!s3'z!s3/{!#5=Iap!xn%Y!vb$!#5=<W!#5==W!#5='!#JFI}f|!#5Cz!}j~o!}j&Z!}j6R!}j+f!}j%!#G|$fVfR!$1t&p!};$!#?N0U!#?N'b!}]&WO1!$1y$f>f:!}]2U!}]&!%y=73!%y=2!#5P+!}]7b!}]CUp!}b'Rp!#42'p!#cI4!}b$S!}]LX!}]-T!}]%!~G$Lfb!}]7JO2Q3d!#?N+e!}:5JO!#?N1bQ3f!}70^!}7/!}&~!}&$!s3'|!}7Jb!w3$!}7&X!}7=X!}7>X!}7+!#T\N}!}:y!#?OGY!#?O6!|B$R!#?O;Q!#?OQR!#?O1R!#?O$!#RN+!#9q6!#?c;!vi2!v}$!#\L=!#?c=!#?[8g!#?[d!#4f9q!#4f%\!#4f5T!#4f'h!#4f$!w0$RfXfT!$22&p!yw$2S3i!#4;/W!#?R3W!#?R'YO1!$2D$f@f<!#4s1W!#4s%j!#4s7j!#4s1!vd,!#4s6d!#4sBWp+01Vp!#4x/!xn2!xi,U!#4sKZ!#4s,V!#4s$!yN$Nfd!#4s6LO2S3k!s8/KO!#?R=!sC%!s=4LO2O2S3l!#5A-dQ3h!#5A/`!#5A-!#5#u!s3'}!s3/~!#5AI!}<$W!#5A%Z!#5A<Z!#f\$m!#5D9Z!#5D'!#JCJ!}^-!#5Jr!}eur!}e&]!}e6U!}e+n!}e%!#Gs$fYfU!$1p&p!}6$!#?M0X!#?M'i!}X&ZO1!$1u$!#J-$!sT2!}X%!%xQ73!%xQ2!#5@+!}X7e!}XCXp!}]'Up!#4,'p!#bu4!}]$V!}XL[!}X-W!}X%!~B$Ofe!}X7MO2Q3k!#?M+l!}55MO!#?M1eQ3n!}20a!}2/!|}~!|}$!s3&p!{:$!}5Iep!xK%!|I$[!}5=[!#?P=[!}2+!#TTO!}7%!}2q!#ph_V!#ph:!zD$V!#?j;U!#?jQV!#?j1V!#?j$!#H'+!{W7!#?~;!w02!wD$!#N+G!#?~?!#?v8k!#?v[!#5-9t!#5-%_!#5-5W!#5-'p!#5-$Vp+01Uf[fW!$2D&p!z<$2S3q!#4[/Z!#?m3Z!#?m'\O1!$2V$!#f6$!s^2!#5;$r!#5;7r!#5;1!vY,!#5;6g!#5;BZp+0!|D%!#5@+!xl2!xg,X!#5;K]!#5;,Y!#5;$!yL$Qfg!#5;6OO2S3s!s8/NO!#?m=!sC%!s=4OO2O2S3t!#5a-gQ3p!#5a/c!#5a-!#5Gx!s6-A!s62B!#5gIgp!xw%!w`$]!#33<]!#5g=]!#5g'!#cGU!#5gj!}Zlu!}Z&`!}Z6X!}Z+u!}Z%!#H'$f\fX!$1|&p!}'$!#?b0[!#?b'q!}M&]O1!$2%$!#J>$!sT2!}M%vO2f8!}M4!%x@2!#5&+!}M7h!}MC[p!}R'Xp!#3z'p!#c%4!}R$Y!}ML^!}M-Z!}M%!~7$Rfh!}M7PO2Q3s!#?b+t!}&5PO!#?b1hQ3u!}#0d!}#/!|r~!|r1!s6-C!}&Jhp!xT%!|A$^!}&=^!#Iz$w!},:^!},+!#TnJ!}2-!},i!#X6Gm!#?J6!#Ln$!#?J;Y!#?JQZ!#?J1Z!#?J$!#\?$p!#Rd/!#?^E!vi2!v}$!#M~U!#?^=!#?V8o!#?VR!#4q9w!#4q%b!#4q5Z!#4q'x!#4q$!vB%f^fZ!$1p&p!ys$2S3y!#4F/]!#?M3]!#?M'_O1!$2&$!%<p-!s^+!#4~$zO2f:!#4~3!%{H2!vN,!#4~6j!#4~B!t@$\p!#5'/!xj2!xe,[!#4~K`!#4~,\!#4~$!yJ$Tfj!#4~6RO2S3{!s8/QO!#?M=!sC%!s=4RO2O2S3|!#5L-jQ3x!#5L/f!#5L-!#52~!s61D!s62E!#5RIjp!y$%!z4$`!#5R<`!#?V=`!#5O'!#cITF!#5Ob!}Rcx!}R&c!}R6[!}R+}!}R%!#G[$f_f[!$1P&p!|{$!#?E0^!#?E'y!}E&`O1!$1U$!%</-!sT+!}E%~O2f;!}E4~!}E07!#4o,!}E7k!}EC^p!}J'[p!#769!#71+\!}ELa!}E-]!}E%!~/$Ufk!}E7SO2Q3{!#?E+|!|z5SO!#?E1kQ3}!|w0g!|w/!|j~!|j:!s6-F!|zJkp!x]%!w<$a!|z=a!|z>a!|z+!#mJU!|za!#?CGw!#?C6!{N%!#?C;]!#?CQ^!#?C1^!#?C$!#9a+!#Gk+!#?WE!vf2!zv$!#CGUp!#?WH!#?O8s!#?OI!#4r9z!#4r%e!#4r5]!#4r&40!#4r$!v@%faf]!$1`&p!yn$2S41!#4G/`!#?F3`!#?F'bO1!$1r$!%<R-!s^+20O2S42O2f=!#5#242!#5#/9!vF1!#5&6m!#5&B`p+01!y~,!xk7!xf,^!#5&Kc!#5&,_!#5&$!yK$Wfm!#5&6UO2S43!s8/TO!#?I=!sC%!s=4UO2O2S44!#5P-mQ40!#5P/i!#5P,p!#56~!#56-!s6-G!s62H!#5VImp!y4%!w^$c!#5V<c!#5V=c!#5V'!#JL;!}s=!#5VZ!}MZ{!}M&f!}M6^!}M+5!}M%!#4l$fbf^!$1C&p!|v$!#?A0a!}J'41!}@&cO1!$1H$!%;l-!sT+!}@%6O2f>!}@4!%wB0:p!#4e26!}C6n!}CCap!}H'^p!#759!#70+_!}CLd!}C-`!}C%!~,$Xfn!}C7VO2Q43!}4+44!|x5VO!#?G1nQ45!|u0j!|u2!|e~!|e=!s6-I!|uJnp!xi%!w3$d!|u=d!|u>d!|u+!#TH@!|z8!|uY!#pJ_b!#pJ:!zN$b!#?a;a!#?aQb!#?a1b!#?a$!{\,!tC$!#H4+!#?u@!#?p1!{z$!#5$Pp!#?uY!#?m8w!#?m@!#5=9}!#5=%h!#5=5`!#5='7!#5=$!v>%fdf`!$1r&p!z,$2S4!$0b0c!#?d3c!#?d'eO1!$2+$!%<f-!s^+!#5J$9O2f@!#5J39!#5J/<!vD:8!#5P5p!#5PB!y6%p!#5U/!xr2!xm,a!#5PKf!#5P,b!#5P$!yR$Zfp!#5P6XO2S4:!s8/WO!#?m=!sC%!s=4XO2O2S4;!#5v-pQ47!#5v/l!#5v1!#5V~!#5V'!s6-J!s62K!#5vIpp!y=%!wT$f!#3Z<fO4O1S4<!#5y9f!#5y'!#cMJ!}}-!#5yR!}HQ~!}H&i!}H6a!}H+=!}H%!#4e$fefa!$1U&p!|q$!#?_0d!#?_'8!};&fO1!$1Z$!%;z-!sT+!};%>O2fA!};4!%wC0=p!#4^;9f5!}>4q!}>Cdp!}C'ap!#779!#72+b!}>Lg!}>-c!}>%!~$$[fq!}>7YO2Q4:!#?h+;!|s5YO!#?h1qQ4=!|p0m!|p2!|`~!|`=!s6-L!|pJqp!xr%!w%$g!|p=g!#?h=g!|m+!tI$!|rQ!|mQ!#?`F4<!#?D6ep!{o$!#?D:e!#?DQf!#?D1f!#?D$!t4$!{=,bp!#?XH!#?S1!{[$!#4YUp!#?X`!#?P8{!#?P7!#4}8!su$!#5$%k!#5$5c!#5$'?!#5$$!v?%fgfc!$1O&p!yg$2S4@!#4U/f!#?J3f!#?J'hO1!$1a$!%<U-!s^+!#55$AO2fC!#553A!#55/?!vE<f;f7!#553s!#55Bfp!y$'!#5:+!xv2!xq,d!#55Ki!#55,e!#55$!yG$]fs!#556[O2S4B!s8/ZO!#?M=!sC%!s=4[O2O2S4C!#5[-sQ4?!#5[/o!#5[1!#5;~!#5;'!s6-M!s62N!#5[Isp!y@%!}=$i!#5[<i!#5[=i!#5['!~'2!}~G!#5[J!}:KB!}:&l!}:6d!}:+D!}:%!#4X$fhfd!$1/&p!|c$!#?<0g!#?<'@!},&iO1!$14$!%;`-!sT+!},%EO2fD!},4!%vs0@p!#4Q:f<f8f4!},2t!},Cgp!}2'!#O^$p!}25!#6}+e!},Lj!},-f!},%!}o$^ft!},7\O2Q4B!#?<+C!|b5\O!#?<1tQ4D!|_0p!|_2!|O~!|O=!s6-O!|_Jtp!xr%!{q$j!|_=j!#I-$F!|b:j!|b+!#m8J!|g-!|bI!#?7GF!#?76i!tp%!#?7:i!#?7Qj!#?71j!#?7$!t4$hp!{=0!#?KE!#?F1^p!vbYp!#?Kb!#?:8p+01@!#?=-!#4x<D!#4x%n!#4x5f!#4x'G!#4x$!v7%fjff!$16&p!wj%S4!#4M0i!#?43i!#?4'kO1!$1H$!%;h-!s^+!#5,$IO2fF!#5,3!%z/0Bp!v=;f>f:f6!#5,1v!#5,B!xx,!#52+!xn2!#?>+g!#5,Kl!#5,,h!#5,$!ua$`fv!#5,6^O2S4!s80]O!#?4=!sC%!s=4^O2O2S4K!#5S-vQ4G!#5S/r!#5S1!#53~!#53'!s6-P!s62Q!#5SIvp!y@%!|y$l!#5S<l!#?4=l!#5P'!#{lTR!#5PB!}%BE!}%&o!}%6g!}%+L!}%%!#4?$fkfg!$0e&p!|R$!#>{0j!#>{'H!|t&lO1!$0j$!%:j-!sT+!|t%MO2fG!|t4M!|t0Cp!#48:f?!#I+$!|t0w!|tCjp!|y'gp!#6i9!#6d+h!|tLm!|t-i!|t%!}^$afw!|t7_O2Q4J!#>{+K!|Q5_O!#>{1wQ4L!|N0s!|N2!|>~!|>=!s6-R!|NJwp!xr%!{Q$m!|N=m!|N>m!|N+!#;P1!|SG!|NA!#oc_n!#oc:m!sD%!#?4:m!#?4Qn!#?41n!#?4$!t4$lp+01kp!{S0!#?H@!#?C1!{l$!#pGJ!#?Hn!#?4<D!#?4$!#5$9G!#5$%q!#5$5i!#5$'N!#5$$!v%%fmfi!$0s&p!yg$2S4O!#4U/l!#?'3l!#?''nO1!$1,$!%;=-!s^+!#55$PO2fI!#553P!#55/E!v/<!%;P%5!#55/y!#55B!xj,!#5:+!x`2!#?5+j!#55Ko!#55,k!#55$!yE$cfy!#556aO2S4Q!s8/`O!#?'=!sC%!s=4aO2O2S4R!#5[-yQ4N!#5[/u!#5[1!#5;~!#5;'!s6-S!s62T!#5[Iyp!y@%!|\$o!#3W<o!#5[=o!#5['!#{1O!}h%!#5[:!|p9H!|p&r!|p6j!|p+S!|p%!#3x$fnfj!$0>&p!#5S%!|5/m!#>r'O!|c&oO1!$0C$!%:6-!sT+!|c%TO2fJ!|c4!%u]0Fp!#3q:!%:V%6OOf2!|c+z!|cC!#6T+jp!#6J9!#>|+k!|cK20!|c-l!|c%!}M$dfz!|c7bO2Q4Q!#>r+R!|@5bO!#>r1zQ4S!|=0v!|=2!|,~!|,=!s6-U!|=Jzp!xr%Y!vW$!|=<20!|==!w6$!{r%!$+MTV!|=9!#>j^22!#Xk$U!#>m521!sG%!#>m921!#>mP22!#>m022f0!t4+0p+01op+01np!#?%H!#>|1!{l$!#opJ!#?%n!#>m<H!#>m$!#4r0J!#4r%t!#4r5l!#4r'V!#4r$!us%fpfl!$/s&!yY%2S4W!#4G/o!#>d3o!#>d&21O1!$0,$!%:O-!s^+!st%XO2fL!#5#3!%xo0H!uy=!%:b%OOf4!#5#'|!#5#B!x\,!#5++!xR<m!#5#K2!#5#,n!#5#$!y7%f|!#5#6dO2S4Y!s8/cO!#>d=!sC%!s=4dO2O2S4Z!#5M-|Q4V!#5M/x!#5M1!#5,~!#5,'!s6-V!s62W!#5MI|p!y@%Y!v}$Q4U!#5192!#51'!}>V!#512!|C0K!|C&u!|C6m!|C+[!|C%!#3=$fqfm!$-n&!{l%!#>7/20!#>7'W!|6&2O1!$-s$!%8x-!sT+!|6%\O2fM!|64!%ss0Ip!#36:!%9@&OOf5Q2?f1Q2Af}!|661!|6-!#5q,mp!#5g9!#>A+n!|6L3!|6-o!|6%!|x$gf}!|67eO2Q4Y!#>7+Z!{k5eO!#>71}Q4[!{h0y!{h2!{X~!{X=!s6-X!{hJ}!xr&!{h$3!#<;<3!#>7=3!|++!$';O!|1%!|+1!#>/_6!#>/$]!#>/65!sG%!#>/:5!#>/Q6!#>/16!#>/$!t4$4!v2$p+022p!#>CH!#8j1!{i$!#nhJ!#>Cn!#>/<L!#>/$!#4d&M!#4d%w!#4d5o!#4d%!#4a$!ue%fsfo!$-O&!yH%2S4^!#46/2!#=~2!#e@$!z^$4O1!$-a$!%8`-!s^+!#4n$_O2fO!#4n3_!#4n/Kp!#A0:!%8s&OOf7Q2?f3Q2!$1M$!#4q-g0107S4`Q!#Nm'x!uv520!#7\'!%l-%!xe%ftfp!$#6&!uJ%!#7\03!#7\'^!ul&5O1!$#;$!%0r-!sT+!ul%bO2fP!ul4b!ul0Lp!x^<!%1:%OOf8Q2?f4!ul&A!ul,!ub$IQ2Df5!#7`-!{J,1p!{@:!#7o'22!#7`K7!#7`+23!#7`$!{}$!|4$B!#7c6iO2!s5/hO2S4c!#@s<hO2O2S4d!s@5i!#811!t@$!xG01!xG&!#8F/}!#8F1!#7^g!s6-Y!s62Z!s62[!s62\!#8FHp!$9s%24!#8I%7!#6U<7!#8I=7!#8I'!#|MO!#4c$!#8I-S4e!#8La:!#8L$f!#8L69!sG%!#8L:9!#8LQ:!#8L1:!#8L$!t4$8!v5$p+026p!#8`H!#8[1!|U$!#h$J!#8`n!#8L8S4gf1O3!,4W$i2G2ms!s?$G!~u&4!~u/!uZ,!uU$!#;2?21!~uL6!~u-2!~u%!#;o+A!~u+4c!~i/!+zH&!~f8!sC%4d!~O2AQ4!%wc0|!~=2!#C,w!~MS!~=IA!wW$!~=&6Q4]!}y:6!}y+!ywV!#CD1!#8x+4e!~'&4g!#;r%z!#;r52!#>j-!{~&fvfr!$-,&!tn%!#;o05!#>g35!#>g'7O1!$-<$!%7z-!s^+!#;y$hO2fR!#;y3h!#;y/Np!#Ac:!%85&OOf:Q2?f6!#;y%!+pf/f0Q2Df7!|$/!~p,!{+%p!~f>25!|$L:!|$-6!|$%!#3K+E!#;w6lO2S4i!s8/k!|7?!sC%!s=4l!#7Z$j!|N2E!xL04!#;w5p!}h$2!{{u!s6-\!s62]!s62^!s62_!|cM!x:%!|c&:Q4f!|c::!|c+!#7pU!|c/!yX,!#9O+5p!#9E9!#6n'26!yXL;!yX-7!yX%lp!zQ'F!yX7mO2Q4!+w0&JQ4j!y55mO!#B'4F!y205!y2:B!y22!xz~!xz=!s6-`!y2MF!wl$!y2&;!#@7<;!#B-=;!yN+!$#GO!yS%!yN,!#B#_>!#B#$k!#B#6=!sG%!#B#:=!#B#Q>!#B#1>!#B#$!t4$<!v-$p+02:p!#B;H!#6N02!#Q6,p+!$'=V!#B;Z!#B#8!#;M%~!#;M56!#;M/!uL%fzfv!#x]&p!#F<%!#:m-9!#;M39!#;M';O1!#xl$!%%Z-!s^+!#;M$lO2fV!#;M3l!#;M/Rp!#Dd:!%%z&OOf>Q2?f:!#;M%G!#;M2Ep!x/0!#4n+!#G:1!w},8!#4iK=!#4i,9!#4i$np!#QI&H!#4i5!up%m!#4{-o!#;C>o!#;C720!#;C$n!#571I!xB08!#579E!#571!#4_w!s6-a!s62b!s62c!#57LIp!#5/$Yp+02>Q4k!#4s9>!#4s'!}4V!#4s,!x,41O2Q4m!#9p+n!wb51!#9p5J!w_09!w_:F!w_2!wO~!wO=!s6-d!w_MJp+02<!w_&?!#8$<?!#9p=?!w{+!#zJO!x$%!w{'!#9n_!+At$4o!#9n6A!sG%!#9n:!'BRQ2!'BR12!'BR$!t4%@!v+$p+02>p!#:&H!#4~16p!#fyM!#:&n!#9n>p+01C!#9q5:!#9q/!uO%f~fzfv!#9O+>!#9q1=!#9q3=!#9q'?O1fr!#9s+!s^2!#7#$pO2fZ!#9q3p!#9q/Vp!#<V:!%<o&OOfBQ2?f>!#9q%K!#9q1!#3A03O!#a^-22!#8E=23!#8E8!tg$S4q!#3d1M!vn0<!#3d9I!#3d1!#34w!s6-e!s62f!s62g!#3dLM!xF$!#3d%BQ4o!#3H9B!#3H&!{cW!#3H'!#8%%q!wF55!#8%5N!wC0=!wC:J!wC2!w3~!w3=!s6-h!wCMNp+02!+FI%2!+FI<2!+FI=2C!w_+3!wdU!w_%!#8#_!+/7$4r!#8#6E!sG%!#8#:!':yQ2!':y12!':y$!t4%D!v&$p+02Bp!#8;H!#861:p!#fTM!#8;n!#8#BG!#8#5>!#8#/!uO+1Cf~!#_q&p!#<B%!#7J-A!#8&3A!#8&'CO1!#`'$!$f`-!s^+!#8&$sO2f^!#8&3!,+]0Zp!#:j:!$fs&OOfFQ2?fB!#8&%O!#Ju2!#7\56!#7\87!#3<5Q!vH0@!#3<9M!#3<1!~dx!s6-i!s62j!s62k!#3<LQ!wu$!#3<%FQ4r!~x:F!~x+!{=V!~x&!vw/R!vw0A!vw:N!vw2!vg~!vg=!s6-l!vwMRp+02D!vw&G!#5I<G!#75=G!w;+7!w@UO?O4!#73_J!#73$t!#736I!sG%!#73:!'26Q2!'2612!'26$!t4%Hp+02Gp+02Fp!#7GH!#7B1>p!#[`M!#7Gn!#73B!+1Z52B!#73/!uO+!$jH$C!#[Z&p!#;Q%!#6V-!+<b32!+<b'2GO1!#[l$!$Ty-!s^+!#76$uO2fb!#763u!#76/^p!#9y:!$UA&OOfJQ2?fF!#76%S!#762!|-'T!um0C!~_:P!~_2!~?~!~?,!s6-m!s62n!~_MU!w?$!~_&JQ4t!~C:J!~C+!zbVO?O4p,5Hlawsg010UQ2C!-2u%!t8&Cl!-'w%p,3envp,5framep,6clientO8Q1Ig!$Ra$!sa63envO5S4v!sL%3P!sL@w!sL%4k!tR@O5S4x!sP%6L!ss:4S4y!sI%7h!uJKO7S4z!s[%9I!s[CO6S4{!sS%:e!uK@|!sL%<@!sL<!tO+6S4}!sT%=c!-7D&Cl!sE+3S4~!sE%?E!sE850!sE%@h!sE91!sE%BJ!sE92!sE%Cm!vMB!xi'6S53g01EO!uPD!sZ,7S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@!#:1_O!$qK92N!sD%!#:-:N!#:-QO!#:-1O!#:-$!t4$Mp+02Lp+02Kp+02Jp!#:GC!#:B1Cp!#[}R!#:Gi!#:-B!'vZ52G!#:-/!uO+!$W[$!%1n&!#9g&K!#:11J!#:13J!#:1'LO1p+01@f{fw!$C;-!sa+20O2S5AO2fg!#:425!%ID0cp!#=#:!$CN&OOfOQ2?fK!#:4%X!#:414vQ5@Q1IQ4wQ5?!za`S!za;R!sD%!za;R!zaRS!za2S!za%!t4$Qp+02Pp+02Op!zuI!zp2!{+$!#R_O!zuj!zaC!'Zd52K!za0!uO+!$EP$!zf%!z?,O!za2!'ec32!'ec'2P!za%D!zf0!sd2!zd%BO2fk!zd4!+L[0gp!}X;!$K6&OOfSQ2?fO!zd&\!zd3!z[$1IQ4xQ5>!zd`W!zd;V!sD%!zd;V!zdRW!zd2W!zd%!t4$Up+02Tp+02!{g%p!zxD!zs2!{/$!#J8O!zxj!zdCX!zd6O!zd0!uO+!$8E$!zi%!zB,!'I]12R!zd4R!zd+T!zd%H!zi3!sg2!zg%CO2fo!zg4C!zg0kp!}^;!$Ry&OOfWQ2?fS!zg&`!zg3!z^$1IQ4yQ5=!zg`[!zg;Z!sD%!zg;Z!zgR[!zg2[!zg%!t4$Yp+02Xp+02Wp!z{I!zv2!{2$!#>lJ!z{o!zgC!''05!z:%!zg+!uO+!$'_$!zl%!zE,W!zg2V!zg4V!zg+X!zg%L!zl6!sj2!zj%DO2fs!zj4D!zj0op!}d;!%@7$f_OOf[Q2?fW!zj&d!zj3!za$1IQ4zQ5<!zj`_!zj;^!sD%!zj;^!zjR_!zj2_!zj%!t4$!v`$\p+02[p!z~I!zy2!#H6$p!#Fl\!z~[!zjC!&gQ52W!zj0!uO+!#xX$!zo%!zH,[!zj2!&r032!&r0'2\!zj%P!zo9!sm2!zm%EO2fw!zm4!%^?0sp!}j;fo!zo%OOf_Q2?f[!zm&h!zm3!zd$1IQ4{Q5!'k{_2c!zm;b!sD%!zm;b!zmRc!zm2c!zm%!t4$ap+02`p+0!|7-!{%A!z|2!{8$!#>~J!{%o!zmCd!zm6[!zm0!uO+!#oC$!zr%!zK,!&W#12^!zm4^!zm+`!zm%T!zr<!sp2!zp%FO2f{!zp4F!zp0wp!}p;!#Ns$fgOOfcQ2?f_!zp&l!zp3!zg$1IQ4|Q5:!zp`g!zp;f!sD%!zp;f!zpRg!zp2g!zp%!t4$ep+0!{-&p!{+I!{#2!{;$!#?/J!{+o!zpC!&895!zC%!zp+!uO+!#f}$!zu%!zN,c!zp2b!zp4b!zp+d!zp%X!zu<!sp2!zp%!%a4%!&8Q35G!zs0{p!}v;!#Vj&OOfgQ2?fc!zs%20!zs3!zj$1IQ4}Q59!zs`k!zs;j!sD%!zs;j!zsRk!zs2k!zs%!t4$ip+02hp+02gp!{/I!{&2!u#$!#?8J!{/o!zsC!%uN52c!zs0!uO+!#[_$!zx%!zQ,g!zs2!&#e32!&#e'2h!zs%\!zx<!sp2!zs%!+c}%!%us35H!zs/!{>$p!}|;!#V|&OOfkQ2?fg!zv&4!zv3!zm$1IQ4~Q5!'9p_2o!zv;n!sD%!zv;n!zvRo!zv2o!zv%!t4$mp+02lp+02kp!{2I!{,2!#GV$p!#GD\!{2[!zvB20!zv6g!zv0!uO+!#[q$!z{%!zT,!%eO12j!zv4j!zv+l!zv%`!z{<!sp2!zv%I!zS%H!zv4I!zv3Dp!~#>!#W6&OOfoQ2?fk!zy&8!zy3!zp$1IQ50Q57!zy_33!zy:32!sD%!zy:32!zyQ33!zy133!zy$!t4%1p+03!{0$op!{5I!{02!{D$!#?JJ!{5o!zyC4!zy6k!zy0!uO,0!z~,!zW,o!zy2n!zy4n!zy'30!zy%d!z~<!sp2!zy%!+fF%!%Gt35J!zy3Hp!~&>!#WH,OOfsQ2?fo!z|&<!z|2!zs%1IQ51Q56!z|`7!z|;6!sD%!z|;6!z|R7!z|27!z|%!t4$5p+034!{:$!{8J!{32!{G$!#?SJ!{8o!z|C8!z|6!%8W/!uO-4p!{%+!zZ+33!z|13!%8]332!z|+4!z|%h!{%<!sp2!z|%K!zY%!%6+35K!z|3Lp!~,>!#WZ0OOfwQ2?fs!{#&@!{#3!zv$1IQ52Q5!&`F_3;!{#;:!sD%!{#;:!{#R;!{#2;!{#%!t4$9p+038p+037p!{;I!{62!{J$!#?\J!{;o!{#C<!{#5!zR%!{#'!uO,!#\O$!{+%!z],7!{#26!{#46!{#+8!{#%l!{+<!sp2!{#%!%~p%T!{#4L!{#3Pp!~0>!#Wl3OOf{Q2?fw!{&&D!{&3!zy$1IQ53Q5!$@K_3?!{&;>!sD%!{&;>!{&R?!{&2?!{&%!t4$=p+03<p+03;p!{>I!{91!{M$!#?eK!{>o!{&C@!{&67!{&0!uO+!#\a$!{/%!z`,;!{&2:!{&4:!{&+<O!#tv+!{/8!sp2!{&%M!z_%X!{&4M!{&3Tp!~3>!#W~3OO!{1$Q2?f{!{,&H!{,33Q54g01G3!uB/IQ1JQ1Y!vO,:O2S5NO2Q1UQ5Ng01GfQ1?O1O2!#pG$Ep!y_0!yZ$!yU7!#5h+<Q2!$ugH3A!$ug+3=O!#6M+!wx$!-1I$!$8O%!t>'6p+02!+[xK3B!t/->O3S5O!yI6!$d1&S5!+x>$!|1&O7!tM$!$9p%!|>92M!ug&XQ1dO1S5Q!s\$g01HOS5RQ2Cg01IjS5!~l%!tU%!uY,MO4!sT%KKS5T!$C8$2!+ux$g01LaS5U!$Un&!}<%MO3!sB%N6S5V!sW'!t}$Q5P!st$Q1cQ14!/:v$3OS5WQ1dQ2G!#4i$!$<p%Q1g!vX+f0!/KE$h!s814S5X!$W=,34O2S5YO3i2H2pn!}@$HQ5O!t^'OJS5ZQ1dp,7cl_liv!vP%O1!sj/3O2S5[!%^Y$5Z!/JR$g01OcS5\O2S5]p,9cl_!w7$s!sf&g01PBS5^!sk1_!%_F%!$YM&5[O2g01Q]S5`!s9%!tW4O!$Yb$4Q5OO!$wU+WQ12Q5]O1S5aQ5_Q!t7-4O2!t4%1W!tv%R4S5b!tV/Q!s5-!sT$g01SLS5c!zI'!w3%5YQ5[p+03=Q5OO6O2!s$7!#9]_E!#9]:D!sD%!#9]:D!#9]QE!#9]1E!#9]$!t4$Cp+03Bp+03Ap+03@p!{W+p!#9{9!|^29p!#JPW!#9{d!#9]BF!#3:5=!#9]/!uO+!#gU$!$UA$!#9;+!-7-13@!#9]3@!#9]'B!#9]$6p!%2//jp!$U/&b!sp2!#9]$d!#9:$!$cO35d!#9]2Zp!#<p=!'#M,Np+01J!#9]$FQ2?p+01!$cd%2N!#9`0!#7I+!xE+2!+^7K3D!#7I,@O3!w26>!w26!#7C3!#@j52Pp+03?Q!#7;%Q5RQ2CQ!#71$!zg%!sx%!sR%!#6;$!#7+'P!|[%!#7#,!wY$P!#4l%!#6z&!t1$<!t}0?!t}'!#74/Q!#7/$!#6S07O2S5eO!/C0$H!vQL!-,?,3AO3S5f!#6R+!#5O1;!#7$06O2S5g!sT+!#6p4;O1!#5Z-!sV$h!#6k2gO2Q!#6f8;!#6f-fO!#6f-5aQ5h!t&/!us$i!#6a,!#6M-6!#6\0!sR$jO3Q!#6Z3eQ5gp!{p$5f!#6Z;!yA1!#G252Q!sj&!yA6!#5/$!yA%!sR%!yA2Q!yA47!s=%!yA1!t1$=!yA0@!yAM8O2S5k!yAT!-$W,3BO3S5l!yA<<O1Q5e!y2>!sG$i!x{3e!x{<<!x{/l!x{4i!x{/8!#<[/Q5j!xl/!sC%!xi4kQ5!t6$AQ5l!xi9!#<C_I!#<C:H!sD%!#<C:H!#<CQI!#<C1I!#<C$!t4$G!x2$p+03Ep!#<WH!{C2=p!#WlW!#<Wd!#<CB!,~$53A!#87/!uO+!#tz$!#<H$!#;y+E!#<C1D!#<C3D!#<C'F!#<C$:p!#<H:!sp2!#<C$m!#;x$!$h\35m!#<C2^p!#?L=!%1}$!#<H,!#<C$J!#<C%!$hq%2R!#<C2!#4_+!#Ax52!#:d$!#4_7!yF%!#;t+2T!#4_1T!#4_3!v8$T!#4_1!s@$@!wh0C!#4_L;O2S5n!#4_S!,uW,3EO3S5o!#4_;?!#:z0:O2S5p!#4n=?!#:z0!sV$q!#4}2p!#4};?!#4}-o!#4}3q!t&/!us$r!#:z9:!#:z0!sR$s!#576nQ5pp!zO$5o!#579!xi2!#36$!xi%=p+02U!xi2U!xi4!yd$U!xi2Up+03A!xi0D!xiM<O2S5t!xiTJ!xi-FO3S5u!xi<@O1Q5n!xZ>!sG$r!xK3n!xK<@!xK/u!xK4r!xK/<!#:J1s!x</<!#:J8tQ5np+03EQ5u!x97!#:H_M!#:H:L!sD%!#:H:L!#:HQM!#:H1M!#:H$!t4$K!x0$p+03Ip!#:\H!#:W1Ap!#c2W!#:\d!#:HB!,md53E!#:H/!uO+!$$L$!#:M$!#9~+I!#:H1!,xg33!,xg'3J!#:H$!$~k+!#:M2!sp2!#:H$v!#9}$f!#:H3v!#:H2bp!#=Q=!%4C$!#:M,!#:H$N!#:H%J!#:H%V!#bG2!#4/,!xk%!v5%?p!$`q$!#4//X!#4/3!ub$X!#4/1X!vv$!w:0G!#4/L?O2S5w!#4/SM!#4/,IO3S5x!#4/;C!#9r0>O2S5y!#4>=C!#9r0!sV$z!#4M2y!#4M;C!#4M-x!#4M3z!t&/!us${!#9r9>!#9r0!sR$|!#4_6wQ5y!x:$Q5x!#4_7!xC/Y!xC4!xj$Y!xC2Yp+03!%pA/3H!xCM@O2S5}!xCT!,gG,3JO3S5~!xC<DO1Q5w!x4>!sG${!w}3w!w}<D!w}/~!w}4{!w}/@!#9L1|!wn/@!#9L8}Q5wp+03IQ5~!wk5!#9J_Q!#9J:P!sD%!#9J:P!#9JQQ!#9J1Q!#9J$!t4$O!x-$p+03Mp!#9^H!#9Y1Ep!#bmM!#9^n!#9JBR!#9J5I!#9J/!uO+!$2u$!#9O$!#9$+!,gc13L!#9J3L!#9J'N!#9J$!#by,p!#9O0!sp220O2S6!'wy%j!#9J260!#9J2fp!#<S=!%6W$!#9O,!#9J$R!#9J%N!#9J%Z!#9J2!#3a&[!#3a3!u>$\!#3a1\!vR$!vn0K!#3aLCO2S61!#3aS!,[M,3MO3S62!#3a;G!#8~0BO2S63!#3p=G!#8~0!sV$4!#4#163!#4#;G!#4#,62!#4#264!t&/!us$5!#8~9B!#8~0!sR$6!#49561Q6!|1$LQ62!#495!x11!wy$]!x12!z<$!%mj/3L!x1MDO2S67!x1T!,Ui,3NO3S68!x1<HO1Q61!wz>!sG$5!wk31!wk<H!wk/8!wk45!wk/D!#8l066!w\/D!#8l767Q61p+03MQ68!wY3!#8j_U!#8j:!t\$U!#8j;T!#8jQU!#8j1U!#8j$!t4$!x+%p+03Qp!#8~H!#8y1Ip!#_<M!#8~n!#8jB!,Rr5!#8=$!#8j'!uO+!$<c$!#8o$!#8H+Q!#8j1P!#8j3P!#8j'R!#8j$!#_H,p!#8o0!sp2!#8j$9!#8G$n!#8j39!#8j2jp!#;s=!&kp,!#8o$!#8j$V!#8j%R!#8j%^!#8j2!#3O+Ep+02_!#3O1`!vB$!v^0O!#3OLGO2S6:!#3OS!,IG,3QO3S6;!#3O;K!#8Z0FO2S6<!#3^=K!#8Z0!sV$=!#3m2<!#3m;K!#3m-;!#3m3=!t&/!us$>!#8Z9F!#8Z0!sR$?!#4#6:Q6!|:$PQ6;!#4#3!wp/ap+03!%mf/!zY%!wpIHO2S6@!wpTV!wp-RO3S6A!wp<LO1Q6:!wa>!sG$>!wR3:!wR<L!wR/A!wR4>!wR/H!#8A1?!wC/H!#8A8@Q6:p+03QQ6A!w@1!#8?_Y!#8?:X!sD%!#8?:X!#8?QY!#8?1Y!#8?$!t4$W!x&$p+03Up!#8SH!#8N1Mp!#]3M!#8Sn!#8?B!,@o53Q!#8?/!uO+!$E{$!#8D$!#7u+U!#8?1!,K^33!,K^'3V!#8?$!#]?,p!#8D0!sp2!#8?$!#{E$22!#8?3B!#8?2np!#;H=!$-F-p+01^!#8?$Z!#8?%V!#8?%b!#8?2!#36&!y;$O!vG0R!#36LKO2S6C!#36SY!#36,UO3S6D!#36;O!#8$0JO2S6E!#3E=O!#8$0!sV$F!#3T2E!#3T;O!#3T-D!#3T3F!t&/!us$G!#8$9J!#8$0!sR$H!#3f6CQ6!|<$TQ6D!#3f1!wDCLO2S6I!wDT!,8J,3VO3S6J!wD<PO1Q6C!w5>!sG$G!v~3C!v~<P!v~/J!v~4G!v~/L!#7T1H!vo/L!#7T8IQ6Cp+03UQ6J!vl/!#7R_]!#7R:\!sD%!#7R:\!#7RQ]!#7R1]!#7R$!t4$[!x$$p+03Yp!#7fH!#7a1Qp!#[;M!#7fn!#7RB^!#7R5U!#7R/!uO+!$NK$!#7W$!#70+!,8z13X!#7R3X!#7R'Z!#7R$N!#7W;!sp2!#7R$!$`F$26!#7R3!$`F222p!#:[=!$>w3!#7R$^!#7R%Z!#7R%f!#7R1!~b@NO2S6L!~bT\!~b-XO3!~_<SO1Q6L!~_>S!#6n0!t]$M!~n3L!~n<S!~n-!u2K!,,K,3YO3S6N!#3N3M!tb/O!#g,1b!t|/!s5/O!#3Z7!w3-OO2Q6!|M$XQ6N!#3f-f{p!zg'Rp+02i!uDL!+}B,3ZO!$BK6!,%,&O2S6!~-$!~Q%fIO8!#=^+i!s:$!s[%Q6O!#=T'J!%mY$!-:B&1J!sI&!t55Y!t5+O2Q!+j'$!#5{$Jp+03Wf0O2Q1Uf0!sg<Z!tv-!+~n,1V!w?$Dg01TmS6Q!u#&lg01UjS6Rf1O1O3Q2@!0y?$6S!$R[$qQ1C!s%$!sb&W;S6!#cH&mQ6Rf2O1O3g01XMS6UQ1Cf!}a$VO3i2I1b!{v$I!#3~$!&mM$J1apB11!%z;$!#8\]!+KC:3a!sD%!#8\:!+KCQ3!+KC13!+KC$!t4%`p+03!tC$^p+03]p!#8uC!#8p1!yY$!#[2O!#8ui!#8\BcQ6!t[$!u5+!$M'$!%;b$!#7x+^!#8B1!+{d33!+{d'3_!#8B$Sp!%Sw/Gp!%k8'!sp2!#8B$!-=O$2!+qZ36W!#8B27p!#;P=23p!%Xt&kp+01g!#8B$c!#8B%!%AR%2k!#8B2!}n'X!}nD\!}n@Z!}nE]!sg-S6X!}n3Q!}i+oQ!}d+!}\8Q!}W'30!}W+Q6V!#:;%!}C-!}>+!uP%6X!u-5[!u-E^!#3v,Y!#3v4!u-+!t\%!u-H1!u-G!#3D_f!#3D:e!sD%!#3D:!+?CQ3!+?C13!+?C$!t4%!s7$!#3j$p!#3XH!#3S1Zp!#V7R!#3Xi!#3DBgQ6!ty$!u5+!$D+$!#3I$!~z,!+e>13a!#3D3a!#3D'c!#3D$W!#3I;!sp2!#3D$!-;n$2?!#3D3Z!#3D2;p!#63=!%UZ$!#3I,!#3D$g!#3D%!%E{&o!#3D5!|C:_!#34?^!}+Ea!sg-!}%=3!}%L4!}%H4`!$jI-!#B#7gO4S6[O!}F$!$k%0f0Q2HO4!#CP-YO2S6\O3i2K1A!tB$K!#H656\!#H#'1WQ15f1!#C]KiO4S6]!#C`'eO3S6^O3Q!$lk9!sj8jO4O1!u14[O2O3S6_!v>%f:!ti%Q2XQ14O1S6`!tr66[!tX+cO3S6aO3!s]&!sU8!t]9h!#F$,dO3S6b!#B^$oS6c!sq&15Q12Q14p-0f0g01YKS6dg01YgS6ei2L1ln10112L0002!s%$!s#$i2M1e!w/$Mg01ZDS6fQ6^f0O6Q6eg01Z`S6gQ6_f0O2i2N2H0pB212Ni2O1H!s^$Of0O!0{?$O!x3$5!w/;!$pt,1!$pt31O3O4S6h!w5/^!#J\$!#NB>`O2!y>'f1!vx+!vu$f3f2O3!w%L!'pS,3k!#NU$!sr-4f3!srM4!'gb,3lO3!wr$[?S6i!wl$5!wr+Q15f0f5f0i2P1p!wf212P12L!wa%!tT&5f4!tTN1!tT-mO3!xB$!|Z%!s9'Q!t`&4!t`-4f0f7f1!t[E6f5!t[N!'\l&S6jp+03nO3f1!t^&4f6Q6j!w7&4f7!stF!'TR&!#6q$!s]$8!s]F4!s]+Q4`!u-I5!sY&!v:$!v[$9!uE%3S6k!zQ&!zt1hO2S6l!zwCjO2S6m!zz'S6nf;!#4QP49!#4Q+!so%112N!s+$O!#7f&012P!u+&8!y$%3f0Q6k!ut$5!vg$!}fH!vFF8!xN+o!~:3Q!s9$!#6G/iO2S6p!vBCkO2S6q!~>0!v?O:!v?-q!v?3012L!uoh!'K;&S6r!uo5r!uo$!x|-6n!zF%3f1i2Q2H!#A}$Qi2R2H!#6C$Rf:f0O6pB212Q!s8$Nf9!s8+N!#6q-2!s00!sd&0f2f!$7c&R!sf%!sZ%!uj%i2S1x!s1$Sf3f2f1f0O4n2002!~L%!~O$14112S!s7+!~|$!y\$0Q6b!wL<6]!#;y5Z!#7G$!zN+LQ6aO1f0g005@S6sQ15Q6bO2!u<+!#GK&;O6!t63+03d!t/4XO!%#Q$[\S6t!s<%,2AFp!#Ga&3p!#I9$HfCf0!&G?&]9S6u!#Af&!sG'O4g01^MS6v!s@5!#BK$!sZ+4p+03f!yr&v!s;6!#Kn^l!#Kn:k!sD%!#Kn:k!#KnQl!#Kn1l!#Kn$!t4$jp+03ip+03hp+03g!uQ$p!#L4>!#L/1`p!#j]\!#L4_!#KnBm!#H#5!+YK&!#ij$!uO+!$C>$ep+02a!#Kf+!+YQ13g!#L03g!#L0'i!#L0$]p!%:#&Up!%J6&Mp+02I!sp2!#L0$w!#Ke$E!#L03w!#L02Ap!#O%=!%r|$9p!&&g&1!#L0$m!#L0%i!#L0$35!#L01!{K+6!ud$!{K27!uM$!|<'_`!}$1!xn$8p+03jQ2HfHf5!}$$!1X}$!s=$O!#YJ']!sM'O2S6xg01a?S6y!#g;-^O2g01a\S6z!w#%eQ1JQ6x!1O}B~O1S6{O1S6|O1!s$1S6}O!1Wz$1c7S6~!tb&!#Mf,!tx'k!tx2k!tx%70Q!ts1_O2Q!tn070Q!t3&Q!t-%!1->&!~r^41!~r:40!sD%!~r:40!~rQ41!~r141!~r$!t4$3op+03np+03mp+03lp!#33C!#3-1ep!#ds\!#33_!~rB32!~r6i!~r0!uO+!$=K$jp!%nT$!~P'm!~r2!+?C33!+?C'3n!~r%bp!%37&!#vX,p!$e8/!sp%!~r$71!~O%!+5s371!~r3Fp!#6$=!$/G3!~r$22!~r&n!~r&:!#W|2!{|'m!{|2n!{|&2!{|2b!{|42!{|2!0v:,!st+o!st&3!st2c!st43!st2o!|pd5!|p;4!sD%!|p;4!|pR5!|p25!|p%!t4$3p+042!}-$!}+J!}#2!};$!#bGY!}+`!|pC6!|p6m!|p0!uO,2!|u,!|N+41!|p140!|p340!|p'42!|p%f!|u<!sp2!|p%4!|M%N!|p44!|p3Jp!#3y=!$$e3!|p%6!|p%22!|p&>!#an5!t]$1!{j$!{g2e!{g3!sR%2!sR&!{q/4!|e$g01dQS75p!#ch%43Q1_!s\&!'s2$S76f9g01enS77!&|A63gO2O2S7!06F&6lO2S79O!#<,%fUS7:Q78O1S7;Q7:Q79O1S7<O2S7=g01g5S7>Q5\Q11Q2JQ7:!s]%gZS7?Q78Q7;Q6sQ11Q7;O2Q79Q7<!s7'!sj$@O<p+01aO4S7AQ7=Q!tt&PQ2QO1p,5lv_ofg01h<S7BO!y6$JQ1LQ19O1Q7:!sH'Q!sC$1S7CO2S7DQ!tc4Q7?!s|'!se+!tW%!s4&O2S7E!su0Q7C!tz'CO2O<p,5Hlv_eO4S7FQ7Dg01iYS7!/`X&6mO2S7HO1S7!%V/&7:Q!s7%JO2S7KQ7G!t~4L!sQ'!u/$MQ!su,qO2S7NO1S7O!su-!s7$PO2S7Qg01j>S7RQ1MQ1aO2S7S!#7i$Q1MO2S7T!s]&!,9Z$!s?%b!#fu&S7U!s/'V!sN'!s\$WQ6dg01jfS7X!t$%!#Pw%000i2T2Ha!~T$TS7YQ!sS$!sd'bO2S7Z!#g{,TS7[Q!tm&ZO2S7\Q!tb,Z!tb,[!tb,]!s/'^!t&&!tR&Z!tR,!tL'_!tL1[O2S7`!tL1a!tL'RO2S7b!tL-R!tL,S!tL,c!s/'d!tL1R!tL5e!tL1SO2S7f!tL1gf1Q6sg01kJg01l0!w%'O2Q7TeS7hO1S7iQ7cf4Q!s3%jQ7]f7!s3&kQ7U!{#$Xg01lQS7lO1Q12Q7lO1g01m=S7m!#e%$2S7ng01m[S7oQ11!sE$n9S7pg01n]S7q!s;'oHS7rg01ogS7sQ7sg020GS7tg020gS7uQ11g021RS7v!|#$9O2S7wg0225S7xg022\S7y!{w$wg023?S7z!sO$|O2O3S7{O4g023bS7|O7g024BQ!tK&Q7tO2S7}g024df0f2!v8$25VS7~g0266S80O2S81Q1WQ!s9%Vf0f2O2Q80O3dg027B!t9$Y!#gj%82i2U4__ffpB212Ui2V8__varmap!s8$Vi2W5__wit!s5$Wi2X4__x!#Yu$X!sr$Jf0Q1]f!#9[&!x#$X!#=?$BO1i2Y7__arith!sh$Yi2Z7__sat17!s7$Zi2[!s7&5!s7$[i2\!s7&3!s7$\i2]!s7&2!s7$]!s='^!s=&4!s7$^!se'_!s=&!#[M$_!t5'`5cstr!#Y2$`i2a!s5$!#ki$ai2b4cstr!s4$bi2c6Hlv_e!sD%ci2d5Hlen!s5%!vf$aS83Q76Q1L!1sn$84Q!#6y%FQ7DQ7IQ7KQ7LQ7MQ7OQ7QQ7SQ7VQ7YQ7[Q7\Q7^Q7_Q7aQ7bQ7dQ7eQ7gQ!{/$Q!{$$Q!zy%2XQ!zq128HS85!x}&!zg%Q7p!y8,rQ!zS$Q7tQ!zI$Q!ys&YO2S86g028fS87!s<&84O2S88O4Q7|O7Q7}Q8!w$%U!s+$V!s+$W!~B&84O2f!ux%YS89!vt%!w9%!wV%!s+$]!s2-^!sD-!wL&S8:!s/$`!s+$a!s+$b!s+$c!s+$d!$:a%JQ1Yg029MS8;Q76!tx&<!#3w$8<!s6$O2!#;-%79!#8<&pO2S8=!#:}$7<Q7:Q8=O1S8>O2S8?!#:n8!#<=$7@Q8=Q8>!#:J%8>O2!#<C$bO4S8@Q8?!xH'!x<%!xH%G!#>H4!'qf$8AO1S8B!#9i+!s7%CO2S8D!xzGg029mS8E!#?n%?!#?n$8F!up$!s}&8F!s1,!v>$G!s4';!s]&!'?J$!vL&!#6W'000f2!#5w$8HQ7cf5!s3&IQ7]f8!s3&JQ7Up-0!yT$1!zG6:^S8K!yx$mQ11f2O2f1Q!zY&O4S8L!z^'g02;<S8M!zc7g02;`S8N!{#9!{>?86Q7xQ!#6b%!2/l%2S8O!{3&g02<DS8P!sh7f4O6S8QO7S8RQ2@Q7s!|SDy!#7|$<hS8S!s7${Q8OO3!|l'LQ1OO1S8TO2S8UO3Q87Q!#82&!sJ'_O2S8VO3S8W!tr&O8!}%;!#6]$i2e4__x!#J?$ei2f4__p!#6y$f!w`,!|='f!uv$Xf!z=$Y!}k$]Q6yQ1]f!#9S$S8Z!#8Z$TO2!s<&!tb$[!$$S/X!s+$e!s+$f!#R,$!ye+!%LX$S8\!z-&]!zL%8!sC%f@O!#7/$Yi2g!#7%%8!s7$g!~a-!~s%!#3,A!s\-!#30;!s+$O!#6tw!{V5Q7n!#6m'!{09!zlD87Q7w!xh&S8^!z7I!{L&{!s^+_!yKCS8`!y+$UQ1Yf0O2S8a!~t'Z!xW1S8!$BJ$4Bp!#m2$!sm$Y!wH-!#8#M!s+$!#7|<8g02=KS8c!#dI%A!#P?&!,qf,Q2FQ!'^x%B!#:O%dQ2XQ1CO1O3S8eO4g02>bS8f!sl&B!sl&!z\%4!#5C$!sv+S8gQ8eQ2Q!#Ky&f0g02@AS8h!#M4,!s-'O2S8i!vH$!#LF%!#L@+8j!#LxH7E!s96O<S8kQ!#98:8BQ!#8^H!#>ZDQ!#>UV!uZ,lQ7xQ8l!#>JB8j!#>B+m!xi-!yAm4Q2JQ5`!w~-O!$SA$CQ8e!#<K$neO8Q1WQ1AQ1GO1S8og02@lS8p!y/+6RQ1]Q8gQ7:!sj&!xY-4Q6UQ1Gg02B1S8qQ1C!sA'g02BPS8r!s9$QQ8eO3O3O2S8sO3Q6c!vR$]!z405!z44t!z{$!sQ$WQ8oQ!td+DQ6Rf0!tV08sO3i2h1z!}s$hf0Q8tg02BnS8uQ8tO!$'~%!sl/CQ6R!sA$!sm2!$93$g02COS8v!tl&!&52$S8w!2G6%27O2S8xO2!#90/!$;T+!2G['{O1S8yO2S8z!#]B'hS8{g02ClS8|!#3Z&vQ8w!#8\%}!#B|%}Q8zO2g02DGS8~!sF%!#C0&HQ7N!#B}%JQ7PO2S90!#Bu9HQ7J!#V8&JO2Q7NQ7P!s7'!s`$1!#C$$dO4S92Q90!|n'!#Bt5!1fi$93O1S94!#Bt+!s7%5O2S96!#CZ=n!sd%7O1S98!sd-!s7$9O2S9:!}zZ8`Q!#7+&Ep!$;<$!|l%!|iwQ!vD/94Q!uj+98Q9:Q!#HiBS9;O4g02DhS9<!xE&8zQ9;!s~B!#V=$!yc$9=!#V=+8y!#V='8z!#V='9>!s/'?!#V=/8y!#V=39@!#V=/8zO2S9A!#V=/9B!w^Yf:!#G'$9CQ9>!#>MvWQ87g02ETS9D!#75,MO2S9EQ17!2Gf$3!#>5&9F!#E~I{!s~%F7!t4$8Q!t+%!sy&{!sy$3S9G!#EWIQ!#?/%]f0!#DZ$9H!#]8$9I!~H$Zg02FZ!xv%O2S9J!#?G0!{>%Hp!$T'$!t#$Yi2i!#DI%!#PP$i!zw-!{OSg!sh-!#9F<5O4Q26Q8!#~O$S9Kg02G7S9L!s9%!z{C!#=1~!#=18!#Cz%!y$$27O2!#TMC!{e$27!#TM,9M!vE-!#=1l3O6!#9''Q9K!}v%9K!xl$O2Q!#ja$Ep+047Q1_!s-$f!#h[&7NQ8A!#8I%PQ8CO2S9N!#8I9NQ7PQ91Q8AQ8!#gd&!sX%O!#8A$eO4S9PQ9N!w~'!wr%!#7g;o!#7g$QO1S9R!#7g,!s7$SO2S9TQ9=Q9?Q9@Q!#3;ZQ!#34F!}uAw!xh$!#JD'9U!#IbA9VQ!#_i%f0O2S9W!#IP%9!}2&I!$89%!#9E$!|z~!|z%Q83!xk%84Q!we;9RQ!w3n8!#3LkS9!vC%!#]0FQ8;!u^'O2S9!#kL%9Z!#],08AQ93!{X%8CQ!#?L$[!{X9!{O%9OQ93Q95!{X&95!#\r&fO4S9\Q9[!vn'!vb$!{U<4!+;=$9]O1S9^!{U-!s7$_O2S9`!wHT8!~6$E!#\n,!s6$O2Q!#\e,p+04G!#\]5Q8HQ7cQ8IQ7]Q8JQ7Uf;!#<P%aQ9>!#\U;Q!#\4+!#<V:!#ZaOQ!#Z\%w!#Z\$!#ZI&!#Z0K!#Z$$!#Yx2!#Yd,f1!#YY+!#YOFp+04K!y]&b!vz%9b!s;$fC!#YD+j!#;y$2!#8,$j!zu-!#YJXi!sn-!#YVB!}~~!}~-!#BAW!#Y;Q!#6U+c!#Y;C9d!s_$aQ8X!#Y%/9e!#6W%p!$:,$!s[$!#6\~!#6\,O8Q!#Y6'E!#Q:$!#44$!#Y8+8eO4Q!#Xm'F!sK,8!#QW,9f!#Xe2Q8hQ8iQ8jQ8kQ!#3o:9^Q!#3=U!#7_;m!ui-!#7_a!#a_AO4Q!#V0'!#SO-F!#U{%9f!#U{9!#UK5p+0!-Ae-S9h!#UC:H!#UC8!#U>'9hQ8uQ9h!#U96GQ6R!sA$!#U97Q8vp+04:Q8xO2Q8{Q!#T<,!s?&!ti$i!#:5%iQ8zO2Q8~!sC'!#:>%97Q9Q!#7s$99Q!#A=$!#^$997Q99!#:5&9O2Q9QQ9S!s7'!s`$k!#:I$hO4S9lQ9j!#T;<41!#:=$mO1S9n!#:=,mO1O2S9o!#:x=!$wd$9pO1S9q!sa-p!sa%r!z^l9dQ!~J'Lp!$<S$!yd$!#B$~!#B$-!vb/9nQ!v3+9qQ9rQ!#@:BS9sO4Q9<!x`+8zQ9s!s{C!#7r~!#7rB!#R@KwQ87Q!#QxO9IQ1Uf1Q!#QU8!xL$a!#7p~!#7p5!#QJ$!wd%!#QL$tQ9L!s6'!wn~!wn/!#P3%!#7%gu!s/$!#PHJt!#4H%t!#PH&!#5-&!#c<%;Q1L!2|d$9vO2S9w!#5A6Q9!#bW%9x!su&x!#5?&!sA%!#5=&QQ9]!#5=%SQ!#F}$y!#5=9Q!sI$kQ9]Q9_!#55&_!#HU&iO4S9zQ9y!wa'!wU$!#4[<3!#4[${O1S9|!#4[,{!#4[$}!#At~!#Ats!#zl09vO2O3S9~!#B2&:0!#B2C:!#GS$!#t=&1]f!sn%S:!${M0XS:!'2g$4Mp!$KW$!sm$!#6x~!#6x/!xP:9|Q9}!#6xD:4O4Q9<!zA&8zQ:4!syC!#6v~!#6vj9~!#6vXQ:2!#6w9M!#<E~!#<E9!#aC&9!#aC%:5Q9L!s4%!wkC!#58O:5!#4A$:5!#58%g02G`!&tA$4<p+04;p+049p+047p+046p+045p!$QS&!$QN+:!$xDK?!$yy+4;O3p!$]G&3p+03JO>S:!%pf$!t[$I:Q:6O1g02JN!t0$!$li/4=!#7/%=Q1LQ29O1S:!#bg$5QO3S:8p!%ZJ$g02KiS:9Q!s8&!s=%3g02M?!#FI%L!sL$NZS::!s8'!s=%!,KH<4BO4O1Q11Q6cQ1!$U5=CO5S:;Q10!$VB&!$V37C!sg=DO5O5!s];f0O5O3i2k1g!{:$kQ6s!t4=BQ:;O5O!'A86!u_=!+Ua$:;O5g02P!wt$C!#J-&!$Xb'B!s=%!$Xb:B!$Xb8!t\$5O3S:<eQ:<g!$sb$WQ11f1!3$]$:=!s6+!to<DO4O1S:>O3S:?!#;V%:>!%+Y$eQ:=Q:?!#=T%@g02Q]S:!'^h/4!1of$S:AO2S:BQ1jQ17!35t&!37$$:CO1S:Dg02S:S:EQ:DQ27g02S]S:F!s4%O2O3S:GO2S:HO2Q1@!u-$@f!'Iy&!#|y'!1er$S:!'H-$S:JO2S:K!%6'&!#?K%:A!{M$WQ!'`c'26f!&2x$O2S:LQ!sX+h!ug$!sL,Q:A!sM+MO!3AM%Q:BO2S:Ng02TPS:OQ:Ag02V5S:PQ:AQ!$UE846!sl%Q!s@5!t-&R!#jH%:Q:QO1S:S!s1$RO1S:TO2S:U!#@O8:QQ:!#NU&:SO2Q:RQ:T!s7'T!#@W%20O4Q:U!#N`=9!tT%VO1!#@E+:VO1O2!#@}=:!s[%W!s[0W!s[$!#;%~!#;%N!#AAD!$?198_!#vwE!#vl,?O3S:X!#;s&7O8!#;wL!$<x%:Y!#9E+1]f!'A\$S:!#h:%:ZQ!-V#$!#e<-!#<L-Tp!$c%&jO!$Lu$!#<Q~!#<Q-2O2!#4p%!|I/N!|I&Q:MO3eg02WNS:[g02X6S:\Q:Bg02XbS:]Q:D!|e$GO3S:^O3S:_g02YMS:`Q:BQ:G!t,-:_Q:MQ1@eO3g02ZlS:a!$hc\H!$hc:G!sD%!#7#:G!$hcQH!$hc1H!ww%!t4$Fp!$+7%4Dp+04Cp!#8N&Ap+04@p+04?p+04>p+04=p!#?-&:p!#?3&<p+048p!#?=9!$ijT!%#}K!$hc:!&I\%!$h`34!&sH'2S:bp!uO/!&F{,=!$hA+DO2S:!/Jn&:IO2S:!'Zl+4CO2S:e!$hb%EO1p!'&u/1p!&1s&!%#L$!#:B/!1wJ%:fO2S:gp+02a!$he2:f!#a%+O2S:hp!&>4&!$ld:!%#h3!$hh$I!$hh%E!$hh%Q!$hh&Q:EQ1t!3Kc&!3J{1!s2+N!s/:!s2$!#<8$i!#<D$jO1S:k!$}$3:l!s95mQ:FQ1tQ:m!#<W$ng02\KS:oQ:\!te$r!$~B&N!3RD$:pO1S:qO1S:r!sb$!sG$!t%$2O3!sY-NQ1:O1S:sO1S:t!sQ-k!sQ'GO4S:u!sS$!sP$vQ1vg02]7S:w!~?$!s+?g02]d!3M3$:xQ6UQ!'f~$MO2Q:x!$=:%!s8$mO2S:y!s;13=O2S:z!sv'!sf,3cO2S:{!sT$S:|!sY-4?O2S:}!tW1!tG-a!tG0!zJ,O2!t46_O2S:~!t4%;0O4!ti/IO2S;1!um7!t<-e!t<&S;2!t?&:d!t88aO2S;3!sR&!t60EO2S;5!t08Q:h!ve335O2S;6!tY6U!tY+7O4!uA$2A!x%=!s_-i!s_+8!tE'cO2S;9!u=6bO2S;:!sU&;!w]/>O2S;<!u=925!t1+=!sr,9O2S;>!t_6Y!sT+?!wY,Q:b!vw,!vJ8g!xh1:e!wO8`O2S;@!t-&A!vx/AO2S;B!t':K!wO41O2S;C!u56Q!u5+D!wO%O4p!%4h-!%1A'NQ!3Vl/;E!#4C7O7Q6sQ1AQ1uO1S;F!t7$uQ:nO2S;GO2Q1WQ;Fg02^QS;HQ2CQ2?O2Q;GO3dQ6s!$gi$_SS;!{7$JQ!$g|&`3S;KQ:nO1Q;I!sR&1AQ13g02a3S;LQ1!td$MO1S;NQ6UQ;MQ2GQ!s?$Q:uQ:vO4O2S;O!tR&Ng02a_S;P!s{&O!$h{$bPS;QQ1@!#32$clS;RQ1HQ1v!z[=!wH6p+!+KZ$!wJ02!uz$S!w_2!zH$T!xi6dO2S;U!wb&V!z{/@O2S;W!tG<b!#3Z6FO1O2Q;A!#3<0JO2S;X!u?Bf!y8+Y!sy'!y1$8!3gO$!|g03FO2S;Z!zU9!#;e-!$Z{&20O2S;[!#;r-!zz46O2S;\!th6V!th+]!zx%S;^!#3NJj!sb+_!tm/!#6~$2O2S;`Q:|O4Q!#7d'!~l/:O2S;a!s}6Z!s}+b!t_%c!us3!#@\'!'+/+O2S;d!t~>!sc&;[!v;,;9Q;!t-$e!tc,BO2S;f!sh8f!w,$g!ti&h!sZ,!tJ$i!u?6R!u?+j!~v/JQ!~W%!''O%3!''O-2i2l1tpB012lQ:[Q:\Q:dQ:^O3Q:Kf0O5!#UL'e4S;kQ:K!#6j$!#TL3!y9%8!-,5$S;l!#{~$;mO2S;!'&C&IS;o!sv%!s[,:!%es&25O2S;!2u5$;qQ!sP8!#Bw%;rQ;o!#Td%;r!~{%!s1$Q;rO3eQ;qg02fPS;sQ24Q:J!#Ji$!x;0!#6n$!t=%g02h6S;tQ:J!s8%6Q:[g02iZS;u!uh&3S;vg02jFS;w!u{'!#Kf';vQ;r!#Kf$Q!#Ka^!'77:4H!sD%!#Ka:!'77Q4!'7714I!$HP+!#KfU!#cn+:p!#Ku&9p!#Kf~!#Kf8!#Ka9!~g&!#3k,;cQ!}q+;eQ!}5:!}w'lO2S;x!}z+iQ!|kJ!#Ia<N!#Ia68!#Iy9m!#I8';yO1S;z!#IP3;{!s95|!#Ic%;!$~k$;}g02kdS;~Q;u!#I0%!#IK-!si$!#IK+!sA0z!#If3mO1S<0!sI&<0!t0$<1O4S<2Q:v!#<f+!w:V;n!w/>!#@l2!#@o$=O1S<!3s2+2S<4!#5C9Q6sQ!#@l';}O2S<5!#@l&Q!#@g$;EO2Q<5O3dQ!#@W&Q;KQ;}!#@R-!#@:4!uo$O4O2S<6!#@:&Q;P!s^%<6!su$!#@0%Q!#@'[O!#@'3o!#<e3?O2S<7!sc53eO2S<8!#8l$<9!#@$-AO2S<:!tD<c!#@$6!&l+$;4!#@$0KO2S<;!u<B!#Gj1!#TP-!,&8$S<<!#;y$!#NR-3GO2S<=!yK9!#@24!,&J%<>!#@2?7O!#I552W!sN&!#@+%<?!#@+Jk!uP6p+04!13J$<@Q;VO4S<AQ!#D6'!#@+-;O2S<B!s}6[!#=k&<C!t_%D!um3!#@+'B!#@+-<E!t~>!sc&<>!#@+,`Q;;O4S<F!tc,CO2S<G!t|'!#?i,3O2S<H!t|6S!t|+I!}s/KQ!}L%G!}L&!,-,-2!#?d+;uQ;xQ25O3Q;n!#?d/lPS<JQ;ng02mmS<K!#mw%:CO1S<LO1S<MQ:EQ<MQ1YQ:F!s/%!#4H$NO2S<O!#@B+A!#VJ$<P!$m-$Q<P!$<@+Sf0!$ll1@g02nUS<QQ1BQ1?g02o@S<R!s1&iS<SQ1Bg030GS<Tf0O1O4S<UO3S<VO2S<WQ2Ai2m2bs!%qt$S00021112m00!t-'31GQ8dO1S<XO2S<Y!#Ad'<Z!#A:2;mQ<O!wz$<Zg032YS<[Q;lQ24Q1Y!%qe%1Q;m!sR&!uy%!$@&+26Q<<!$?},<\!#p3%!v'8!+&T%f!|Y$]!v6-!uL$!uF6!u1+hQ4`Q8o!uW$GQ8eO2S<^Q8o!t92f0!sq@i2n1o!sv$n!u~&<X!x3&<PQ;g!t>,IQ6sQ<PQ<Y!#6|$!s1$!sE$eQ!x$'Q!w{$Q!wv$Q<TQ8e!wr%_O3g033<!wI$O6!xz-!|3'\O2S<`!uv,f?O6Q1]Q<\!w#$!%lw'!'q12!#:l$!wv&;t!x'+6g034\S<a!sJ%Q<Q!zm$?Q<NO3S<bO3S<cg035AS<d!sG$M!sA$!#EF$<Pg036aS<e!tv&RQ<c!$yG+GQ<V!v2$mS<fO5S<!vE%e!v5'g!v8$P!#F%bJO4S<hO1S<i!#F/6I!sJ%!#F/:!,?^Q4!,?^14J!$Mt+!#F4U=p!#F4/>p!#jy/!#F4~!#F40!#F/8S<j!#6V%!#9q-<DQ!#7w'<FQ!#7;'!#7}1<`!#7u&<HQ!#7%$S<k!#7+C!#F&98!#Em9!s%':q!#EP3<!#hH4<!#hH&<!#hH$<ng038AS<og038mS<pQ80!#E5+!#7t$q!#EX+<!#h@%S<r!#Ev2:rO2O3Q<NO5S<s!#ES/!#=N4!#<h1<YQ!#<@$Q<EQ!vB%S<t!vE%!#E@2NQ!#E8+S<uO2S<v!#:m9S<w!#E>/<nO2S<x!#E>1<4O2Q<x!#E>2<n!#E>As!#E>'y!#E>-!s^$<yO3dg039YS<zQ2!-4-'!to%!#3t$<`Q<bO3!#35'<f!#6R%;RQ13g03;<S<{Q1EO2S<|Q2GQ!s4$g03;eS<}g03<NS<~!w`$@Q<rf0!#?K6!s+5!#>`,P!#Bf30O2S=0!s;2@O2S=1!sf53fO2S=!#?K%=3!#FH-BO2S=4!tG<d!#FH6!'-a$;;!#FH0LO2S=5!u?Bh!#FH<!2T9$S=6O2S=7O2Q!#aC/3HO2S=8!t#8!#FK5!2TX%=9!#FK?8O2S=:!tu6X!#FN0=;!#FNJl!#FN9GO2O2S=<Q<9O4S==Q!#J\'!#FN-<O2S=!#kB6\!#DP&=!#kB-!#FK4C!#FK-=!t{?!sc&=9!v5,<@!#J^1DO2S=A!w9E=6!w+@4O2S=!#Ht6T!w+-S=C!s/$5p+02L!}0'!+O5&:vO2S=DO3p!+4A$A!sN$3TO!/}c&S!#P1%<wO2S=Ef0g03=>S=FQ=EO1O;!#=N%<jQ!#4]&!#4;9!#7|<!s55!#W'9!%wT+S=G!#8$2!s$3S=H!#88%=HO2O3S=Ig03>YS=Jg03?ES=K!#7g%!#8,-!s~$!#V_,Y!sA,6!#W=-7Q:iO1S=L!#UX21<!tQ/MQ:FQ=LQ=M!tQ%NO4S=O!#8i%!vO'7~!#HG$@7S=Pg03@US=Q!wl$!+BG'YO2S=RO3O1S=S!#8_5!vY3NQ2:O1S=TO1S=U!v95VO2S=W!so4!u>-2<O1S=XO1S=YO1S=Z!sc,[O2S=\n01!&2+&000S=]!#9y9!#9v/=IO2S=^!#9v2vO2Q=^!#9v2=I!#9v@!vg$O!{k$_!#9v-!s^$=_!#9v$ABS=`Q!#X84!#4$4!#3B1<YQ!~r&=@Q!|R%S=a!|S$f0!|<'!|:$!#i70o1y!|G$o!xF%Q=PQ!x<'g03B^S=bO3O1!}?'vQ<QQ=LQ1?Q=NO3O3!s?,=DO3!w+-101Q=]g03CCS=cQ=SQ<uQ=VQ=[Q:v!y{$N!$;z%=VO2!s1'[O2O9O4!#Ky&JQ=bQ<KQ!#QW+!xk'!4Qg$S=dO1S=e!#Ql%=e!zv%fO2S=g!#k07x!$%|$=hO2S=i!#P<'=j!#P<21YQ=!-R6$=j!#jM%=i!#jM'=iQ=iO3!0F62Q=RO2S=k!sa';t!sn+6!#TR%=b!#Kz+=fO3O3S=lg03DcS=m!sD$M!s>%!#j?&=lQ=i!#j?eK!#j?:J!sD%!#K6:J!#K6QK!#K61K!#K6$!t4$!#K;T!$7++<p!#KJ&!$761!#K;~!#K;'!#j?9!|q&Q=\!|r8!$3yE!#J:6!s%2=d!#5c-n!#5v4o!s95p!#9D&p!{y%qg03FBS=r!#i;+!#9?/o!#9?;!t?$2O3Q=fO4S=!#JH0!#4FC!#>d$=iO2S=t!#4Q3!v[%!#8o4!#7f+O2S=u!#4n9!#7R0qO2S=v!#7R1=\O2Q=v!#7R3q!#7RA!#JJ'=w!#7R/qO1Q=w!#hbV;DQ;C!#ad%!#A;53gO2S=x!#Cd%y!#Hi-CO2S=!$6D&!$48'!#HQ$I!$5Q$|!#HQ0MO2S={!tM18!#C71p+04G!#H9%!s'$}O2Q<9O4Q!$5m2!#H+<G!#H+%~!#C~6;>Q!$2@$O4S>0!#G_A!$91%S>1!t;/p!$DC$O2S>2Q=3O4S>3Q!#Kl';=Q;g!vh52]!#GK&>4!#GK?D!#GK->!#Kx>!#GK&~!uT,=<!#K^$!$8&:!#G>/|!v>86Q!$7r$S>6!{r'MQ!{S%I!{S&U!#fi5=lQ=i!#f^+Q<JQ=7Q!#e{1EO1S>7Q7~Q>7g03FnS>8!#^1%Uf0Q2T!v6&Eg03GnS>9!s@&g03I2S>:Q2T!vG$tg03IoS>;!z--!$yQ$>!0,n$2@!t;&=!#>:/!#ev$EQ!t#&!$~D$!yI%7:Q2P!s%~!s%~!s%~!s%a!#GZ'S>>!#8Z2!s$;S>?!sKE!s$~!s$VS>@O1S>AO2O1S>Bg03JWS>C!zZ/S>DO3S>EO!&d6&IS>F!#Cb2=6!#h$&>FQ<[p!#Vt%!#lu-=6!sO&!#lu/=|!#lb%!|j'Q!|e+VQ<]!|f-!{`&!s<$!|]-Q!|X+J!uI$2O2!|U$!|M@V!|M,HQ!ut%Q!ul+!sn$S>GO3S>HO2S>I!#m^-1GQ>DQ1G!u&;!#8\-!+#`$S>JO2S>K!uB7>K!4|B%!t}4!tD+LQ4`Q7~Q80Q7~!tD/f!uJ3>KQ!u+%L!sw@IQ6s!#3P-=}Q!xQ%M!#H[%EQ>EQ>M!wj&EQ>HQ1E!tH&!t@$f0O2!tJ0W!vn,I!vn4K!w^$3!yV+nQ6s!vS$IO2Q>L!#no,!#6P+Q=}!vM$g03Ki!s;'!#;g%FQ2Ng03MMS>!&FH&<i!%4s$!,~E'TQ!%cg%Tg03NdS>O!#HW7p!&KW$S>P!#6y$!,}J%!#;r+:!s~/!s>&g03P;S>QQ<hO1!sF-!t\'g03QQS>R!#ng9!sX9RhS>S!sXE!tj+!&b$3!4j'$g03T=S>T!sp;3!u$;UTS>U!u$PVkS>V!u$N!$ew%!s>78!t09XBS>W!t0F!x^0Q!%i=%TQ!xC$!xE,>!'Tp+45!seDU!se3!t~/7!t~6p+044!s>:3!uV9Y[S>X!w:P[3S>Y!sXMp!%92%!ua0p!&FH%!uM56!si6!-,U8!t>'S>Z!vd?>>!vd6=!/rF/S>[O3!s$SS>\Q>@Q>ZQ2TQ=}p+020!$NM%2NO1Q6U!u9$ZO2S>]!#5'%!sA%g03\NQ!se$O2Q>]O3eQ6sQ5\Q2TO2S>^Q1W!s4%g03]fS>_Q>ZO1!sM&1@Q>B!#WX+}Q>BO3eO<O6Q><g03_<!#C[/!#;7$|!#},A=7!#},/!#<8&6!#[N%=7Q<bO3S>`Q<d!s4$!#|m->7g03`Z!$%Y'>`!{`$!#;e6H!#;e'5S>a!#7e/T!#7e+F!#7e3H!#7e&S>b!#}P%>7Q>aQ>bQ>7!#Y:bL!#Y::K!sD%!#Y::K!#Y:QL!#Y:1!#`R$!t4%!#Y?T!|=$!#Y?+@p!$Dg4!#Y?~!#Y?'!$DS?!#P14!#OR1=tQ!#O7%>5Q!#MI$S>c!#ML?!#l3?!#Yc7!#l<1N!#}=,S>dO1!s$AS>e!#Ym%>!#bh$>fg03b;g03bg!#|n&!$e{,!sx$!$Cf/:pO1S>g!sI&>g!#}9&4S>h!#Yo%!uj'!}O&!#l>0=YO1S>i!t_,jO2S>k!v<'Q>E!#|\,>l!#Y8/>fO2S>m!#Y82uO2Q>m!#Y82>f!#Y8@!t}$O4O2S>n!#Y8-!s^$>n!#id$cS!#|Y1U!#3M&}!#|Y%TQ><Q>EQ1EQ;RQ!#|D,Q<}!#VN<!yI%jQ;i!#Sq%f!#U}43hO2S>o!#V$%p!#Yg-DO2S>q!sm'!$Zc'!#H='!#z1$!#Yg-NO2S>r!tM1!$Xu&>KO!#Wc$Q!$\$2!#YO<!+HI%>s!#V77aQ!$X{$!$g'C!$^{%S>t!t8/p!$R-$O2Q=yO4Q!#\I+!|r$!vG42^!#wE,!u$3!#YC'!+Kz+O!$fF?!s`%>s!uE,>!#\e&!$^DE>J!v/8\Q!$]g&!#Y=$N!y]'uQ!#x{&JQ2AO5f0!#xx3>lO2S>uf0Q=FQ>uO1O;g03e7S>vQ12!#=8$>\O2!s3+!%'o%7O2S>wg03fNS>x!sD'!x'$f0Q7:g03gcf0!}<%yQ:7O5g03i>!#;C%W!wL$f1p+022!sA$j\S>z!%#v'!wk&!s3$!#Kp%!#Y/U>@O!#4aC{O1S>|O!'Ay$O2O1f0!tT0J!tT/JQ!sQ-S>}eQ>}g03l0!uM&Y!#=2+K!#=2%S>~Q>N!|M&M!tB$?0fmQ6fg03m!'Ar&!t9$Kf3Q>@!#CTBN!#CT%?1Q>_Q?!,MT$24!#B14?1!y:$!#Ah$>_Q?1O1O2O:O7!+>@$!#?6%YQ>~g03o5S?2!su$O3O2g040L!tj&Zp+04Lf4!tjFO!tj'3!uj,N!uj%!zX$5!tt6!-p/$>^Q6fO;!-M2$!th&Z!vl,L!#@x&?2Q?4O1!%>{$Lg041jS?5!tk%?4O3O4Q!zx-?5f5!u,'!t[$O!xe$3!{6->wQ!z~1Nf0Q!zp&!wk$43C!s`$Q:7Q1|O3S?6eQ?6!{o&!#Ab;SO4O1S?7!#EX%1f@Q?7O3S?8eQ?8Q8h!%0G'p+04Q!uV$S?!&d~$!s>/1|O2S?:O2Q7>!#C7&JQ11f!&,:$S!s4%Q11g044WQ1Jf1f0O2!'Az%!$FB$SS?;!sz$Y!u+&1YO2S?<Q?9Q?:g0455S?=!t+'!s%/]!t80!s19]!sS&!t%$g045[!t_+6>Q1]!t_&4O2i2p1m!s]$pi2q1!,4X$qS?>!ua$!uf%!sl$!s1$O2S??Q>AQ1|g046bS?@!%9F%!s%%7:Q7:!tc:5\!u`&7:f0O!0=E&SS?AQ>@Q1|!u~'|O2O<S?BOBO<Q77!~X0!tO$C!~[,Q!~[$S?D!&a{$?E!#G-$!sI1:7!~~,?Fg047GS?GQ?CQ?E!sQ2!t}-:7O1S?HO2S?I!sd$g0480S?J!s_$CQ6sp-0Q?C!yc$!s1%Q?CO3eO3!y,>?;Q?DQ?IQ!xJ_!wc0??Q>|Q?HQ!wQN?AQ>{Q:7Q>wO<S?KOBQ1[Q1[!wI'!vj$L!|3%!s@%O3eS?MO<O6f6O4Q?F!%@2:!$X,$?!33r4!$8w%?OO!%@2&?NO1S?P!s1$OO1S?!xL$R!%@28?NQ?!&<v&?PO2Q?OQ?!zY&Q?Q!%@2&@O4Q?R!%@2=!2Mi$?S!%?U-?SO1S?T!%@5?J!s^%U!s^0UO!%@5n!&=+,dp!#^z$pB!%<q~!%<q0i2r3HB!%x{$rO4i2s7heq_hv!s9%s!#5[/P!#8K$2Q4`!#UE$!wy$!/6G$!sG$R!#6<%V!~M+!&mC%012q!#7OBT!#7O$W!#7O'AQ?WO3S?XeQ?X!#7O&]Q!t+$Q2TO1S?YO2S?!%@n$!tW2!#7U$[!$<Y$?\!sI%!}YAZQ?\!}YbQ?VQ?[!~FfR!u<%!#7''RO2S?]!#7'$Q?BOBQ?YQ:v!~^R2TQ:v!#Dh&!v7$^O<!~f+?L!#6z%!xa$?V!#;I'?!~y$_!v]A!#:u$?<Q?V!wK,!sK-|O1S?`O2!v;m!v-%?`!v-$O<f1O4Q?_!#942SO2S?!%b#$!td$S!#94%b!#5H%!/m-%!sI1!#94/dQ?GQ?aQ?c!sL2!#8w$e!yr%?J!sJ$a!#8r&a!#8r+aQ?a!#8rFbQ?e!v=f!#A,$!yR,SO2!#8|&!#8C+!#7~%8O4Q?d!#7~:!$%'$?fQ?S!#7g+fO1S?gQ?TO2S?h!#7_9fQ?g!#7N&gO2Q?SQ?!%Pk&?!%Pk'BO4Q?h!#7_=K!tO%i!#7#/iO!%Pk@!2FS$?j!s[0jO!%Pk~!%PkR!&3EE7{!%j^%:vO2O3Q7xQ!%P4+!%P0IJQ1]Q8Z!si$!&}M,!%Oc-fp+04;!#9k~!#9k4!s+$ri2t4dHa!#9_$t!&40%!#9g$]Q?9Q?Y!u'&!2Z>$C!#e3+SO1O1!#Bz$V!s906!sd,7:!s\&?2!#K<+!sL%1O2!#:9'S?keQ?k!zX'VO2Q>z!#A:%?VQ?[O3O1Q2@!,W`$?lQ1A!s1$g049o!~g&T!#;<%m!tC9V!tC,S?n!sW$g04;MQ6U!~9$|!#xe%!&^a$^O1S?o!$-P%1!tJ&1O1Q?lO5S?pf3f2Q8|!tq'm!tR+!#;7$q!+0f-1]Q?mQ?nO2S?r!sO+?oO2O3S?sQ1IQ6d!s+&6dO2S?tO2S?u!&pm$|Q?sQ?ug04<bS?v!sw,!yd%]Q?q!#9;%w!tS,]Q1|!zp%2S?xQ6iQ!#4r,f0!sA$!zb$l!ti$qf1O6g04=@S?!{\$?xQ?w!$%B%T!sr&3O4O6Q8|Q6dQ?tQ6f!s2&6dQ6fQ6f!#Yi&g04=\S?z!u]&mQ?rQ?pO4eO7g04?0!v'%!sD&p!#QW0!#qF+Up!'It%!#q2&p+045!#w$,p+046!s627!s628!s629!s62:!s62;!s62<!s62=O!-zj@!#[]21oO2!#SU,Q!#^a-!-V3&!#Se$1oO5!#BxB!2SB$?{!#Bx'GQ?{O3S?|eQ?|!#>q&!#BZ&X!{u&}!{u9!$AI%S?~!{x$@0O2S@!#KE%@!#CL0!+>u$Q@0!}c'@!#<0A@1!sc/?`O2S@4!sM/@0O1S@5!#?lcQ?}Q@4!#=BeX!ty%!#=B'XO2!#@c,Q@0Q@!we'@!%-#%11!s=%O3e!#=d/f6O4Q@3!#CH+!u~%Y!wU%@6O!#Wx0Y!#S{$2S@7!#C_I@!#g=&YQ!#COiY!st%!ut+Y!ut0O<f8O4Q@7!#CY2ZO2S@!&dK$!t^$Z!#CY$@9!y<&!,l2%!sI1:7O2S@;!#C\&@<Q?GQ@8Q@:!sO2?HO2S@=!#C\'@8Q@8!#C\%@8!#C\'!s=$!#C\E@9Q@=!vJfZ!tl%!vJ+!u{$>!#C_;?O4Q@<!#C_:!2H?$@?!s@5P!s@%@!#Cv'@?O1S@A!s1$@O1S@BO2S@C!#C~8@?Q@A!zn'AO2Q@@Q@B!s7'B!#C~&IO4Q@C!#C~=!21`$@D!#CI-@DO1S@E!#D%?S!s^%F!s^0!%Lr$!sU&!#4;0b!#=2&S@G!sZ0G!#D]VfIQ6dQ7Wf2f0f!#^&&JQ7WQ7fpB112Jf3Q7hO1Q7cfL!sR&7!sR4`!sR%Q8JQ7]fO!sN&<!sN4Z!sz&=!sz&UfR!sR&A!sR39A!sR&B!sR%9!zp+1Q2FQ7lg04@Hg04A4S@H!#aj$A]S@I!sG$SO2Q!s<$Q!s7&RO2!s1'QO2O3O3g04BFO2!#G<&O3!#G>'!'1/$!s+0!&c$$f3Q!'1K-3O2f3!'1K+O4f2!s4,!'1e-!&j+_!#H&%!#@\$mO2S@J!&j/&oO2S@K!#H8$!&O#'!%rmAg04C2S@L!tW[8OQ8V!tA%@J!&eS'!&`FD!'3B'S@M!ts-!tW]!'2`2yO2O3S@NQ!v0'!t@+!uMJ!#L&%7O2S@O!uX&N!%u;M!s+$ei2u4__x!$@Q$!t/$!#6g+]f2!w{$!&yI$e!s:,_O2f!&^K$!&Xq$S@P!sH-!sK&yO2S@Q!sg%!&^x%1]f3!#UP$@QO!%v-7!&YM,uf0p+05!s'$6!#B;'53O2p!%N'+!'DT$!#Ml-gi2v2z!'E6$v!s+$!#MN$_!s8-!#Ml$^!s8-!#N>-v!s2-!#NJGi2w5cstr!w1%w!s+$!#NYA!s+$ti2x4dHl!#N_$x!s+$sg04CVp+04WQ:7!#E,/!2xD&Q1oO4S@ReQ@Rg04D!$Dw&fQ?}Q?~Q:v!s]0!2n<'@S!x>$Q?^g04FHS@!&wc&?}O2S@UQ1IQ@2Q!#IU$XQ?}Q@1Q?pO4S@VO2S@Wf3O3Q@TQ@2Q@Vg04FcQ@UQ!s>%O3!#{%$Bg04G!#BW$Q:7Q@SQ1o!#K+$f0Q81O8O>!#uP/fQ6RQ?}O1Q?~O3Q@Sf2O4!#GUB\O4O1S@X!#GU'IQ@XO3S@YeQ@Y!#GU2Z!#B~%Z!#GU8\!#GU%@[!#GU$\O2S@]!#cx4!-p0$Q@\!#GR'^!#?~A]!sc/!#GR$_!sM/@\O1S@!#CodQ@ZQ@_!#A8l@>!#GH/\Q@`!#?G&`!#GH+\Q@`!#GH38O4Q@^!#GH2[!wH&a!#GH1!2\T&S@b!#GHJa!sa+!#GHi[!st%!#C|'[!#GH2:O4Q@b!#GH2!y<$c!y7%!s6$!#GH%d!y2&!3>[%!sI1!#c{-@fQ?GQ@cQ@e!sL2!#GE$g!#GE+cQ@c!#GE&c!#GE+cQ@c!#GEFdQ@g!vGf\!tl%!vG+\!#c{=AO4Q@f!#GB:Q!uw%hQ@D!#G'+hO1S@iQ@EO2S@!&]P9@hQ@i!zI'iO2Q@DQ@E!s7'E!#F{&KO4Q@!&]J>T!tO%k!#Eg/k!#c{A!29o$@l!s[0l!#Fx<d!#Fx+m!sZ0m!#dWn!&nw%!#dZ=!#@A9!&5r99U!#@[GwQ@OO3S@nQ7xQ@n!#?]'Q!'M{93O6S@o!'%-<!z'$!#?y$!&qB'eQ1IQ9!'%I$]f0!#@y%pQ@pO2O2!#HM$!#>r'ff0Q6ep+050!#eAw!#=lM!s+$!#=d%!u<&1Jp!#T;'O!$5|,Y!uK&qQ@qO2O2Q6eO2S@reQ@reg04HWQ!&IF4YQ@q!&I4&@s!sm+3eg04InQ!s9/S@teQ@tg04KA!sp6ZQ@;!sp+up!$HX&hQ@ZQ@[!sH%?pf5fLg04L]Q!sJ$4Z!$2>$!#=i'7O:Q:9!sC%3h!#=n%hQ6RQ@ZO1Q@[!#L,%N6!#@7%i!s'$!sG$aO1S@v!|F0]!#<~&wfLO6Q!&K1'i!t$&iQ@vQ@wO3O3!s8&j!$5T+\!$5T,!sx+^!}@&3Q1Eg04OR!t5$p!#5&&Zp!#[m&Wp+04Vp+04Up!#rE&!sS$!2_]K4`O4S@x!+@#$@y!t2$O3S@zp!$,1&Tp+03kf0fPg004fQ1!+AAC@yO3O1S@{Q1]Q@{!+@w/!sB$2O4!xE0!#?[&]Q1_O2O4S@|!+>z'@|Q!6bZ1!tr&!&nO&!tP'@xO1S@}!s|$!+C4e!2XN&S@~!uD$A0Q1]QA0!uD1~!uD2f0Q9HO4!$e8%KQ6s!tX/Q@}!v1$}!u^&!#J8$!uq$4O6O3fhp!$Q@'f2f1fAp+03oOH!&Tj%!xqR!x3/f0O>f5!#FH$f!#f|0!/-V&!#ih2h!#ih1>!#hP1?!s62!2Kz14!2B;14!2B;14!23c14!2&%14!2&%14!2Z2D!$XO^d!$XO:c!sD%!$XO:c!$XOQd!$XO1d!#vs$!sB$bp+04ap+04`p+04!tM$^p!xg0!#5;$p!#7C&!xl2!y$$!#^5$p!xv'!xn$Pp+04Op+04Np!&^<%4Lp!$Yo\@p!$Yt0!$XO?!s+;;8Q;1!%G11YO2SA!%N_,:}!$OO$A2!$Q~-[O2SA3!$Ml2:z!sR&4!$R7/aO!&;K74;O2SA5!$Og+<8!$OE8;B!s}&6!$Nv1p+04_!#vd$A!&J}%!t34=O2SA!%p0%A9O4Q;3!$OsD!t%'20O2SA:!%JZ?QO2SA;!t|-!%0Y$SA<!$SOH!uw%SA=Q!$SO1`O2O2SA!%N',;<!sR&?!wR/ZO2SA!xA+!$Sp0;6!sX&A!$Si?!+ut/!tu8!s`/A:!u}2!u&,_!wL:<O2SA!x5'C!v]/]O2SAD!wYEA7!wL7={Q>1!#yc&SAEp+02eQ!$]+$aQ2Af2!%MLS8!sD:!s;4<L!#>d%1SAF!s1'O1SA!%MhDA!%Mh&A!%Mh$AIQ=Jg04Q8SAJ!$`A%!$`9'1LQA!%Mc0!%;e-AFO1SAK!sD'!%M^-:j!t='L!%MT%AL!t=%MO4SAN!$a+%!vT'!%H4%Q!w:$!}o'Q=iO3SAO!$aJ8!s%,8Q=T!u_7PO2SAQ!sd4NQ!$b$,ARO2SAS!%Lv1AT!x35!%<G1AIO2SAUO!$b50>kO2QAU!$b52A!%LsA!v-$O4O2SAVO!$b5,!s^$AVO3dQ!%Ln7!s+;;_Q;X!#321!}a$W!}U-W!{y&X!~//\O2SAY!{y3;T!}$0!#p:'2QA!%cv$=!}q:;f!t3&ZQ!#6=4!2h_$SA!&:-$A?O4Q;:!}DE!sc'!#5w$\!#5w?!xL$]!t^-i!#8A'!#5tDZ!u2&^!#3p2a!u#%2O4Q!#:#'!#5S2\!t7+!#5P;]!#5PP\!uV,A>QA!&&P-3^O2SA_!vZEA!&AY7>rQ>tO!$bH,!,#r$2bQ2Af3!%<[3!%Rs&AO!$bo%>k!%R^+AMO!%R^+>k!%R^6ATQ=cQAOQ>jQAPQAR!%RY%AM!#Xk%!}p%!#`U&AR!%R\%AOQ7~Q6sQ7~f!xj$a!|p&!#3>-b!#3>%f0O3!%0z%!sH2d!sH/!+J&^h!#Dd:g!sD%!#Dd:g!#DdQh!#Dd1h!#Dd$!t4$fp+04ep!$OU&!#DxE!#Ds1\p!#Jk9!#Dx~+04A!+J&<!}J<!s+$>1Q=!&Xr$Q!#=R+xQ=!#D-&b!#4}-_O2SAc!sL&!#CJ+!xv$e!#4o$2O!$oZ/iO2SA!&Gl0!#AU0!#4-%!2]f$SAe!#?\0<!&U~$!#E$5!#4y<!2]y%Af!#4y?UO2SAgQ!#B+$!#4kD!#H&$SAh!#4k2d!u#1=4!sO&i!vV/^O2SA!%y'&!#512>!sX&k!#54?`!#54PfO!#C^:!1UJ$AX!#GfIAe!ve7A;Q!#G;&!#59$i!#4s$f1QAQQ!#>?2!#?{$2Af6!#5S,3i2y2K!+s#$yf1!#3`5c!#@B'lQ80O3!#4o%!%fb/!s%~!s%N!748D!s$eSAm!#q6'Am!%07&!|n$nO3SAodSApQA!&Mk$1QAn!vJ$!&ZG$4QjSAq!sZ&!v{%fO1!#}s$SAr!v|$pB012hf1QAm!,$C&7~Q!s\2!~C&mO2SAs!w[%!#85+!sW&!$i?$SAt!sF&WQ11!+uu$SAu!'r2%Av!s>&1f0O3SAw!sd,2f1O2SAx!sd$SAy!'[~%Ay!sX&3f2O3SAz!s>%g04RG!t@%f1n20!z6'1!,09&!uM$p!s+$qSA{!t}&Av!z6$p!s+$qSA|!,7g+!u^$gO!tS$}QAm!u/%~!w@'}QAmO3SB0Q6g!#;5_!/Wt:4j!sD%!#;5:!/WtQ4!/Wt14!/Wt$!t4%ip+04hp!#;DM!#Y91!u#$!#;I1!#;D~!#;D'!&0h9B1!&HFM!&$`3PO2SB!$~m&!#5l2!tO$O2SB!&kH%B!#;--4bO2SB!%ZD3=A!sR&!#;q0h!|T%i!#;q0lO2SB7!ty:!#XE%B!%_G6!/Y_$SB9!#:%0>q!sZ&:O4Q>o!#89D!st'20O2SB;!#<,?XO2SB<!to-!&l?%B=!#<>G=!#Xy%B>!#:=2gO2SB?O2SB!wG7EO2SB!vs'B!wG/aO2SB!&ji&!#<Q1=!#<Q%BD!#<Q?c!#<QOB;!#<Q;!#<k$AbO4Q;U!w>EB!&+f@TO2SBE!uD-!#Ys%BF!#<o&SBGp+02lQAQp+02hQ2Af9!#<Y-p+04?g04R!#Gq$Q1!}Z$@!$09BiO4O1SBH!#9n&fVQBHO3SBIeQBI!#}x:!$$q$B!s@6\!s@%K!#~7'BJO1SBL!s1$KO1SBMO2SB!'x[9BJQBL!u%&BLO2QBKQB!#LR&BM!#~?&UO4QBN!#~?=!2G/$BO!#}--BO!#~?A_!s[%P!s[0PO1SBQ!#}f>!#}Z-!#}r-iQ7]Q7jQ7c!$c?/!'~lB!+LMUg04THQ11!++/0QO1O3SBRO2!+#H+=hO2SBS!$?/GBSQ87QBR!#~:+!+#z;!$/^$T!t,$Q1UQ=h!7[V%f!+$2%!#|W,!$c\~B!#}%$!t]'!3iS$UQ1X!t]&ef0O5O1!$##%y!s+$O!s21012y!#@7&lQ;IO3Q!#BQ9QAr!sF$!#B39s!sc%!#Aq2t!s=&VQAuO1!#Aa%BT!s7$wO!t%+x!sM$SB!+gX%QBU!sH$z!sY'g04Tk!#AJC!%-r&B!'~x$1QBTpB1!s>$1!s>$WQA~Q1VQB0O1!#rm%B1Q!#3q'S!#3q4!#eoH!sA28!sM1!s81!#eo,BX!#G2,BYO1!s$ASBZ!#eo%BZO2O3SB[Q=JQ!#ej'84!#eO+!st$!%z68!tD$!#eg+AK!#eU&K!s{%\O4SB]!#eU%!v:'!#eU-B?Q=RO3SB^Q!#dk5!um'=XO1SB_O1SB!7X=+BaO2SBb!#d{1Bc!#826!#d{/B[O2SBd!#d{1ASO2QBd!#d{2B[!#d{@!uT$O4O2SBe!#d{-!s^$Be!#d{SA<QA;!#BB%3!#=y5GO2SB!#cn%Bg!#=y-cO2SBh!sm'!#VD'}!#:I$1!#<a%!#<%-mO2SBi!tM1hQ!#Ax4!,8\$SBjO2O2QBBO4Q!#W[1!#Ag=!,8O%Bk!#S/71Q!#U/$!#AID!'3p%Bl!#?52hO2SBmO2QB4O4Q!#E<'!#@s$A!#dC@d!#@bPk!u0,B@QB:!#YoIBj!ur8!#YU+!#U{$m!#d6$iQ2Af:!#d6;!|F,b!#d$'AS!#dA+B\!#dA,AS!#dA6BcQ=cQB^QARQAPQBa!#dA%B\Q!#d6'Ba!#d6%B^Q7~Q!#d+1Bm!}m$!#c}7!w^'jO2SBn!sN,!#Ot^!/xr:4n!sD%!#Ot:!/xrQ4!/xr14!/xr$!t4%mp+04lp+04kp!#P0H!#P'1!t0$!$&HE!#P0s!#d'ZBFQBE!#4:%U!{G2!t1$O2SB!%Tl%B!%Tl/fO2SB!%Tl&!#NT+}p+04!$C^$B4!#4:/40O2SB!%Tl0!#Ll0!#3U%!/yu$SBs!}i/!tb-HO2SBt!tb$O4Q!#P?2!#4U<!/z'%Bu!#K3?\O2SBvQ!#M@$!#4bC!#S3%SBw!#4b2kO2SBx!u78IO2SBy!u7'!s=+eO2SB!%U|9=!#eU%B{!#5C?g!#5CPu!uv2QBnO2QBg!#S5IB!%Y-7B<Q!#Rb&!,`S$!%zA$!#dH%!#=d2!#>n$2Af=!#dH0z2K4pB112z!#dH2!w#'iO2SB|!#?B%}!#_Q$?<!#3o$Q1YQ=kO3SB~dSC0QB~!#Ex%=k!#Ex,!#`h'!sy'lO2SC1O2SC!#aO$C3!#aO01Y!#aO6!xT$1YO2SC4!#e}%cQ11QC2!t:/f0!sJ&5!sz/0!tE$Q:O!s-&!~O$l!#Pg%BP!#NE4!$/o$C!$v+%BQQ7:QC6O1SC7O2SC8!#PH9PQB!%E-&BQO2QC6QC!'@a$1QC7!#PH&YO4QC8!#PH=b!tL%9!#Ok-C9!#PHAc!s[%:!s[0:O1SC;!%4a~!%4aF!']y:^!+&XF!%4]'SC<!$kP-!$P%9cQC<!+U~IIQ8a!+a|%!8'm%IQ8X!+'A$1!'^&0!%5?&5>p!$Sl$!ss$!']w~!']w1SC=!{y-!z}%!{O%>!{s%A{QA|!#<S%!,/U%SC?!}^%!s;'O3SC@!#gva5!00y:52!$ip%!#?$85!00yQ5!00y15!'}8$!t4%1!$k;&4op!#?<H!#?71gp!$B^\!#?<_!#?$[=QB!$<y$!#9&,!#;3,NO2SC!#c7%C!#c7/jO2SC!#c7&!#>H+}!$W,$1O2QBp!#;h04O2SC!$;f0!#<g0!#>$%!01|$SCE!#?$9LO2SCF!#?$'r!#;1D!s~'20O2SCG!%j=7@Q!#=4$!#>sD!#BP$SCH!#>s2oO2SCI!u&8MO2SCJ!s_&K!v4/iO2SCL!sY&!#>v$B6!#>e?k!#>eOCG!#>e2!t~+nO2SCM!t~8KO2SCN!#C+NCE!#?57!#Bj+!#?5$4!#fc$30Q2Af!2<c,!#{e'!#3#;1O4O1SCO!#fL'^QCOO3SCPeSCQQCP!#<f%C:!#:c4!#5B%!'t;%C;Q7:QCRO1SCSO2SCT!#<f8C:QC!,JO&C;O2QCRQC!'tD&CS!#<f&]O4SCUQCT!#<i=f!tO%VO1SCW!#<7,VO1O2SCX!#<o=!,M$$CYO1SCZ!sa-Y!sa%[!$d|m!$e#9!%&70!s6E7n!|W&!%&&_!%%|$PO2SC\g04ULQ86!%%nHQ!,5]Y87QC\!t1'@o!t6/Q!%#:Ifi2{4__p!#7#${!vr-^Q1IQ:Yf2O2f4!$~;9!%1>${f0Q6eQ1Up+05B!%M0$+05BfCp+04Y!$~65!#hF~B212s!#@#%z!s+$O!s2-!s8+012z!#?-%B}!#g-$!#I0:C3!#h&0!#Hf/C4!sc%!#HS4C5!s]/!#HI%!#@M,C>!s`%BVQBWQC?Q1VQC@O1g04V3!|\%!,mH%!#=3$<fA!#8d%H!s-%!#8t&:7O2SC]p+01MfyQ!#3b$!~?/CWQ!}h+CZQ!}9mQ9VQ!+i$%5A!+i$~!+i$4!s+$s!uc~!uc51!+m6\!$q2$!+c4'!#HcEJQ@pQ9HO!,Mm-!w&~!w&?1JQC]!#?z+HO2O2efCfBO?!/&7,4bfAO3Q!-#E14cfBp+04oQ2Hf0fz!,u@$6uQ2C!s?,O!,v9%!s8/!#G~$!sO%Cp+050!sO/!s8/!#I;^6!#I;:5!sD%!#I;:!2\zQ5!2\z15!2\z$!t4%4p+053p!#IJM!#a[1jp!$G0W!#IJd!#I;Z!#Bt'<B!#^M1[O2SC^!s;2kO2SC_!#C{5QO2SC`!#]p3mO2SCa!#D07p!-ck%!#FV$b!#DE&}!wI$O1O2QCK!ss17O2SCc!#F5=p+03!'Mz'Cd!#E@1!x@$!#J>%e!#J>9OO2SCf!u=43O2SCg!#FGD!t3'!#JK$h!#FT6:{!w:-G!ty&i!#J\G!uZ+!'T4&SCj!#Hf152!uO:PO2SCk!uO4lO2SCl!sV&!#bX1<=!t3&m!#Jq?n!#JqPh!#Jq:51O2SCnO2Q!#P;/3oO2SC!#brEC!$H<7:~!uG-7!uv&!#Jq+7QBbp+033Q!8202!-,/&fE!vu$!#5H-F!za$!s8%75fGp+054!,nm'54!+T?$Cpf0!#K^B7!#K^$q!#K^'dQCqO3SCreSCsQCr!$3/:i!#IO$!4it44!8=Q$CuO!$3/&CtO1SCv!s1$uO1SCwO2SCx!#K}9tQC!%vF&CvO2QCuQCw!s7'!s`$y!#L$$cO4SCzQCx!#L$=!,Y}$C{O1SC!+ZZ,!s7%}O2SC~!#L'=!,>m$D0O1SD!#aw,!s7%!sA$3!#?6~!#?6J!%K~$!+Zc'!#?6F!,f'&9v!#7Y$!#?<+G!#?<~!#?<;83QCpQ84Q!z2%!xE/C|Q!wk+D1QD3!+Z[C!sz%!,'o0!t,%O2SD4O2Q1UQD4!,'m&!|0B8!|0$D!%aX'feQD5O3SD6eSD7QD6!#Th&u!yW5k!yW%8!#Th%w!yT$8O1SD9O2SD:!{i:!{X$CyQD8QD!+qf&D9!#T`&dO4SD;QD:!v?&!v3%!{+=!,F5$D<O1SD=!{+-<O1O2SD>!{%<!,bU&5?!#3V$D?!,bU-D?!,+c0!sR&A!sR&@!,+n6!{{G8J!{{$!,,#~!,,#:9~!,,#zQ:2!,,$P!vl&I!vl&A!z{&B!wH%DB!sC$fD!,,3&!s+$!,,$-!}c_!,,$Fs!s+$O!}fI!#5yi:1Q!+gy%5Gp!$mJ$!tT$!#VK~!#VK4!,'E%fG!#>4&!2;N,!,'@,fH!#Bp/5!x7$!sP,SDC!,'E3!#3T$!,'K-!~E;D=QD>Q!,%hD!u%%!,%n4fH!,%k%DCQ!,%kK!u@&6!u@4D!,%s6fJ!,%pADDQ8uQDD!,%p2fIQ6R!s>$!t]3!'-K'!#C7'7O2SDE!'CE/9v!'C0%!+oB%DFO2SDGO!+/:7p+058!|q&HO2SD!&yI'SDJ!&~Q1!t>$QD!#h_$D!,W:$!sD3!#<=$SDK!#8{%@QDKQDK!'CL5DEO2!ss';t!t&-!'CK&DE!'CK+DFO3SDLO3SDMQ=m!sB$M!s<$!'CI'DMQDK!'CId5=!#Rb:<!sD%!#Rb:<!#RbQ=!#Rb1=!~6%!t4$;p+05:p+059!wg$!v<$p+056p!#S,9!#S$051p!$5gW!#S,d!%7dWAZQ!+G8%!#M++!y\$N!#M\5!'[u&SDOO4SDP!s@+5!}A$Q!#Kl7p!/5%%!s_%R!#L%&}!w-$!#>D$S!t:6!'Y'&SDTO4O4Q!+Hl2!sW'A!%%t%DU!#M'1!x+$!#RN$DVO!#O}8!tf,W!uw/:O2SD!&d;J58!#RN$DY!$5u?jO2SD!&ay'x!%+E&SD[O4O4SD\!#R^CA_!sX&]!#PI2!+eA$D^!uX6!#S2'D_!t\-53!v,+!#RT1>r!sU&`!#RT>55!#RTODYO!#RT:8O2SDa!wc8!+Oy'D!$y@/6O2SDc!wcEDV!wV7=2QA^!#R_$SDd!#Rd$>!#Rd%:Q2AfK!$QIA!$QC7!%8I7NQ1!':K'SDe!$Pu3Df!s95!%7U$tQDg!#96$hQ!'L@-!tZ%:sO1SDiO1SDj!$P}+!st$!+6J0lO1SDk!sI-e!sI&DFO4SDl!'LX/!s+/DPQ!~':QDI!vh'DSQ!}Q,!z}'!vq,!wQ&!$vp,!$QV+O2SDm!w85!$QB1DhO2SD!&qT&!$QB&BbO2QDn!$QB2Dh!$QB@!ud$O4O2SDoO!$QB,!s^$Do!'L`VCiQ!+[&&DpQC!'Hy54!+Ub'DqO4SDr!}7,5O2SDs!sY&!+/d&!#5l%;!v@%tQD!$QK$:!&sQ7xQ!#b}%SDu!{e2!~r$!#5Q%v!#>q$_O4QA!'IBE!sc'!#5%$w!|Q7!#d/-<!$T>$SDx!|`%y!#4t:;0!~X3!+rI$DzQDOO4!z-,!#4>$Cb!#4,?6!#4,Pw!u3,D^QDWO4QC!#3HFv!#3H7xQ!#aI$O4SD{!{U%?Q!{6%;Q!8&W1!#<s$!+4-&DaQDLO3QDI!'LN,:@QDIQ!+z5@59!#DV%!'N$$SD}O2SD~!'?%'!#xx$DH!#G,%1@Q:LQ!sF+!+y{3D!1K|$O2SE0O!+y{&DIO2SE1Q:OQDHQ:PQDH!#V[&{QD0!#VD%}QD!s^$2!#V<9{QC}!#^n&}O2QD0QD!#X4&D2!#VD&fO4QE2!#^y=!,d[$E3!$A1-E3!$Af@5!,\a$E4!s[04O1!+y3~!+y3~!+y3-:0!#VH@!,5r$!+x}V!+xs3!z$$E!,3D%E5!$Ao2!$Au1Jp!#F#&`O!+xs~!+xsIE!,nn%2QE0O3e!+Vu%DIQ:^O3SE6Q:`!s4$!+xQ-E6QE0!#L,e>!#L,:=!sD%!#L,:!3%>Q5!3%>15!3%>$!t4%!#L2T!#x4052p!$Zs\!#L2_!#L,KDrQ!#<$'!#8>8|O2SE7!#8A'!#<7$SE8!#<:$!#:C&!#7c@!#D,HN!#D90N!sS1OO1SE!9BR&E:!#Cu3E;!s95<!#D0%E<O2O3SE=Q!+vD2N!'6D$E>O1SE?!#Ce+!st$!#D0+!#DK-!tJ$!sA$GO4SE@!#D$;!w$&!#@]5QD~!vo&O4QDsQ!vl=!#D$2!#D'$_O1SEA!u`+2SEB!#;x6!#D0/E=O2SEC!#D01DmO2QEC!#D02E=!#D0@!ul$O4O2SED!#D0-!s^$ED!#D0VB6Q!+kX&EEQCDQ;h!#M{-6O2SEF!zh?!#=s$:!#6q%!$D]4}!~1$O1O2QDWO4SEHO4Q!+lY2!t#'Bv!tY&I!t281!{|$J!t2$DOO4QAB!tiA!#?d+!1<>%EK!$E>77QB>O4O4SEL!#D+;A!#D+2;!#=B$MQDq!yf%!sO&!$HT$w!#D+?7!#D+OEK!tz,DzQ!#Rf/48O2SEN!u~EE!'7?7>oQB8!#D9%EO!{f%@Q!{?%<Q!8<h1!#D9,:\QE7!+j#$D~!#D9,;kQD~!+iz?E!$MX$SEP!#d,$EQO2SER!#ao'ES!'aB2D}!+hX%SETQ!sE8!uJ%SEUQE!$H0$@QEU!#az'EUQEUO3eQETQ!+ij$D}!+ij6!~}$!t8%Q;t!tE+!#b0'!uN$3SEVQ;w!u\'!#<p+VQEU!#<pe!1Ih:5>!sD%!#<p:!1IhQ5!1Ih15?!$\9+!#<uU!$6'053p!$XTM!#<un!#awQ!#5I$!}&9PO2SE!+^++QEFQ!#4j&!#3+&!|?A!#<m<N!#<m6!#9`,;yO1SEX!#<H4!%+#3SE!%'o&E!%'o$E[Q!+i<-!#<K/!%'o0!sA0!%'o&<1O4SE\!#<KA!vU8ER!vJJ!#<K2NQ!#<C0]!#4&6!#<C0[O2SE!+7[2EBO2QE!+7[3E!%'iA!ud$!#<C$!+7[/!s^$E_!#<CVA=Q!+gs&E`!#7P+5O2SEa!#<P17O2SEb!sk1!#<P6;!#<P%c!#<P8=!#<P$_O4SEdO4Q!+i%2!t#'AD!tf&e!t28!#<P$!%Ba$DqO4QA!%\$J5;!#<P%g!#<P7iQBl!#9[$h!#<P;!#e03<!#7|$!+}b,A@!u5&j!y|%!s`&!#g#0!%00%SE!+Ql$El!#<u;8!#<u,SEm!vQ9!~t0g!uJ+SEnQEM!#?n$!xQ+9O2SE!$:IEE!%_F7AdQAhO4SEp!u/%q!|A%AQ!{z%=Q2AfN!#Z9;EW!+gA$ER!+#a0ER!+#a-!+cQ3fNf!+fS3Q:]!+aL&UO3SErO2SEs!+bi8!uS0jQ1BQ8!$^o$EtO2SEu!#=o+v!#=P2EQ!'c-&EvQ<[QEP!+f$1EQ!sM&!+f$5E!6dV,SEw!#[~%!uU5OQ!+es/!u=;!tw+!+es&!+eh9!sfD!+ec%g04WV!+i-$Ex!wB,;g!sP,!+em&Eu!#3~$<!#t<%QExO2!sM$e!wO-_O3g04Xh!+e_/!4Js'EwO2SEy!u_,f4!'gU$Ew!'gUAER!'gU/!wZ'!'gU&ER!'gU$EzQ<d!s4$!+eD0Q<eQ2CfMQEz!tK'Q1GQEr!uY$mSE{O5SE|!uE&!sY%!s5$!+e<d5@O4SE}O1SE~!#Ah6!~A$@!#Ah;?!#AhQ@!#Ah1@!#Ah$!t4$!#AmT!$Pr14p!$sCR!#Ami!#AhR`QE!,832QEy!#>9,bQ!#9w&EhO4SF0Q2AQ!#4y@!%Fy<!#t>4!s8-E!+/o3SF1!s952!#AX%F2O2O3SF3Q<oQ<pQ;I!#Ve&!#sg,!sg$!sM$4!#A^2E?!#AY$NO5SF5!#AY/F!'j8,ElQ!#9@1En!#5{&C!#5~-f0!w>+I!#3/$F6O2SF7!#9J$EoQ!#8V$!vX'!#An2!v=12!#Z#%SF8O1SF9!uv,:O2SF;!#976SF<!#B6/F3O2SF=!#B62]O2QF=!#B62F3!#B6@!vA$O4O2SF>!#B6-!s^$F>O3dQ!+e^/f!'aI&Ey!+e[0E{QF6Q!#B\$!'h,1!+eA'F4!+eACA^Q!+dF%Q!#|j+!#@]<<!#BN$F?!#=?5!#CF-8O2SF!#>r?F?O2SFA!#C<6>!#C<$O!sy$!+er1!$%Z0!td+1|O2SF!7OI$Ej!$,+5!uI?20O2SFC!$'l?nO2SFDQ!$%t$O4SFE!#C59;!t7/p!$4L$!#Wt+xQA!%fj%FF!~u%!s]&!#C21]!sK&G!t;%H!u43!#C2'9!#C2-FI!t`6!w>3C!#C2+FJQEi!#ZG%!$/<EFB!vA7DZQD[O4SFK!v9%!+bx$B!zu']!'i@&3>!'i@$O!'i@3F<O2SFL!'i@$FLO1O;!#C-+F;Q<KQ=LQ!&9u1!s%%DiO1SFM!~5,N!%SS%FN!#4^$OO2SFP!#Yn+3!s/$@O2SFQQ2!::L&EtQ!+[L1EtQ!+[G$f0!u@&F;!u@$SFR!%<^/1O4!sn,=R!sn3=RQ!+aG$!#4W9!#RM&!+a44O2SF!+az6!#4s+O2SFT!%Ty1FUO4SFV!#y7/!x4-F:QFP!x&$!v-%!u{ER!u{&!t83O4Q!t5-6sQFQQF!&:y%!s1$!sE$!$?H3F;O2!tQ';t!t^+6!w',!%NS'FOO3O3SFWQ<d!wD$L!s9%6!u/EF6!x+&QFWQ!ww0101O4SFX!to$Q!#BIbAO4SFYO1SFZ!#BI6@!sJ%2SF[!#BL9@!#BLQAO5SF\!#BO/A!#BO$!t:$!#BTT!$@A15p!%6qW!#BTd!%v{9F!&=p&!#6n-FHQ!#5@1FJQF7!#4w'!#48&!#46$!#={$>Q!8n+-Q:!&H}O!sG28!#Bl8:s!}s,SF^!s3/_O1!s$ASF`!#Bn&`!#4g$aQ=JQ!+ob'!#Bk/_O!%b9:!tD$2O3QFOO4SFb!#Bm0!vaC!#8@$=RO2SFc!vl4SFd!vo&U!vo5!#\y1FaO2SFe!#Ai1!~Z%e!#Ai3a!#AiAb!#Ai'f!#Ai/aO1QFf!#\y%F!s%$!$7HJmQ!+\a%!$2N,!#>a<=!#A+%g!#A+A9O2SFh!#<7>FgO!#]?7!1XT$Dq!w/%i!+$j+!s+%!$5{0!td+!#A+$!%b@$FF!$8_5!uI?!#A+$!%b@7Co!$6f%SFlO4SFm!$EW9|!#@z2>!#@z1Y!#?N%nO4Q!#D='!$7o%d!t/%o!#@i;:!#@i/p!tO7!v{2!%bI+SFq!sA'g!s+$@!+O#%Ej!$;6IFj!$;%9D!t,$r!#3i+CQ1h!t2,p+03?Q!8oy1!#]%&FXQFVf0O5!#9l%F]Q!|d+T!#4UN!#4=7!sJ$!#AC+!#3`&s!#3s4t!#3s&t!#3s$uQ<og04ZH!,5k+!#3x/s!#Oe&v!$#j2Dj!#Oe,w!#3vV!yS%!+M?9Q!+M:75?!+M:&SFx!#ej&!#8G3!#BO5NQ!#On$y!v%,zO2SF{!#5$6SF|!#5'0uO2SF}!#5'2TO2QF}!#5'3u!#5'Aw!#5''~!#5'/uO1QF~!#On4!&NH&FA!#\h$G0Q2UQ1G!,E8,?Q!,J'&!#\T$QFxQ!#P/Av!#P/'!~C/FoQ!|~2FqQFc!|K+!{d'!#Ia$C!th'T!#Ia'?!#Ia$P!#Ia4|O2SG1g04[4Q!9#^%5<f^Q>?QFxQG0f!-R8$!+,?/2WQFx!z@$2g04\WQG0QF!#Ob+7:Q>!#6>$?vQ1@QG!#|H,F!,&s%G2O2SG3QFA!sK6!#Ep%AO!%\c$O2QG3Q<d!w1$!#`e$Q;t!sq'O6!']:&!zy&O1QG2!#Q?+]Q9v!sm&SG4Q!'];$G4QG2!'];$5<!sG&3O4O6O6g04^8!s>+>!-@W&9vO2O4O5O:Q=FQG1O1O!%Fu$@!#J16!{6+O2SG!$rr&@QG5QG5!#b?%1@!wm'{!#L6$G6QG5!#}1eB!#}1&SG7!#G#2A!sG%!#bJ:!4&NQ5!4&N'SG8!#F|%!4&Q$!t7%!#G%T!$;816p!%Vt\!#G%_!#bM?!}PD!#6F\@!#6F'G9!#;c,!~>%SG:!#;#&!#5w$!#:u0!#:;3!#}Y7!#:J1!sP5!sD5!s2$E9!#:T2!s$=SG!$;u4G!$;u&G!$;u$G=g04_R!$;t,9O1!#;$+G!$;i-7!tU$l!sn%>!#982!u43!ua/!uU-:iO1!s$ESG?Q:FQG>QG?!tv%@O2SGA!$#Q5Fi!xW&G5O2SGBQFl!#y&$G:O4SGC!#?q%!#;;4!wI5!s51!:[L&!tr=DO2SGE!#@h6SGF!#;j/G=O2SGG!#;j2{O2QGG!#;j2G!$=/A!u}$O4O2SGH!#;j-!s^$GHO3dg04`>!#Ik8!vM,6O2!vJ0!#:R/{Q<QQG>Q1?QG@O3O3SGI!#CI8!t5,!w2'!sPBGFO2!$>xT8Q!+NZ%QE!$k02!#I=5>!#K`$G!$9|/SGK!#Kc5:O2SGL!tA1!t#1GJO2SGM!#Kf6!1wo$Ej!~v%N!,#f,!s+$!$=]0!tj+1|O2SGOO2SGPO2QFn!$@35!uR?20O2SG!8G\/SG!$/w&QBr!$>N%SGS!$%t;V!#5t/!$8:$SGTO!$g~6!,%v'GUO4Q!#O/'!#Kv%HO!$?a>;!#Ks%SGVO2SGWO!$?gEGQO2SGX!w62!#7mUA!#7m+Y!#Oq&!$CKFGO!vy1!-,j&!$CA+O4SG[!|A%D!{V&@Q2AfQ!#LK5G6QG5f0O5!&6{>GNQGBQ!ww'G[O4SG\!t,$f0!t+>oQGIQGEg04a\QFzQGDQG>QG!&JM&GDO2O5O4O5Q6cQ1!#S\,Q1@!'5+%Q!yj&FQ!+jV-FZO!+mz;!+t<75Ap!&kw$SG!5'h$!'42&QC!83N-!t,&>QQF!$8o$1!tH3!+t$7!x9$!sS7S!sSE2WQGY!sa6U!t6OV!t6H!|\+0O2O1SG^!u|-IO1SG_!t#4W!t#F!+s$9!w/$!w1,>NQC1!s[BU!s[32WQCMO1SG`!sl,BxO1SGa!s7-nO1SGb!u24X!v`OY!sSHB|O1SGc!u;/p!&,E%!w+44m!w+%d!se+!%-@$!uv=>>!uv,!+qpV!#PP%If`QGTg04c7!|]&O6!|\&Pp!#\3$!us1E~!|\S@!ul%5SGe!wt-!yg/!|W+E}!|WO@!|WO@!|W49!|WK@!|WO!sS1!|4+!zS/!|=?@!|=I!/fV%!t''a!sV@U!sV4!y}'!{o+!ze+!{xB@!{xO!sS4Bm!uP1p!%qY$!wZ,!~S->NQGT!{iE!uO'!{iYg04dM!#Rv\C!$Q%:B!sD%!#Rs:B!#RsQC!$6?1C!#Rp$!t4$!#RuT!$Q81!~V$!%`GO!#Rui!%_^<!#>m%Q!#KW$!#>n2SGfg04eeSGg!wx,!#W?$!#V2~!#V2~!#V29!$MGEhQAd!#Jj%o!#D6>D!$1E/SGh!#J]5;O2SGi!#E&>D?O2SGj!#J]6AO1!#En%O4QG!#Ep0;4!#JZ5!021%GkO2SGlO2QGU!$N=5!#JZ<?!#JZ%!2Oz/SGnO!$1N141O2SGoQE!&Ro?<9!#Jd2@O2SGp!#oR/j!#JZ%qO4QG!&+k0!sK,!-M/%Gr!#Jk?!2uQ'GsO2SGt!#JkGmO2SGu!#JkdB!#Jk+v!#Ns&!$QfFG!#sQ/SGw!#Jk'!$Q\&O!#ka%E!}r&AQ!9SP0SGx!~S/fnQ8|Q!;$7'n!$L1,fnQFZO3SGy!#6]-!$&DPnQ!$&#&SGz!$&&'np!$&&~!$&&~!$&&+QGfOZSG{O2flQ8|QGzQG{fmQGgQ!;?Z~!;?ZN!63=8Q!%peLA!&N=%G|QE!#X~%By!z]?!~v%O!#X~%!:4`/SG~!#5G5K!}+3!|~2}O2SH0!#5D6QO1!#V^7!-BJ&SH1!#5_6!sW+G!&U5%H2!#5p5!8aV$SH3O2SH4!t6/Ca!s]&5O4QC`!}hE!sw'20O2SH!,yz/SH7!uP'<:!-GZ%!%DvCEa!#4&4+05PO2SH8!v08n!w>6JO2SH!-k'&!#6>$<9!#6,?!8e@'H:O2SH;!#6,FH6O2SH<!#6,dR!#6,'H=!wT0l!wT&>O4QCJ!wTEH!:12/SH?!tj'A8QEe!#6>-U!#6>%QQ!84q0g04f?SH@QG5QH;!{&$!vo$!;KF$QH8QH4QH=!zd,!8rh&f7f6QH<QH0Q25QH7QH?QG~p!#4^5!76n&f1f0QGDf@OS!%h`$!5mR15Op+05N!wd$p!%2'%5Ip+05Hp!%^#%5!sN$Dp+05!32XK5!28g,5!8gR$5Cp+05Ff@!5&G55DO!4p}-5CO2SHA!#9%$!%r\55!8r&$HB!s@5!8gx3@QH:!#KE,Uf?O2SH!9Ks'Wp+04!8gq-p!&Gi$!s601!s622!s623!s624!s62!+Uz15!+Uz157O!'j0B!uB&p!~e%Yp+05Rp!3bJ%5Q!++I$!#JhV!6;A@!s-&!7]2B!:LLc!s-&C!s-&DfQQGg!#;@~!#;@~!#;@'!&OB%SHDQE!&ID$QBt!#3_>!#85$N!#;@$H!&II/SHF!#7$+!#6s'!#6/8EO2SHG!#;66P!#;60C!'h1%HH!#;+?B!%Ug%H!%,l6!4Ap$SHJO2SHKO2Q!#6E$k!#6ED!sf'!#:s$!3Jr/SH!#oB';W!-tQ%!#:sCCD!#:s7OO2SHNO2QH5!#:[-IO2SHO!sd&!#:[$!,A%-!#:[5!9'q'HPO2SHQ!#:[GLO2SHR!#:[dQ!#:[+SO2QH1O4QCF!w'EH!#sv0H!%_:&QABQE!-Y:-3T!#:J%PQ!8Rt0Q!#:E%Qp!#8l'!#:E&NQHKQHS!ys,!#:E0RQHGQ25QHMQHTQHFp!#Gx5!#:E2a!#:E:Np+05Mp!#;q&!#:@1Fp!#:@&Cp+05!9,`K5!2Q9,5!9,`$!#6D$E!8T5,HA!#:9-BO2SHU!#:9<B!w/%VQHB!#9}-aQH!9;O&!#9s1n!#8[0!#:'~!#:'<!#9sEap!}e%Y!vV$f~p+05P!#9p%!#Z@U!#9p~!#9pTp+04HQG!$Dq%!#9b~!#9boCjQCc!#9Q%f!#6kD!%tD$SH!1o|/SH!-I:+Q!#5i'!#4}8WO2SHY!#9Q6O!#9Q1L!#9&%Z!#9Q?C!#MW&[!#9Q5M!#9Q%\O2SH]!#5L'f!#5LD!sf'!#9Q$^!ud1_!u5':}Q!/;:$!#9QDg!#9Q7NO2SH`!#;:&!#9Q'HO2SH!$s'&!#\F%|!#9Q?J!#9Q'bO2SHc!#9QG^O2SHd!#9QdP!#9Q+eO2QHHO4QC!%AGEH!'qe/SH!/23&QA5QDu!#9Q-S!#9Q%OQ2Af`!#9Q4cp!#7x'!#9Q&`QH]QHe!ys,!#9Q0dQHYQ25QH_QHfQHXp!#ZF5!#9Q2`!#9Q:Mp!#Lk/!#9L1!sI$Cp!#8g&K!#9QKP!#9Q,L!#9Q$Ap+05Df`!#9Q+!9?|-5AO2SHg!#9Q<A!w/%hQH!9?k/`QH!#r_&!+7Z&4!9?n-p+04!4tp1!#9k~!#9k<!#9[E`p!}o%Y!v`$f!xl%!#9[%!#`{U!#9[~!#9[Lp+04@!#9S~!#9S7!#9JZDRQD!#9J&3!#6dDL!#9J%i!~l1j!#9J,a!#4v?iO2SHk!#9J6N!#`,9!#o\&SHl!#9T?F!%=C%Hm!#9T5!2rP$SHnO2SHo!#5O'A!#5OD!sf'!#9T$!5Je/SHq!#L#'<QD]!#9TGDN!#9T7MO2SHr!#;=&!#9T'GO2SH!%S30!-b>-!#9T5!9^N'HtO2SHu!#9TGpO2SHv!#9TdO!#9T+wO2QHZO4QB!%=xEHn!vv1!/59'DXQDU!#9T-R!#9T%NQ!9,f0!#9T&up!#7{-4N!#9W$rQHoQHw!z$,!#9W0vQHkQ25QHqQHxQHjp!#lr5!#9W2_!#9W:Lp!#K}/!#9R1Dp!#ZY/!9`MK5!9`M,5!9`M$!#5y$C!9/&,Hg!#9W-@O2SHy!#9W<!9k#$HzQHh!#9W-_QHt!#9W2V!#9W1l!#9G1!#9g~!#9g;!#9WE_p!}r%Y!v`$f|p!#Wj$!s5$!#sOT5!#9W~!#9WDp+04<!#9O~!#9O-!#9FZGr!#n-'BA!#6VDK!#9F%{!~^1|!#9F,!%li?H{O2SH}!#9F6M!#9F9!/8C&SH~!#9F?B!+9$$SI!$q[6!9xS$SI1O2SI2!#5A&!#mfF!sf'20O2SI!#ms0I4!#G|'!#ms+!#9F8!#t30p!#p}$SI5!#:y&!#98'FO2SI!/_$&!#98%4!#98?!9{a'I7O2SI8!#98FI3O2SI9!#98dN!#98'I:O2QHl!#y8/!vu=I!1]~/SI;!tY'EoQG|!#98-Q!#98%MQ!9J_0!#98%I!~S$!#7\'!'7[$If<QI5QI2QI:!yu,!#9;/I9QH}Q25QI4QI;QH|p!$#&5!#9;2^!#9;:!#s$$p!#:j&!#961Cp!#Y|/!9}VK5!3=5,5J!#9;$!xa$B!9K~,Hy!#9;-?O2SI<!#9;<?!w5%=QHz!#9;-^QI7!#9;2U!#9;1!5A~1!#9K~!#9K<!#9;E^p!}g%Y!v`$f{p!#WT$!s5$!%g$U!#9;~!#9;<p+048!#93~!#]n^H!#l='!-,}'!#6:=J!#9&$I!/Gw/SI?!#9&+!#5F'!#4Z8>O2SI@!#9&6L!#9&0B!+$f%IA!#8x@!&p7$SIB!#8x5!5:n$SICO2SID!#5%&!#l<F!sf'!#8x$!#s#0I!#s#&!#lI-!#8x9I!#8x2KO2SIG!#:S&!#8x'EO2SI!/Gn&!#8x%!+Z`?5!3P3&SIIO2SIJ!#8xG!t5$K!#8xdM!#8x+LO2QH~!#vp/!vu=I!%IH/SI!#t''ENQH!'A7/P!#8x%LQ2Af]!#8x4Jp!#7A-!'af$Hp+04DQIGQIDQIL!yn,!#8{0KQI@Q25QIFQIMQI?p!$8z5!#8{2]!#8{:!$'L+!$'G1!#]_+!#YD+!2goK5!3TO,5I!#8{$>p+05Af]!#8{'I<!#8{-!|g$N!#8{<>!w8%OQI=!#8{-]QII!#8{2T!#8{1!5T31!#93~!#93<!#8{E!}j'Y!v`$fzp!#V{$!s5$!&6oU!#8{~!#8{4Q=i!#8qx!#8h[d!#kT'=z!~3?D!5IT/SIP!#8[,H!~r?DAO2SIQ!#8[6K!#8[1!+Pv%IR!#8[?C!&Yl%IS!#8[5!:QW$SITO2SIU!#4d&!#kFF!sf'!#8[$!&WQ/SI!%|g&!#kS-!#8[9[!#8[2JO2SIX!#:6&!#8['DO2SI!+aE&!#8[%0!#8[?!:Tb'IZO2SI[!#8[GVO2SI\!#8[dL!#8[+]O2QIA!#uz/!vu=I!78J/SI!-Cb&QCcQC!/fq-3O!#8[%KQ!9|B0!#8[&[p!#6y-!'s>$Gp+04CQIXQIUQI]!yn,Q=i!#8\-\QIQQ25QIWQI^QIPp!$JS5!#8\2\!#8\:!$%c+!$%^1!#\d+!#XI+!:VnK5!:Vn,5H!#8\$=p+05@!9}e,IN!#8\-=O2SI_!#8\<=!w9%`QIO!#8\-\QIZ!#8\2S!#8\1!5ey1!#8l~!#8l<!#8\E\p!}k%Y!v`$fyp!#V9$!s5$!&mTU!#8\~!#8\+p+040!#8Vo!#8MZFG!#jM'!%fn+!#5t<H!#J7%a!~21b!#8Z,Y!#4<?aO2SI!/m{65J!#\;9!#}$&SId!#8d?D!+mi%I!&+x6!-so%IfO2SIg!#4m'!+LvJ5!-R|%I!'A7/SI!0:H&!#jc-!#8d9m!#8d2IO2SIj!#:?&!#8d'CO2SI!$=D&!#8d$!#o]$!#8d;!:qH'IlO2SIm!#8dGhO2SIn!#8ddK!#8d+oO2QIR!#u</!vu=I!0Gb0Ip!vh+cQDR!#8d-N!#8d%JQ!:@o0!#8d&mp!#7%-!++w$Fp+04BQIjQIgQIo!yx,Q=ip+04!#8g,nQIcQ25QIiQIpQIbp!$\75!#8g2[!#8g:!$Na1!#8b1!xN$!#Wu+!:sJK5!:sJ,5G!#8g$<p+05?!:B=,I_!#8g-<O2SIq!#8g<!&48$IrQI`!#8g-[QIl!#8g2R!#8g1!5wr1!#8w~!#8w<!#8gE[p!}n%Y!v`$fxp!#V$$!s5$!#8bPp+051!#8g~2<p+03l!#8_f!#8VZEk!$^{&!$mB,!#5f<G!#8V%!+/\/SIt!#8V,!$K8?IsO2SIu!#8V6I!#J21h!#7}%v!#8L?!$qe%SI!'vB55!/>s%IxO2SIy!#4U'!#ijE!sf'!#8L$!9'6/SI{!u5'!#iw,!#8L8I!&py3HO2SI|!#:#&!#8L'BO2SI!0?t,=t!#nc%!#8L;!/>Q&SI~O2SJ0!#8LGzO2SJ1!#8Ld!/%h'SJ2O2QId!#tB/!vu=Ix!vh0J3!vh+aQGr!#8L-M!#8L%IQ2AfZ!#8L3J0p!#6f-!+>@$Ep+04AQI|QIyQJ2!yn,!#8L%9p+045!#8O%J1QIuQ25QI{QJ3QItp!$m[5!#8O2Z!#8O:!$Lk1!$[G6!#WI+E!#8OK!4>H,5F!#8O$;p+05>fZ!#8O+q!#8O-;O2SJ4!#8O<!&[3$J5QIr!#8O-ZQI~!#8O2Q!#8O1!61S1!#8_~!#8_<!#8OEZ!wW$!#8O%Jfwp!#Ut$!s5$!#8JPp+050!#8Oxp+03h!#8G]!#8>ZBw!$\5&!%J6,!#5X<F!#8>$J!$oQ0J7!#8>,!%og?J6O2SJ8!#8>6H!#8>1!+l{%J9!#8>6>p!#8,5!/q5%J:O2SJ;!#46'!#hwE!sf'20O2SJ<!uS1=!#4C'!#i++!#8,9B!#8,2GO2SJ>!#9`&!#8,'AO2SJ?!s\&!#8,%I!#8,?!;IS'J@O2SJA!#8,FJ<O2SJB!#8,dI!#8,+CO2QIv!#sE/!vu=J!,M0/SJD!tY'CD!%O4%!#8,&L!#8,%HQ!:q,0!#8,&!%cM$p!#6D%!#li%p+04@QJ>QJ;QJC!y],!#8,%8p!/+s&0!#80$BQJ8Q25QJ=QJDQJ7p!$~`5!#802Y!#80:!$KJ1!$Y_6!#Vu+!;KnK5!4U=,5E!#80$:p+05=!:rY,J4!#80-!{T$E!#80<!'1C$JFQJ5!#80-YQJ@!#802!6Bm14!6Bm1!#8@~!#8@<!#80EY!wW$!#80%Ifvp!#U@$!s5$!#8'Pp+04o!#80pp+03d!#8$T!#l6[b!$Z[&!&#r,!#5J<E!#7w%!+=U/SJH!#7w+!#4V'!#3j8GO2SJI!#7w6G!#7w1!$o;%JJ!#7w6=y!#7w5!0IP%JKO2SJL!#4$&B!$\WK!0IF%J!52r/SJ!0f,'!#hH,!#7w9S!#7w2FO2SJO!#9R&!#7w'@O2SJP!s\&!#ZL%u!#7w?!;eT'JQO2SJR!#7wGMO2SJS!#7wdH!#7w+TO2QJ9!#rT/!vu=J!&y]/SJ!'I>&QCg!&+}%!#7w&K!#7w%GQ!;4r0!#7w&Rp!#63-!#l,%p+04?QJOQJLQJT!y],!#7w%7p!1?V&op+03kf6QJSQJIQ25QJNQJUQJHp!%7W5!#7z2X!#7z:!#}e+!#}`1!#ZK+!#V0+!;ghK5H!#7z,!%}5$!#4D$<!;6L,JE!#7z-9O2SJV!#7z<!'O|$JWQJF!#7z-XQJQ!#7z2O!#7z1!6_:1!#82~!#82<!#7zEX!wW$!#7z%Hfup!#Tn$!s5$!#7uPp+04!;]1h9p+03`!#7rK!$[/[`!$Xp&!&Rc,!#5<<D!#7i%!7z%/SJY!#7i,P!#3\?XO2SJZ!#7i6F!#kR9!0D]&SJ[!#7s73!#7s5!2N\%J\O2SJ]!#3|&B!,k4J5!0sG%J!$mL0J!$mL'!#gW,!#7s9e!#7s2EO2SJ`!#9N&!#7s'?O2SJ!$m>0!#lC$!#7s;!0r>&SJbO2SJ!$m>GJ^O2SJ!$m>eG!#7s+eO2QJJ!&Yj4!#7s8!$m>0J!$m>'DNQ!&W]$!#7s&J!#7s%FQ2AfW!#7s4!&gm$p!#6+%!#k<%p+04>QJ`QJ]QJe!yg,!#7s%6p!/NW%!/NH$jp+03fQJdQJZQ25QJ_QJfQJYp!%HJ5!#7v2W!#7v:!$HP1!#7q1<p!#UW/B!#7vKG!#7v,C!#7v$8p+05;fW!#7v+V!#7v-8O2SJ!$mW=8!wH%hQJW!#7v-WQJ!$mW3!6pB14!6pB1!#8-~!#8-<!#7vEW!wW$!#7v%Gftp!#T_$!s5$!#7qPp+04!;x_ap!%/~$!#7n@!#YI[l!$W7&!%Td,!#5-<C!#7e%!$kn0J!$kn,J!$kn?JiO2SJ!$kn7!18l1A!$mT$SJ!$kd7!%YY0!tk+!#7[$mO2SJn!#3d&B!$kSK!1A4%J!:=D/SJ!#x4'!#ff,!#7[9!+y;25DO2SJq!#96&!#7['>O2SJ!+c<&!#7[$G!$}s@!<<K'JsO2SJ!%[&GJoO2SJ!%[&eF!#7[+vO2QJ[!%_CIJ!%_60J!%[&'!%_%,!#7[$I!#7[%EQ!;c{0!#7[&!}8$!#5i'!#jK%p+04=QJqQJnQJv!y],!#7[%5p!-4m%!/^x$ip+03eQJuQJkQ25QJpQJwQJjp!%Xz83Y!#7^0V!#7^:!$G31!$Th6!#U,+!<>{K5!5=J,5B!#7^$7p+05:!;ea,J!$k^/7O2SJx!#7^<!'_P$JyQJ!$k^/VQJs!#7^2!7+s14!7+s1!#7n~!#7n<!#7^EV!wW$!#7^%Ffsp!#TF$!s5$!#7YPp+04l!#7^Xp!$OI$!#7V7!#7M[>!$Ud&!&0x,!#4x<B!#7M%!#xJ0J{!#7M,!+pB?JzO2SJ|!#7M6!4ud$Gq!#7<6!&5U0!tZ+!#7<$}O2SJ~!#3E&!#ehF!sf'20O2SK!4np/SK!#xW'!#eu,!#7<8!#kE0p!$3u%K2!#8o&!#7<'=O2SK!,|m0H!,X~?5!5OL&SK4O2SK5!#7<FK!uD$6!#7<dE!#7<'K7O2QJl!&;5IJ!%cT0K!#oG'!&;$'!#7<&H!#7<%DQ!<#+0!#7<%K!|\$!#5G'!#iZ%p+04<QK2QJ~QK7!yL,!#7<%!#iZ$p!/o1&hp+03dQK6QJ|Q25QK1QK8QJ{p!%i38!3Cj$T!#7?-U!#7?:!$En1!$S+6!#TJ+!<Z?K5!5S~,5A!#7?$6p+059!<$p,Jx!#7?-6O2SK9!#7?<!1ix$K:QJy!#7?-UQK4!#7?2L!#7?1!7I&1!#7O~!#7O<!#7?E!+o/%!#7?$Efrp!#Sj$!s5$!#7:Pp+04!<OXQp!#qj$!#77-!#X<[!$T7'!&fT,!|s7D@!|s1;!#6y+K!#VD?D@O2SK<!#6y6C!#6y$U!#6y6!&j;0!#69%!3-1$SK=O2SK>!#3&&!#djF!sf'!#6y$!%~-0K!$iY'!#dw,!#6y8!#jG0p!$2J%KA!#8T&!#6y'<O2SK!uH'!&G$%j!#6y?!5aF&SKCO2SKD!#6yG?O2SKE!#6ydD!#6y+F!#;T%!&osGK=!vh1!%^^'!&oi'!#6y&G!#6y%CQ2AfT!#6y4Dp!#5%-!#h\%p+04;QKAQK>QKF!yL,!#6y%!#h\,p!/~p&cQKEQK<Q25QK@QKGQK;p!%y%8!3S`$Sp+03O!#6|+T!#6|:!$D'1!$QL6!#SP+?!#6|K!5gO,5@!#6|$5p+058fT!#6|'K9!#6|-5O2SKH!#6|<5!wQ%IQK:!#6|-TQKC!#6|2K!#6|1!7Y81!#74~!#74<!#6|E!u^$A!#6|%Dfqp!#S3$!s5$!#6wPp+04!<j<Ip!#?#$g!#6k][!$R>&!'8>,!#4\<@!#Fs$K!%bK0K!&WC,KB!~|@JO2SKL!#6x6!3TV$Fn!#Fs7;!#6x5!5r;$SKMO2SKN!#3%&!#coF!sf'!#6x$!&S80K!1#>'!#c|,!#6x93!#6x2AO2SKQ!#8S&!&6Z'!#gY%R!#6k?!5u?&SKRO2SKS!#6kGOO2SKT!#6kdC!#6k+U!&7A&!'AfFK!#|80K!+GK&Q!'AO,!#6k$F!#6k%BQ!<TW0!#6k&!tU$!#4p'!#gT%p+04:QKQQKNQKU!y?,!#6k%!#gT2p+03bQKTQKLQ25QKPQKVQKKp!&0i8!4S4,Np!3ly$!#6n$S!#6n:!$BJ1!$OS6!#R`+>!#6nKC!#6n,?!#6n$!s2$7!<VO,KH!#6n-4O2SKW!#6n<!wT&XQKI!#6n-SQKR!#6n2!7i814!7i81!#6~~!#6~<!#6nE!vX$!7i5%5!9rn$5B!#6n%!#6iPp+04i!#6n@p!&Eu$g!#6]2Gx!z}&Gtp!y#/!#^v%p+049QGpQGlQG!#^{&A!z}+!#^v2p+03aQGuQGjQ25QGnQGwQGhp!&8c8!3kB$Qp!4}G/E!{$%R!{$;!#oX+!#oS1!#Nd+!#JI+=!{$L!67d,5>!{$%!#Ns$!<iO,KW!{$/3O2SKY!{$=!2QB$KZQKXO2SK[!{',RQG!#_23!7uZ14!7uZ1!{;~!{;>!{'FR!wZ$!{'&Bfop!#Jo$!s5$!&KGU!{'9p+03@!/`}&HQGf!zr'Wp!xq/!0G2,8QGTQGPQGY!zr&@!zr+!#VT2p!$%7$XQGM!zr$RQGZQGKp!'_+8!3s1$Pp!2G}&Hp!4,k&@QGDfQOSSK!5K7%2!s=%!z{/!$0C1!$<w6!#BH+!6@jK5!6@j,5!6@j$!&Cs%fQO>SK]!z~'!8zO-!,+k$SK^!z~;!sF$QKZO2SK_!z{,QQGV!z{3H!z{2!81u1!{3~!{3>!z{?SK`!uE'!w]$!z~&!&H8&!z~&!&GMUO?O4SKaO2SKbO2SKcO2SKdO2SKe!+{E%HQK\O2Q8|!y6-Kep+038Q8|QK]QKdfP!s1$^QKc!&mb%FZO2QGyeSKfQGyQ77QK[Q!,'y$KZO1SKg!s1$XO1SKhO2SKi!+Kx8KZQK!/t@&KgO2QKXQKh!s7'hO2O<SKjp+02mO4SKkQKi!+K~+K:O1SKlQ!+K5'K!+cX$Km!+Km+JyO1SK!2mz,Jy!sJ%o!+K\n!+zEW@M!/P0+M!+y]HSKp!t=&1J!/VK$Q@P!+yF4SKqf0!|j/EO!&=y/!5vd%C!+JQ~!+JQ4!s+$s!y`$_QKbQ!yQ%8hQK[QKiQKjQ!xN/KlQ!x6+KnQ!wvnKpQ!v>$7!,X~45FO2O2O1!sB8E!sB%fA!+N$~!+N$5!+wq'|QK`QKafOf0QKa!&Fl'!s$IQG{!sX+i2|5Hhea!wY%|OBi2}3sfE!s5$}O!=|g&F]Q1v!'Gb'!'[D$;IQFS!']>3p!'C`5O3eOB!sx'!s-Ai2~3RD!,3C$~!s+%i302SHpB2130i313HacpB0131i322_H!s2$2f1f0O2!-;0'1012!td&!sk$Oi332HA!sk$!wy%!,TvAn0112I01!']Y$f!4Nk&!sJ%I!t|&!->`;!sd:y!sd'i343FR!~@$34i353HI!s3%5i362m!u&$36i373WMh!s3$7i383MU!s3%8i393zhI!s3$9i3:2FR!s2$:i3;3zhD!s3$;i3<3zhS!s3$<i3=4zhL!tW$3=i3>3dSC!s3$>i3?9diet_hull!s9$?i3@3dH!y'$3@i3A3dH!s@%Ai3B3dH!z[$3Bi3C3zhT!s3$Ci3D4zhS!u3%Di3E4zhL!s4%Ei3F2C!x2%Fi3G4Hmi!tX%Gi3H2H!vm$3Hi3I3zh!s3%I!u,'J3zhL!s3$J!yC3!z[&<jQ!1Im2Q;IQ=WQ!1Gu2p!1n\93eOB!zP<3K3Hhv!tP$Ki3L3Eg!wr%Li3M3!0<6%3M!s+$7!s+$8i3N2K!u7%Ni3O3Hb!uc%Oi3P3Hb!sX%Pi3Q3RD!s3%Q!s+-0i3R2H!~W$3Ri3S2R!x>%S!s+-0!{\%i3T3Hpe!s3$T!{i?0!{i$U3Hp!s`%U!|>EV4Hac!|x%V!|rKW3Hin!to$Wi3X3_H!t<%X!sf111!to;Y4Hlo!sZ%Y!t<+1!t<;Z3_!4Y~$3Zi3[6Hlive1!s6$[!sc?!t9%\3_!4ZW$3\!sSE]5HART!sU%]!sUC!sL$G!sLHX!sLH2!toE^5HenvI!sU$^!w-?!vX%_3Rsp!wn$_i3`3Lcw!s`$`i3a5Lcsep!s5$a!yhEb6Labov!z@%b!sVEc5Lmono!sU$c!sUEd6Ltrans!sV$d!sVEe5Lrefl!sU$e!sUEf4Llo!{I%f!sTEg4Lpo!v8%g!sTEh5Lpush!sU$h!x/Ei4Lown!sT$i!sTEj5Lperm!sU$j!sUEk5Ls!xC'k!sUEl4Lstk!sT$l!sTEm3Lmi!sS$m!sS?!#;c'|!sR$:!zc+!v`<n4Hle!v1%n!tUEo3Hcr!sS$o!sSEp2H!|:%p!sREq3H!>uB$3q!sSCp+01N!+:B$012O!uY+!~;>21!s{7!+=+$!sL-2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLHC!sLHD!sLCi3r3Hl!#8S$ri3s3HsA!s3$si3t3HE3!s3$ti3u3HA!#<c$ui3v3HA!sg$3vi3w2E!sY%wi3x2HM!s2$xi3y3Hn!#:'$yi3z4Her!~r%!3ui$Gi3{3s1!sy%{i3|3s1!sy%|i3}2s9!s2$}i3~2s8!s2$~i403s7!tz$40i413s6!s3%1i423s5!s3%2i433s4!s3%3i443s3!s3%4i453s!-_P$45i463s!2-m$46i473s0!s3%7i483ra!s3%8i494pad!tv$49i4:4pad!tw$4:i4;3rst!s3$;i4<4pa!s4&<i4=3eof!s3$=i4>3how!s3$>i4?4skip!s4$?i4@5star!s]%@i4A4out!sC%Ai4B3in!s3%Bi4C3nx!sN%Ci4D2Σ!s2$Di4E3Σ!ta%EpB012pi4F2!tX&Fi4G1s!s1$Gi4H1c!s1$Hi4I2!xe%4Ii4J2!tA&Ji4K2g!s2%Ki4L2s!s2%Li4M2O!t2%Mi4N5Ore!t/&!4up$Ki4O1!xi$4Oi4P3!x[&4P!sD$ko").
Qed.

(** ** Across a callee that keeps what the gz layer owns *)

(** gz_error's world, its frame and its head at a callee's return, from the callee's post. *)
Lemma ge_ret : forall A Orest sp tp lo c s m Σ0 O0 O (Σ Σ' : rts RT) st st' m1 m2 junk
    (rao s0o s1o s2o s3o s4o s5o s6o s7o : word) (hd : list cell),
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 -> In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells asegs m1 A hd -> cells_size hd = 136%nat ->
  env_A Σ' c st' m2 O (wz (bv_unsigned sp + -80)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -80)) [] ->
  keeps asegs (fp_of addr O) m1 m2 -> ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -80) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O Σ' st' m2
  /\ rw_cells asegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
  /\ rw_cells asegs m2 A hd.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o hd HI Hin Hinc FR Hhd
         Hsz He Hf Hk HART Hmi Hst Efr Esp Hlk Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  split; [exact (geI_call A Orest sp tp lo c s m Σ0 O0 O O Σ Σ' st st' m1 m2 _ HI He Hf Hk
                   (ge_K_sub A Orest O Hin Hinc) HART Hmi Hst Efr Esp Hlk Hlo)|].
  split.
  - apply (rw_cells_agree asegs m1 m2 _ _ FR); intros x Hx; eapply Labove; [exact Hf| rewrite Es; lia| exact I].
  - apply (rw_cells_agree asegs m1 m2 A hd Hhd). rewrite Hsz. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

(** The path (in [Orest]) at a later memory, when the kept regions are unchanged (GzP.GzLibP's [path_carry]). *)
Lemma ge_path_carry : forall A Orest m m1 (pp : ptr) path, keeps asegs (ge_K A Orest) m m1 ->
  In (pp, zlen path + 1) Orest -> GzContracts.cstr asegs m (addr pp) path -> GzContracts.cstr asegs m1 (addr pp) path.
Proof using Hlv_e lv_of.
  intros A Orest m m1 pp path Hk Hin [Hb Hf]. split; [|exact Hf].
  apply (bytes_at_agree asegs m m1 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| right; exact (in_fp addr Orest _ Hin)| cbn; lia|].
  cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** A read-only string at any memory (GzP.GzLibP's [ro_cstr_carry]). *)
Lemma ge_ro_cstr_carry : forall m m' P bs, GzContracts.cstr asegs m P bs -> ro_bytes asegs P (gz_bytes (bs ++ [0])) ->
  mem_inv asegs m' -> GzContracts.cstr asegs m' P bs.
Proof using.
  intros m m' P bs [Hb Hf] Hro Hmi. split; [|exact Hf]. destruct Hb as (H0 & Hl & _).
  apply ro_bytes_at; assumption.
Qed.

(** At a callee's entry [pcc] from gz_error's frame (return address [rac]) on the message's path: msg in s0, s1 [s1v],
    a0 [a0v], s2 [s2v], s4 [s4v]; s3 the path's field, s5..s7 the shadow addresses of the msg / err / path fields;
    the message field [w]; what the gz layer owns [O]; the budget so far [Bud]. *)
Definition ge_atX (rac pcc : Z) (s1v a0v s2v s4v : word) (g : G) (hv err M w : Z) (A : Z)
    (Orest O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz M) s1v a0v a1 a2 a3 a4 a5 a6 a7 s2v
           (wz (A + 32)) s4v (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
           (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1
    /\ Bud
    /\ rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells asegs m1 A (ge_hd g hv err w nxt inp outp start skip how eof past rst pad0 pad1).

Lemma ge_hd_size : forall g hv err w nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (ge_hd g hv err w nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. reflexivity. Qed.

(** From the first strlen's return (0x88770): s4 := strlen(path); a0 := msg; jal strlen. *)
Lemma geA_aS1 : forall (g : G) (hv err M L1 : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells asegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - 0 <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 0)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest) ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post asegs (env_A Σ') frame (wz 0x88acc) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L1 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt asegs (ge_atX 0x88ad8 0x47180 (wz (A + 120)) (wz M) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0
               ((g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past
               rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11
               (rt_credit RT Σ0 <= rt_credit RT Σ' /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat)) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0 pad1
         junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA Hlo HI Hcr Hlen FR Hhead Efr Ecr Esp Hlen' Hlk
         Hpost Haft.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88acc)) with (wz 0x88acc) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(left; rewrite EA; reflexivity) (fun x H => or_intror H) FR Hhead (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as (HI2 & FR2 & Hhead2).
  (* s4 := the path's length; a0 := msg; jal strlen *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [split; lia|]. split; [exact FR2| exact Hhead2].
Qed.

(** From the second strlen's return (0x8877c): a0 := strlen(path) + strlen(msg) + 3; jal malloc. *)
Lemma geA_aS2 : forall (g : G) (hv err M L1 L2 : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp -> 0 <= L1 < 2 ^ 32 -> 0 <= L2 < 2 ^ 32 ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells asegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - 0 <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 0)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest) ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post asegs (env_A Σ') frame (wz 0x88ad8) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz L1) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L2 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt asegs (ge_atX 0x88ae4 0x5886c (wz (A + 120)) (wz (L1 + L2 + 3)) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0
               ((g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past
               rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11
               (rt_credit RT Σ0 <= rt_credit RT Σ' /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat)) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 L2 A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA Hlo HL1 HL2 HI Hcr Hlen FR Hhead Efr Ecr Esp
         Hlen' Hlk Hpost Haft.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88ad8)) with (wz 0x88ad8) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(left; rewrite EA; reflexivity) (fun x H => or_intror H) FR Hhead (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as (HI2 & FR2 & Hhead2).
  (* a0 := L1 + L2 + 3; jal malloc *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [split; lia|]. split; [exact FR2| exact Hhead2].
Qed.

(** From malloc's return (0x88788): the message field's check passes; msg := the new block [q]; the path's field's
    check passes; s1 := the path; jal strlen. *)
Lemma geA_aM : forall (g : G) (hv err M L1 n : Z) (r : option ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp -> 0 < n ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells asegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - mcost n <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 1)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest)
    (match r with Some p => (p, n) :: (g_self g, GZ_STATE_SIZE) :: Orest | None => (g_self g, GZ_STATE_SIZE) :: Orest end) ->
  gz_post asegs (env_A Σ') frame (wz 0x88ae4) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz L1) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun r => match r with Some p => (p, n) :: (g_self g, GZ_STATE_SIZE) :: Orest
                         | None => (g_self g, GZ_STATE_SIZE) :: Orest end)
    (fun r _ m' a0' =>
       exists p, r = Some p /\ a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ wr_at asegs m' (addr p) n
       /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at asegs m' (addr p) bs)
       /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)))
    r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt asegs (fun ms' => exists q : ptr, r = Some q /\ 0 < addr q /\ addr q + n < 2 ^ 63
               /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at asegs (ms_mem ms') (addr q) bs)
               /\ Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q)
                         (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
               /\ ge_atX 0x88b0c 0x47180 (wz (addr (fst (g_path g)))) (wz (addr (fst (g_path g)))) (wz (A + 128))
                    (wz (addr q)) g hv err M (addr q) A Orest O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp
                    lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o
                    s7o s8 s9 s10 s11
                    (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ'
                     /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + 1)%nat) ms') ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g hv err M L1 n r A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo Hn0 HI Hcr Hlen FR Hhead
         Efr Ecr Esp Hlen' Hlk Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct HR as (q & -> & -> & Hq0 & Hq1 & Hwr & Hbs & Hqsep).
  assert (Hqb : 0 <= addr q < 2 ^ 64) by lia.
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  replace (ret_pc (wz 0x88ae4)) with (wz 0x88ae4) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (geI_call A Orest sp tp lo c s m Σ0 O0 _ _ Σ Σ' st st' m1 m2 _ HI Henv2 Hfr2 Hkp2
                (ge_K_sub A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) ltac:(left; rewrite EA; reflexivity)
                   (fun x H => or_intror H))
                HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as HI2.
  assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { apply (rw_cells_agree asegs m1 m2 _ _ FR); intros x Hx; eapply Labove; [exact Hfr2| rewrite Es; lia| exact I]. }
  assert (Hhead2 : rw_cells asegs m2 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree asegs m1 m2 A _ Hhead). rewrite ge_hd_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hkp2| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  pose proof Henv2 as [_ [_ [Hlive2 _]]].
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ')).
  { rewrite EA. inversion Hlive2 as [|? ? _ Hl2]. inversion Hl2. assumption. }
  pose proof (af_acc_live RT AF Σ' m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (A + 128). hb (A + 128). hb (A + 32).
  unfold ge_hd, gz_head in Hhead2.
  pose proof (keep_intro _ HI2) as KI2. clear HI2.
  pose proof (keep_intro _ Hbs) as KBs. clear Hbs.
  pose proof (munch_refl [(A, A + 136)] m2) as MUh. pose proof (wmono_refl asegs m2) as WMh.
  (* the message field's check passes; s4 := q; msg := q; q is not NULL *)
  zstep. zstep. first [if_lit | br K1].
  zstep. zs0.
  zstep. br K2.
  (* the path's field: its check passes; s1 := the path; a0 := s1; jal strlen *)
  rdnow HART2 Hin (A + 32).
  zstep. zstep. first [if_lit | br K3].
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with Hm : mem_inv asegs mm, MU : munch [(_, _)] ?mA mm, WM : wmono asegs ?mA mm |- _ =>
      rename MU into MUh3; rename WM into WMh3; rename Hm into Hmi3; rename mm into m3
    end
  end.
  unfold keep in KI2, KBs.
  pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ' st' m2 m3 KI2 ltac:(right; left; rewrite EA; reflexivity) Hin
                HE3 HsA MUh3 WMh3 Hmi3 Hlo) as HI3.
  assert (FR3 : rw_cells asegs m3 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { first [ exact FR2
          | eapply (rw_cells_transport asegs _ m2 m3); [exact FR2| exact MUh3| exact WMh3|];
            cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]. }
  apply evt_done. exists q. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
  split.
  { destruct KBs as (bsq & Hlq & Hbq). exists bsq. split; [exact Hlq|]. cbn [ms_mem].
    eapply bytes_at_transport; [exact Hbq| exact MUh3|].
    cbn [disjoint_from]. split; [| exact I].
    rewrite Forall_forall in Hqsep. pose proof (Hqsep (A, A + 248) ltac:(left; rewrite EA; reflexivity)) as H.
    cbn [fst snd] in H. lia. }
  split; [exact Hqsep|].
  unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI3|]. split; [split; lia|]. split; [exact FR3| unfold ge_hd; exact Hhead2].
Qed.

(** From the third strlen's return (0x887b0): s2 := strlen(path); a0 := msg; jal strlen. *)
Lemma geA_aS3 : forall (g : G) (hv err M L1 n : Z) (q : ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells asegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post asegs (env_A Σ') frame (wz 0x88b0c) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (addr (fst (g_path g))))
    (wz (A + 128)) (wz (A + 32)) (wz (addr q)) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L1 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  Bud ->
  evt asegs (ge_atX 0x88b18 0x47180 (wz (addr (fst (g_path g)))) (wz M) (wz L1) (wz (addr q)) g hv err M (addr q) A
               Orest O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start
               skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 n q A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud ms EA Hlo HI FR Hhead Efr Esp Hlk Hpost Haft
         HBud.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88b0c)) with (wz 0x88b0c) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(right; left; rewrite EA; reflexivity) (fun x H => or_intror (or_intror H)) FR Hhead
              (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo)
    as (HI2 & FR2 & Hhead2).
  (* s2 := the path's length; a0 := msg; jal strlen *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact HBud|]. split; [exact FR2| exact Hhead2].
Qed.

(** At snprintf's entry (0x470e8), tail-called at the caller's stack pointer with the caller's ra and s0..s7:
    snprintf(q, L, "%s%s%s", path, ": ", msg). *)
Definition ge_atP (g : G) (hv err M L : Z) (q : ptr) (n : Z) (A : Z) (Orest O0 : list (ptr * Z)) (ra sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st ra sp gp tp t0 t1 t2 s0o s1o (wz (addr q)) (wz L) (wz 0x21240) (wz (addr (fst (g_path g))))
           (wz 0x21260) (wz M) a6 a7 s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x471c4 m1
    /\ frm0 fc
    /\ env_A Σ c st m1 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp tp lo
    /\ frame c s st m m1 sp [] /\ keeps asegs (ge_K A Orest) m m1
    /\ mem_inv asegs m1 /\ ART RT Σ m1 /\ stk asegs m1 lo (bv_unsigned sp)
    /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    /\ Bud
    /\ rw_cells asegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1).

(** From the fourth strlen's return (0x887bc): snprintf's arguments, the saved registers back, the frame popped, the
    tail call. *)
Lemma geA_aS4 : forall (g : G) (hv err M L1 L2 n : Z) (q : ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp -> env c s m O0 sp tp lo -> 0 <= L1 < 2 ^ 32 -> 0 <= L2 < 2 ^ 32 ->
  geI A Orest sp tp lo c s m Σ0 O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells asegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post asegs (env_A Σ') frame (wz 0x88b18) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (addr (fst (g_path g))))
    (wz L1) (wz (A + 32)) (wz (addr q)) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L2 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  Bud ->
  evt asegs (ge_atP g hv err M (L1 + L2 + 3) q n A Orest O0 rao sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how
               eof past rst pad0 pad1 s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 L2 n q A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst
         pad0 pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud ms EA Hlo Henv0 HL1 HL2 HI FR Hhead Efr
         Esp Hlk Hpost Haft HBud.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  pose proof Henv2 as [_ [Htp_ge _]].
  replace (ret_pc (wz 0x88b18)) with (wz 0x88b18) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(right; left; rewrite EA; reflexivity) (fun x H => or_intror (or_intror H)) FR Hhead
              (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo)
    as (HI2 & FR2 & Hhead2).
  destruct HI2 as (Henv3 & Hfr3 & Hk3 & Hmi3 & HART3 & Hstk3 & Hlive3 & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Hlk3).
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Henv3) as Kenv3. clear Henv3.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (keep_intro _ HART3) as KART3. clear HART3.
  pose proof (keep_intro _ Hstk3) as Kstk3. clear Hstk3.
  pose proof (keep_intro _ Hhead2) as Khead. clear Hhead2.
  (* snprintf's arguments; the saved registers back; the frame popped; j snprintf *)
  do 20 zstep.
  unfold keep in Ksfr, Kenv3, Kenv0, KART3, Kstk3, Khead.
  apply evt_done. unfold ge_atP. do 12 eexists. split; [reflexivity|].
  split; [exact Hfc2|].
  split; [split; [eapply (Lpop c st' m2 _ sp _ tp lo s m _ Kenv3 Kenv0); [rewrite Es; lia| rewrite Es; exact Ksfr]
                 | split; [exact Htp_ge| split; [exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]]|].
  split; [exact Hfr3|]. split; [exact Hk3|]. split; [exact Hmi3|]. split; [exact KART3|].
  split; [apply (stk_merge asegs m2 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk3| exact Ksfr| lia]|].
  split; [exact Efr3|]. split; [exact Esp3|].
  split; [exact Hlk3|]. split; [exact HBud| exact Khead].
Qed.

(** snprintf's post (it returned to gz_error's caller) is gz_error's, for the new message "path: msg". *)
Lemma geA_fin : forall (g : G) (hv err : Z) (bs : list Z) (q : ptr) (n : Z) (A : Z) (Orest : list (ptr * Z))
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st st' : St) (m m1 : mem)
    (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (len : Z) ms',
  A = addr (g_self g) -> (hv = 0 \/ hv = x_have (g_x g)) -> err <> Z_MEM_ERROR ->
  n = zlen (snd (g_path g)) + zlen bs + 3 -> 0 < addr q -> addr q + n < 2 ^ 63 ->
  Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)) ->
  frame c s st m m1 sp [] -> keeps asegs (ge_K A Orest) m m1 ->
  rw_cells asegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_post asegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ([] ++ (g_self g, GZ_STATE_SIZE) :: Orest)) (fun _ => [] ++ (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    (fun r _ m' a0' => a0' = wz r /\ u8arr asegs m' (addr q) (gz_bytes (snd (g_path g) ++ [58; 32] ++ bs ++ [0])))
    len st' ms' ->
  rt_after_f RT Σ' (bv_unsigned sp) lo m1 (ms_mem ms') ->
  ge_post g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 c s m lo
    (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g)))) st' ms'.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err bs q n A Orest Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st st' m m1 lo nxt inp outp
         start skip how eof past rst pad0 pad1 len ms' EA Hhv Hne En Hq0 Hq1 Hqsep Hfr1 Hk1 Hhead Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  destruct Hpost as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F' & fc' & m' &
                     -> & Hfc' & [Henv' [Htp' [Hlive' [Hcl' [Hcf' Hbd']]]]] & Hfr' & Hkp' & Hy0 & Hu8).
  cbn [app] in Henv', Hlive', Hbd', Hkp'.
  assert (Ezl : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
    by (rewrite En; unfold zlen; rewrite !length_app; cbn [length]; lia).
  assert (Hperm : Permutation ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
                    ((g_self g, GZ_STATE_SIZE) :: (q, n) :: Orest)) by apply perm_swap.
  split; [| exact Haft].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc'|].
  split.
  { cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg app]. rewrite Ezl.
    split; [eapply Lperm; [exact Hperm| exact Henv']|].
    split; [exact Htp'|].
    split; [exact (Permutation_Forall Hperm Hlive')|].
    split; [exact Hcl'|]. split; [exact Hcf'|].
    rewrite <- (Permutation_length Hperm). exact Hbd'. }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 Hfr')|].
  split.
  { eapply keeps_trans; [exact Hk1|]. eapply keeps_sub; [exact Hkp'|].
    apply ge_K_sub; [left; rewrite EA; reflexivity| intros x Hx; right; exact Hx]. }
  assert (Hhead' : rw_cells asegs m' A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree asegs m1 m' A _ Hhead). rewrite ge_hd_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hkp'| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  unfold ge_R.
  split; [exact (ge_er_k g err hv err (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) Hhv (or_introl eq_refl))|].
  split; [intros E; exfalso; exact (Hne E)|]. split; [intros E; discriminate E|].
  split.
  { unfold head_cells, gz_head, msg_addr. cbn [g_msg set_msg set_err set_have set_x g_x x_have x_pos g_mode g_fd g_path
      g_size g_want g_direct g_level g_strategy g_seek g_err]. exact Hhead'. }
  intros p0 bs0 E. cbn [g_msg set_msg] in E. injection E as Ep Eb. subst p0 bs0.
  split; [rewrite <- !app_assoc; exact Hu8|].
  split; [exact Hq0|].
  assert (Ezl2 : zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1 = n) by exact Ezl.
  split; [lia|].
  cbn [fp_of map fst snd] in Hqsep. rewrite <- EA in Hqsep. unfold GZ_STATE_SIZE in *.
  first [ replace (addr q + zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1) with (addr q + n) by lia
        | replace (addr q + zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1) with (addr q + n) by lia ].
  exact Hqsep.
Qed.

(** ** The model after the old message *)

Lemma ge_k_ret_eq : forall err msg (g : G), (msg = None \/ err = Z_MEM_ERROR) ->
  ge_k err msg (set_msg None g) = gret gops (ge_g2 err g).
Proof using.
  intros err msg g H. unfold ge_k, ge_k2, ge_g2. destruct msg as [bs|].
  - destruct H as [H|H]; [discriminate H| subst err]. reflexivity.
  - reflexivity.
Qed.

Lemma ge_k_some_eq : forall err bs (g : G) hv, err <> Z_MEM_ERROR ->
  ge_g2 err g = set_err err (set_have hv (set_msg None g)) ->
  ge_k err (Some bs) (set_msg None g)
  = gbind gops (gmalloc gops (zlen (snd (g_path g)) + zlen bs + 3)) (fun p =>
      match p with
      | None => gret gops (set_err Z_MEM_ERROR (set_err err (set_have hv (set_msg None g))))
      | Some q => gret gops (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g))))
      end).
Proof using.
  intros err bs g hv Hne E. unfold ge_k, ge_k2. cbv zeta.
  replace (err =? Z_MEM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact Hne). cbv iota.
  change (set_err err (set_msg None g)) with (ge_g2 err g).
  rewrite E. reflexivity.
Qed.

Lemma ge_mcost : forall n, 0 < n <= 64512 -> mcost n = mcost 1.
Proof using Hlv_e lv_of. intros n Hn. unfold mcost. replace (n <=? 64512) with true by (symmetry; apply Z.leb_le; lia). reflexivity. Qed.

(** gz_error's post, as [call_contract_A] states it, with the budget since the entry's [Σ0]. *)
Definition ge_Q (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Σ0 : rts RT) (O0 : list (ptr * Z))
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z) :
    G -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
         s8 s9 s10 s11 c s m lo r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGz_error)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') O0 ((g_self r, GZ_STATE_SIZE) :: msg_allocs r ++ Orest).

Lemma ge_g2_owned : forall err (g : G) Orest,
  (g_self (ge_g2 err g), GZ_STATE_SIZE) :: msg_allocs (ge_g2 err g) ++ Orest = (g_self g, GZ_STATE_SIZE) :: Orest.
Proof using. intros err g Orest. unfold ge_g2. reflexivity. Qed.

Lemma ge_mcost1 : mcost 1 = 134217728.
Proof using. reflexivity. Qed.

(** The path (an owned live block) as strlen's and snprintf's interceptors check it, at any runtime state. *)
Lemma ge_path_facts : forall (Σ : rts RT) (m1 : mem) (g : G) (O Orest : list (ptr * Z)),
  ART RT Σ m1 -> Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O -> incl Orest O ->
  In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  str_slackA m1 (addr (fst (g_path g))) (snd (g_path g))
  /\ acc asegs m1 (addr (fst (g_path g))) (zlen (snd (g_path g)) + 1)
  /\ rng_class RT Σ (addr (fst (g_path g))) (zlen (snd (g_path g)) + 1).
Proof using Hlv_e lv_of AF.
  intros Σ m1 g O Orest HART Hlive Hinc Hpin.
  rewrite Forall_forall in Hlive. pose proof (Hlive _ (Hinc _ Hpin)) as Hl. cbn [fst snd] in Hl.
  destruct (af_live_slack RT AF Σ m1 _ _ HART Hl) as (slack & Hb & H8 & _).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART Hl) as (_ & Hacc).
  split; [exists slack; split; [replace (addr (fst (g_path g)) + zlen (snd (g_path g)) + 1)
                                   with (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) by lia; exact Hb|];
          replace (- (addr (fst (g_path g)) + zlen (snd (g_path g)) + 1))
            with (- (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))) by lia; exact H8|].
  split; [exact Hacc|].
  left. exists (addr (fst (g_path g))), (zlen (snd (g_path g)) + 1). split; [exact Hl| lia].
Qed.

(** A literal message (in rodata, addressable) as the interceptors check it, at any runtime state. *)
Lemma ge_msg_facts : forall (Σ : rts RT) (m1 : mem) (M : Z) (bs : list Z) (sl : list byte),
  ART RT Σ m1 -> mem_inv asegs m1 -> ro_litA RT M (zlen bs + 1) ->
  ro_bytes asegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  str_slackA m1 M bs /\ acc asegs m1 M (zlen bs + 1) /\ rng_class RT Σ M (zlen bs + 1).
Proof using Hlv_e lv_of.
  intros Σ m1 M bs sl HART Hmi (HM0 & HM1 & Hacc) Hro H8 Hb.
  assert (Hbl : 0 <= zlen bs) by (unfold zlen; lia).
  split; [exists sl; split; [apply ro_bytes_at; [exact Hmi| lia| lia| exact Hro]| exact H8]|].
  split; [exact (Hacc Σ m1 HART)|].
  right. right. right. split; lia.
Qed.

(** From 0x88714 (the old message gone) to gz_error's post. *)
Lemma ge_tailA : forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (A : Z) (Orest O0 : list (ptr * Z))
    (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest -> (length Orest <= 9)%nat ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGz_error <= FRAMES_MAX)%nat -> cr_of FGz_error <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_error) <= LIVE_MAX ->
  GzContracts.cstr asegs m (addr (fst (g_path g))) (snd (g_path g)) ->
  match msg with
  | None => w2 = wz 0
  | Some bs => GzContracts.cstr asegs m M bs /\ ro_bytes asegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
               /\ w2 = wz M /\ 0x10000 <= M /\ M + zlen bs + 1 <= SEGTOP_A
               /\ (err <> Z_MEM_ERROR -> ro_litA RT M (zlen bs + 1))
               /\ (err <> Z_MEM_ERROR ->
                    exists sl, ro_bytes asegs (M + zlen bs + 1) sl
                               /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                               /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  rt_frames RT Σ = rt_frames RT Σ0 -> rt_credit RT Σ0 <= rt_credit RT Σ -> rt_sp0 RT Σ = rt_sp0 RT Σ0 ->
  rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkA.pin PMc mo0)
    (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf ->
  implMA asegs node nstep obsF (ge_k err msg (set_msg None g)) st
    (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
       s8 s9 s10 s11 c s m lo) cf.
Proof using LITS Hsnp Hstrlen Hmalloc Hlv_e Hcr_e Hnobs AF Hlaws client Hstk_rt Hstk_p Hstk_s Hstk_m Hcstk Hcpc_p Hcpc_s Hcpc_m cstack_of cpc_of gbind_mbind gret_mret.
  intros g err msg M A Orest O0 Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
         nxt inp outp start skip how eof past rst pad0 pad1 w2 Herr EA HA0 HA1 Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp
         Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg Bfr Bcr Bsp Bvs Blen Blk Hms Hfd HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by lia.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
  { rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  pose proof (Hcstk CStrlen) as HcS. pose proof (Hcstk CMalloc) as HcM. pose proof (Hcstk CSnprintf) as HcP.
  pose proof ge_mcost1 as Emc1.
  (* a way with no new message: the post at Σ *)
  assert (Hpure : (msg = None /\ w2 = wz 0) \/ err = Z_MEM_ERROR ->
                  implMA asegs node nstep obsF (gret gops (ge_g2 err g)) st
                    (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf).
  { intros Hex. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _
             (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ ra sp gp tp s0 s1 s2 s3 s4
                s5 s6 s7 s8 s9 s10 s11 c s m lo (ge_g2 err g) st) cf Hms HA).
    - intros ms H14. exact (geA_t14x g err msg w2 A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof
                              past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms Herr EA HA0 HA1 HE3 HsA Hlo80
                              Henv0 Htp Hex H14).
    - intros c' H. destruct (asta_unpin RT Σ PMc mo0 _ c' H) as [HA' _].
      unfold ge_Q. exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
      split; [exact Bfr|]. split; [lia|]. split; [exact Bsp|]. split; [exact Bvs|]. split; [lia|].
      rewrite ge_g2_owned. exact Blk. }
  destruct msg as [bs|].
  2: { rewrite (ge_k_ret_eq err None g (or_introl eq_refl)). apply Hpure. left. split; [reflexivity| exact Hmsg]. }
  destruct (Z.eq_dec err Z_MEM_ERROR) as [Em|Hne].
  { rewrite (ge_k_ret_eq err (Some bs) g (or_intror Em)). apply Hpure. right. exact Em. }
  clear Hpure.
  destruct Hmsg as (Hcm & Hro & Hbl & Ew2 & HM0 & HM1 & Hlit & Hsl). specialize (Hlit Hne).
  destruct (Hsl Hne) as (sl & Hrosl & Hsl8 & Hslb). clear Hsl. subst w2.
  assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
  assert (Hpl0 : 0 <= zlen (snd (g_path g))) by (unfold zlen; lia).
  (* to the first strlen *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
           (fun ms' => exists hv, (hv = 0 \/ hv = x_have (g_x g))
                         /\ ge_g2 err g = set_err err (set_have hv (set_msg None g))
                         /\ ge_atS1 g hv err M A Orest O0 sp gp tp lo c s m Σ0 Σ st nxt inp outp start skip how eof past
                              rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms') cf Hms HA).
  { intros ms H14. exact (geA_t14s g err M A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof past rst
                            pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms Herr Hne ltac:(unfold SEGTOP_A in *; lia)
                            EA HA0 HA1 HE3 HsA Hlo80 H14). }
  intros ms1 c1 (hv & Hhv & Eg2 & m1 & junk & u0 & u1 & u2 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & F1 & fc1 &
                 -> & Hfc1 & HI1 & Bcr1 & Blen1 & FR1 & Hhead1) HAs1.
  rewrite (ge_k_some_eq err bs g hv Hne Eg2).
  set (L1 := zlen (snd (g_path g))) in *. set (L2 := zlen bs) in *. set (PP := addr (fst (g_path g))) in *.
  set (O1 := (g_self g, GZ_STATE_SIZE) :: Orest) in *.
  assert (Hinc1 : incl Orest O1) by (intros x Hx; right; exact Hx).
  (* strlen(path): a pure callee *)
  pose proof HI1 as (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hst1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & Efr1 & Esp1 & Hlk1).
  destruct (ge_path_facts Σ m1 g O1 Orest HART1 Hlive1 Hinc1 Hpin) as (Hpsl1 & Hpacc1 & Hprng1).
  pose proof (Hstrlen O1 PP (snd (g_path g))) as HS. unfold call_contract_A in HS. rewrite Hcpc_s in HS.
  eapply (implMA_pure_seq nstep Hnobs L1 st).
  { eapply HS.
    15: exact HAs1.
    - split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    - split; [exact (ge_path_carry A Orest m m1 (fst (g_path g)) (snd (g_path g)) Hk1 Hpin Hpath)|].
      split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact Hpsl1| reflexivity].
    - constructor; [| constructor]. intros _. split; [exact Hpacc1| exact Hprng1].
    - rewrite Esp80. lia.
    - exact Esp16.
    - exact Hfc1.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact HART1.
    - split; [rewrite Esp80; exact Hst1|]. split; [rewrite Esp1; exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ Bvs) as Ec. lia.
    - rewrite Efr1. lia.
    - lia.
    - lia. }
  intros c2 (Σ2 & HA2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  (* to the second strlen *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model c2) _
           (ge_atX 0x88ad8 0x47180 (wz (A + 120)) (wz M) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0 O1 sp gp tp lo
              c s m Σ0 Σ2 st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 <= rt_credit RT Σ2 /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0))%nat))
           c2 mat_stable_true (asta_pin RT Σ2 _ _ c2 HA2)).
  { intros ms [Hpost Haft].
    exact (geA_aS1 g hv err M L1 A Orest O0 sp gp tp lo c s st st m m1 Σ0 Σ Σ2 nxt inp outp start skip how eof past rst
             pad0 pad1 junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA Hlo80 HI1 Bcr1 Blen1 FR1 Hhead1 Hfr2 Hcr2
             Hsp02 Hlv2 Hlk2 Hpost Haft). }
  intros ms2 c3 (m2 & junk2 & v0 & v1 & v2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & Hfc3 &
                 HI2 & [Bcr2 Blen2] & FR2 & Hhead2) HAs2.
  (* strlen(msg): a pure callee *)
  pose proof HI2 as (Henv2 & Hfr2' & Hk2 & Hmi2 & HART2 & Hst2 & Hlive2 & Hcl2 & Hcf2 & Hbd2 & Efr2 & Esp2 & Hlk2').
  destruct (ge_msg_facts Σ2 m2 M bs sl HART2 Hmi2 Hlit Hrosl Hsl8 Hslb) as (Hmsl2 & Hmacc2 & Hmrng2).
  pose proof (Hstrlen O1 M bs) as HS2. unfold call_contract_A in HS2. rewrite Hcpc_s in HS2.
  eapply (implMA_pure_seq nstep Hnobs L2 st).
  { eapply HS2.
    15: exact HAs2.
    - split; [exact Henv2| split; [exact Htp| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]].
    - split; [exact (ge_ro_cstr_carry m m2 M bs Hcm Hro Hmi2)|].
      split; [right; left; exact Hro|]. split; [exact Hmsl2| reflexivity].
    - constructor; [| constructor]. intros _. split; [exact Hmacc2| exact Hmrng2].
    - rewrite Esp80. lia.
    - exact Esp16.
    - exact Hfc3.
    - exact (pin_fdfs_only _ (cfg_model c2) fdfs_only_true).
    - exact (pin_mat_stable _ (cfg_model c2) mat_stable_true).
    - exact HART2.
    - split; [rewrite Esp80; exact Hst2|]. split; [rewrite Esp2; exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 Bvs)) as Ec. lia.
    - rewrite Efr2. lia.
    - lia.
    - lia. }
  intros c4 (Σ3 & HA3 & Hfr3 & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  (* to malloc *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model c4) _
           (ge_atX 0x88ae4 0x5886c (wz (A + 120)) (wz (L1 + L2 + 3)) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0 O1
              sp gp tp lo c s m Σ0 Σ3 st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11 (rt_credit RT Σ0 <= rt_credit RT Σ3 /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0))%nat))
           c4 mat_stable_true (asta_pin RT Σ3 _ _ c4 HA3)).
  { intros ms [Hpost Haft].
    exact (geA_aS2 g hv err M L1 L2 A Orest O0 sp gp tp lo c s st st m m2 Σ0 Σ2 Σ3 nxt inp outp start skip how eof past
             rst pad0 pad1 junk2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA Hlo80 ltac:(lia) ltac:(lia) HI2 Bcr2 Blen2
             FR2 Hhead2 Hfr3 Hcr3 Hsp03 Hlv3 Hlk3 Hpost Haft). }
  intros ms3 c5 (m3 & junk3 & w0 & w1 & w2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & w3 & w4 & w5 & w6 & F5 & fc5 & -> & Hfc5 &
                 HI3 & [Bcr3 Blen3] & FR3 & Hhead3) HAs3.
  (* malloc(L1 + L2 + 3): the runtime's, never NULL *)
  pose proof HI3 as (Henv3 & Hfr3' & Hk3 & Hmi3 & HART3 & Hst3 & Hlive3 & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Hlk3').
  pose proof (af_sp0_range RT AF Σ3 m3 HART3) as Hsp0r.
  rewrite gbind_mbind.
  pose proof (Hmalloc O1 (L1 + L2 + 3) ltac:(lia) ltac:(unfold O1; cbn [length]; lia)) as HM.
  rewrite Hcpc_m in HM.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HAs3.
  - exact HM.
  - apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact ge_site_m|].
    left. rewrite !unsigned_lit by (unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *; lia).
    unfold SEGTOP_A, STACK_WIN in *. lia.
  - split; [exact Henv3| split; [exact Htp| split; [exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]].
  - reflexivity.
  - constructor.
  - rewrite Esp80. lia.
  - exact Esp16.
  - exact Hfc5.
  - exact (pin_fdfs_only _ (cfg_model c4) fdfs_only_true).
  - exact (pin_mat_stable _ (cfg_model c4) mat_stable_true).
  - exact HART3.
  - split; [rewrite Esp80; exact Hst3|]. split; [rewrite Esp3; exact Hsp0|].
    split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
  - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))) as Ec. lia.
  - rewrite Efr3. lia.
  - rewrite (ge_mcost (L1 + L2 + 3)) by lia. lia.
  - lia.
  - intros r st5 cf5 (Σ4 & HA4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
    set (n := L1 + L2 + 3) in *.
    rewrite (ge_mcost n) in Hcr4 by (unfold n; lia).
    (* malloc's return to the third strlen *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf5) _
             (fun ms' => exists q : ptr, r = Some q /\ 0 < addr q /\ addr q + n < 2 ^ 63
                /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at asegs (ms_mem ms') (addr q) bs)
                /\ Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr O1)
                /\ ge_atX 0x88b0c 0x47180 (wz PP) (wz PP) (wz (A + 128)) (wz (addr q)) g hv err M (addr q) A Orest O0
                     ((q, n) :: O1) sp gp tp lo c s m Σ0 Σ4 st5 nxt inp outp start skip how eof past rst pad0 pad1 ra s0
                     s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ4
                      /\ (length (rt_live RT Σ4) <= length (rt_live RT Σ0) + 1)%nat) ms')
             cf5 mat_stable_true (asta_pin RT Σ4 _ _ cf5 HA4)).
    { intros ms [Hpost Haft].
      pose proof (geA_aM g hv err M L1 n r A Orest O0 sp gp tp lo c s st st5 m m3 Σ0 Σ3 Σ4 nxt inp outp start skip how
                    eof past rst pad0 pad1 junk3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo80
                    ltac:(unfold n; lia) HI3 Bcr3 Blen3 FR3 Hhead3 Hfr4 ltac:(rewrite (ge_mcost n) by (unfold n; lia); lia)
                    Hsp04 Hlv4 Hlk4 Hpost Haft) as W.
      eapply evt_mono; [exact W|]. intros ms' (q & Er & Hq0 & Hq1 & Hbq & Hqs & HX). exists q.
      split; [exact Er|]. split; [exact Hq0|]. split; [exact Hq1|]. split; [exact Hbq|]. split; [exact Hqs|].
      destruct HX as (mx & jx & a & b & cc & d & e & f & h & i & j & k & l & o & p & q' & Fx & fcx & Ex & Hfx & HIx &
                      [Bx1 Bx2] & FRx & Hhx).
      exists mx, jx, a, b, cc, d, e, f, h, i, j, k, l, o, p, q', Fx, fcx.
      split; [exact Ex|]. split; [exact Hfx|]. split; [exact HIx|]. split; [split; [lia| exact Bx2]|].
      split; [exact FRx| exact Hhx]. }
    intros ms4 c6 (q & -> & Hq0 & Hq1 & Hbq & Hqsep & m4 & junk4 & k0 & k1 & k2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & k3 &
                   k4 & k5 & k6 & F6 & fc6 & -> & Hfc6 & HI4 & [Bcr4 Blen4] & FR4 & Hhead4) HAs4.
    cbv beta iota.
    set (O4 := (q, n) :: O1) in *.
    assert (Hinc4 : incl Orest O4) by (intros x Hx; right; right; exact Hx).
    (* strlen(path) again *)
    pose proof HI4 as (Henv4 & Hfr4' & Hk4 & Hmi4 & HART4 & Hst4 & Hlive4 & Hcl4 & Hcf4 & Hbd4 & Efr4 & Esp4 & Hlk4').
    destruct (ge_path_facts Σ4 m4 g O4 Orest HART4 Hlive4 Hinc4 Hpin) as (Hpsl4 & Hpacc4 & Hprng4).
    pose proof (Hstrlen O4 PP (snd (g_path g))) as HS3. unfold call_contract_A in HS3. rewrite Hcpc_s in HS3.
    eapply (implMA_pure_seq nstep Hnobs L1 st5).
    { eapply HS3.
      15: exact HAs4.
      - split; [exact Henv4| split; [exact Htp| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]].
      - split; [exact (ge_path_carry A Orest m m4 (fst (g_path g)) (snd (g_path g)) Hk4 Hpin Hpath)|].
        split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; right; exact Hpin| split; [reflexivity| lia]]|].
        split; [exact Hpsl4| reflexivity].
      - constructor; [| constructor]. intros _. split; [exact Hpacc4| exact Hprng4].
      - rewrite Esp80. lia.
      - exact Esp16.
      - exact Hfc6.
      - exact (pin_fdfs_only _ (cfg_model cf5) fdfs_only_true).
      - exact (pin_mat_stable _ (cfg_model cf5) mat_stable_true).
      - exact HART4.
      - split; [rewrite Esp80; exact Hst4|]. split; [rewrite Esp4; exact Hsp0|].
        split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
      - rewrite Esp80.
        pose proof (rt_ceil_vsh RT Σ0 Σ4 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs)))) as Ec. lia.
      - rewrite Efr4. lia.
      - lia.
      - lia. }
    intros c7 (Σ5 & HA5 & Hfr5 & Hcr5 & Hsp05 & Hvs5 & Hlv5 & Hlk5).
    (* to the fourth strlen *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ5 (fun _ => True) (cfg_model c7) _
             (ge_atX 0x88b18 0x47180 (wz PP) (wz M) (wz L1) (wz (addr q)) g hv err M (addr q) A Orest O0 O4 sp gp tp lo
                c s m Σ0 Σ5 st5 nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ5
                     /\ (length (rt_live RT Σ5) <= length (rt_live RT Σ0) + 1)%nat))
             c7 mat_stable_true (asta_pin RT Σ5 _ _ c7 HA5)).
    { intros ms [Hpost Haft].
      apply (geA_aS3 g hv err M L1 n q A Orest O0 sp gp tp lo c s st5 st5 m m4 Σ0 Σ4 Σ5 nxt inp outp start skip how eof
               past rst pad0 pad1 junk4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ5
                /\ (length (rt_live RT Σ5) <= length (rt_live RT Σ0) + 1)%nat)
               ms EA Hlo80 HI4 FR4 Hhead4 Hfr5 Hsp05 Hlk5 Hpost Haft).
      split; lia. }
    intros ms5 c8 (m5 & junk5 & l0 & l1 & l2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & l3 & l4 & l5 & l6 & F8 & fc8 & -> & Hfc8 &
                   HI5 & [Bcr5 Blen5] & FR5 & Hhead5) HAs5.
    (* strlen(msg) again *)
    pose proof HI5 as (Henv5 & Hfr5' & Hk5 & Hmi5 & HART5 & Hst5 & Hlive5 & Hcl5 & Hcf5 & Hbd5 & Efr5 & Esp5 & Hlk5').
    destruct (ge_msg_facts Σ5 m5 M bs sl HART5 Hmi5 Hlit Hrosl Hsl8 Hslb) as (Hmsl5 & Hmacc5 & Hmrng5).
    pose proof (Hstrlen O4 M bs) as HS4. unfold call_contract_A in HS4. rewrite Hcpc_s in HS4.
    eapply (implMA_pure_seq nstep Hnobs L2 st5).
    { eapply HS4.
      15: exact HAs5.
      - split; [exact Henv5| split; [exact Htp| split; [exact Hlive5| split; [exact Hcl5| split; [exact Hcf5| exact Hbd5]]]]].
      - split; [exact (ge_ro_cstr_carry m m5 M bs Hcm Hro Hmi5)|].
        split; [right; left; exact Hro|]. split; [exact Hmsl5| reflexivity].
      - constructor; [| constructor]. intros _. split; [exact Hmacc5| exact Hmrng5].
      - rewrite Esp80. lia.
      - exact Esp16.
      - exact Hfc8.
      - exact (pin_fdfs_only _ (cfg_model c7) fdfs_only_true).
      - exact (pin_mat_stable _ (cfg_model c7) mat_stable_true).
      - exact HART5.
      - split; [rewrite Esp80; exact Hst5|]. split; [rewrite Esp5; exact Hsp0|].
        split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
      - rewrite Esp80.
        pose proof (rt_ceil_vsh RT Σ0 Σ5 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))) as Ec.
        lia.
      - rewrite Efr5. lia.
      - lia.
      - lia. }
    intros c9 (Σ6 & HA6 & Hfr6 & Hcr6 & Hsp06 & Hvs6 & Hlv6 & Hlk6).
    (* the epilogue and snprintf's arguments *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ6 (fun _ => True) (cfg_model c9) _
             (ge_atP g hv err M (L1 + L2 + 3) q n A Orest O0 ra sp gp tp lo c s m Σ0 Σ6 st5 nxt inp outp start skip how
                eof past rst pad0 pad1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ6
                 /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ0) + 1)%nat))
             c9 mat_stable_true (asta_pin RT Σ6 _ _ c9 HA6)).
    { intros ms [Hpost Haft].
      apply (geA_aS4 g hv err M L1 L2 n q A Orest O0 sp gp tp lo c s st5 st5 m m5 Σ0 Σ5 Σ6 nxt inp outp start skip how eof
               past rst pad0 pad1 junk5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ6
                /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ0) + 1)%nat)
               ms EA Hlo80 Henv0 ltac:(lia) ltac:(lia) HI5 FR5 Hhead5 Hfr6 Hsp06 Hlk6 Hpost Haft).
      split; lia. }
    intros ms6 c10 (m6 & n0 & n1 & n2 & n6 & n7 & n3 & n4 & n5 & n8 & F10 & fc10 & -> & Hfc10 & Henv6 & Hfr6' & Hk6 &
                    Hmi6 & HART6 & Hst6 & Efr6 & Esp6 & Hlk6' & [Bcr6 Blen6] & Hhead6) HAs6.
    rewrite (ge_mcost n) in Bcr6 by (unfold n; lia).
    (* snprintf(q, n, "%s%s%s", path, ": ", msg), returning to gz_error's caller *)
    pose proof Henv6 as [Henv6e [_ [Hlive6 [Hcl6 [Hcf6 Hbd6]]]]].
    destruct (ge_path_facts Σ6 m6 g O4 Orest HART6 Hlive6 Hinc4 Hpin) as (Hpsl6 & Hpacc6 & Hprng6).
    destruct (ge_msg_facts Σ6 m6 M bs sl HART6 Hmi6 Hlit Hrosl Hsl8 Hslb) as (Hmsl6 & Hmacc6 & Hmrng6).
    destruct LITS as [(Hf0 & Hf1 & Hfacc) (Hc0 & Hc1 & Hcacc)].
    assert (Hqlive : In (addr q, n) (rt_live RT Σ6)) by (inversion Hlive6; assumption).
    pose proof (af_acc_live RT AF Σ6 m6 _ _ HART6 Hqlive) as (_ & Hqacc).
    assert (Hz2 : zlen [58; 32] = 2) by reflexivity.
    pose proof (Hsnp [] O1 q n 0x21240 PP 0x21260 M (snd (g_path g)) [58; 32] bs
                  ltac:(rewrite Hz2; unfold L1, L2 in *; lia) ltac:(rewrite Hz2; unfold n, L1, L2 in *; lia)
                  ltac:(unfold n, L1, L2 in *; lia)) as HP.
    unfold call_contract_A in HP. rewrite Hcpc_p in HP.
    rewrite gret_mret.
    change (implMA asegs node nstep obsF
              (mbind (mret (zlen (snd (g_path g)) + zlen [58; 32] + zlen bs))
                 (fun _ : Z => mret (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs))
                                       (set_err err (set_have hv (set_msg None g)))))) st5
              (ge_Q g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1 s2
                 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) c10).
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    16: exact HAs6.
    + exact HP.
    + exact Henv6.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
      split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
      split; [exact (ge_path_carry A Orest m m6 (fst (g_path g)) (snd (g_path g)) Hk6 Hpin Hpath)|].
      split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact Hpsl6|]. split; [reflexivity|].
      split.
      { split.
        - apply ro_bytes_at; [exact Hmi6| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
        - apply Forall_cons; [lia| apply Forall_cons; [lia| apply Forall_nil]]. }
      split; [right; left; apply ro_bytes_b_sound; vm_compute; reflexivity|].
      split.
      { exists (gz_bytes [0; 0; 0; 0; 0]). split; [| cbn; lia].
        apply ro_bytes_at; [exact Hmi6| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity]. }
      split; [reflexivity|].
      split; [exact (ge_ro_cstr_carry m m6 M bs Hcm Hro Hmi6)|].
      split; [right; left; exact Hro|]. split; [exact Hmsl6| reflexivity].
    + cbn [zlen fmt_sssA length Z.of_nat Pos.of_succ_nat].
      repeat apply Forall_cons; try apply Forall_nil; intros _.
      * split; [exact Hqacc| left; exists (addr q), n; split; [exact Hqlive| lia]].
      * split; [exact (Hfacc Σ6 m6 HART6)| right; right; right; change (zlen fmt_sssA + 1) with 7; split; lia].
      * split; [exact Hpacc6| exact Hprng6].
      * split; [exact (Hcacc Σ6 m6 HART6)| right; right; right; change (zlen [58; 32] + 1) with 3; split; lia].
      * split; [exact Hmacc6| exact Hmrng6].
    + lia.
    + exact Hsp.
    + exact Hfc10.
    + exact (pin_fdfs_only _ (cfg_model c9) fdfs_only_true).
    + exact (pin_mat_stable _ (cfg_model c9) mat_stable_true).
    + exact HART6.
    + split; [exact Hst6|]. split; [rewrite Esp6; exact Hsp0|]. split; [unfold RT_STACK; lia|].
      split; [lia| exact Hsp].
    + assert (Evs6 : rt_vsh RT Σ6 = rt_vsh RT Σ0)
        by exact (eq_trans Hvs6 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))).
      pose proof (rt_ceil_vsh RT Σ0 Σ6 Evs6) as Ec. lia.
    + rewrite Efr6. lia.
    + lia.
    + lia.
    + intros len st7 cf7 (Σ7 & HA7 & Hfr7 & Hcr7 & Hsp07 & Hvs7 & Hlv7 & Hlk7).
      apply (implMA_ret asegs node nstep obsF (fun mo => conj eq_refl eq_refl)).
      unfold ge_Q. exists Σ7. split.
      { eapply asta_mono; [exact HA7|]. intros ms' [Hpost Haft].
        exact (geA_fin g hv err bs q n A Orest Σ7 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st5 st7 m m6 lo
                 nxt inp outp start skip how eof past rst pad0 pad1 len ms' EA Hhv Hne eq_refl Hq0 Hq1 Hqsep Hfr6' Hk6
                 Hhead6 Hpost Haft). }
      split; [rewrite Hfr7; exact Efr6|]. split; [lia|]. split; [rewrite Hsp07; exact Esp6|].
      split; [exact (eq_trans Hvs7 (eq_trans Hvs6 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))))|].
      split; [lia|].
      pose proof (live_keep_trans _ _ _ _ _ _ _ Hlk6' Hlk7) as Hlk'.
      cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg app].
      assert (Ezl : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
        by (unfold n, L1, L2; unfold zlen; rewrite !length_app; cbn [length]; lia).
      rewrite Ezl. eapply live_keep_perm_r; [apply perm_swap| exact Hlk'].
Qed.

(** ** gz_error's contract *)

Theorem gz_error_okA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof using LITS Hsnp Hstrlen Hmalloc Hfree Hlv_e Hcr_e Hnobs AF Hlaws client Hstk_rt Hstk_p Hstk_s Hstk_m Hstk_f Hcstk Hcpc_p Hcpc_s Hcpc_m Hcpc_f Hpc cstack_of cpc_of gbind_mbind gret_mret.
  unfold gz_error_stmtA, call_contract_A.
  intros g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 Herr Herr0 HA0 HA1 Hplen Hpin Horl HE3
         HE4 HE5.
  cbv zeta.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  remember (addr (g_self g)) as A eqn:EA.
  unfold GZ_STATE_SIZE in HA1, HE3. unfold in_int in Herr, Herr0. unfold msg_ok in HE4.
  destruct Hpre as (Hhead & Hpath & Ea0 & Ea1 & Hmsg). subst a0 a1.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by lia.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
  { rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  pose proof (af_sp0_range RT AF Σ m HART) as Hsp0r.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  pose proof (Hcstk CFree) as HcF.
  (* the message argument lies below the frame (free's unwind) *)
  assert (Hw2 : bv_unsigned a2 < bv_unsigned sp + -80).
  { destruct msg as [bs|].
    - destruct Hmsg as (_ & _ & _ & -> & HM0 & HM1 & _).
      assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
      unfold SEGTOP_A, STACK_WIN in *. rewrite unsigned_lit by lia. lia.
    - subst a2. rewrite unsigned_lit by lia. lia. }
  unfold head_cells in Hhead.
  change (implMA asegs node nstep obsF (gz_error gops g err msg) s
            (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ Orest) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
               m lo) cf).
  rewrite gz_error_split. apply implMA_gbind. unfold ge_head.
  destruct (g_msg g) as [[p bs0]|] eqn:Emsg.
  - (* an old message: freed (its error is not Z_MEM_ERROR) *)
    assert (Hge : g_err g <> Z_MEM_ERROR)
      by (intros E; first [discriminate (HE4 E) | rewrite (HE4 E) in Emsg; discriminate Emsg]).
    pose proof (HE5 p bs0 eq_refl) as Hp.
    replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hge).
    unfold msg_allocs in Henv, Henv0, Hlive, Hbd |- *. rewrite Emsg in Henv, Henv0, Hlive, Hbd |- *.
    cbn [app] in Henv, Henv0, Hlive, Hbd |- *.
    unfold msg_addr in Hhead. rewrite Emsg in Hhead.
    rewrite gbind_mbind.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (ge_atF g p err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) nxt
                inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7
                t3 t4 t5 t6 F fc) cf Hms HAp).
    { intros ms <-. exact (geA_w0s g p (zlen bs0 + 1) err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0
                             pad1 a2 EA HA0 ltac:(lia) Herr0 Hge Henv Hhead Hp Hlo HART Hcall). }
    intros ms1 c1 (m1 & junk & a3' & a4' & -> & HI1 & FR1 & Hhead1) HAs1.
    pose proof HI1 as (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hst1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & Efr1 & Esp1 & Hlk1).
    pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] Orest p (zlen bs0 + 1)) as HF. rewrite Hcpc_f in HF.
    eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
    17: exact HAs1.
    + exact HF.
    + apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact ge_site_f|].
      left. rewrite Esp80. exact Hw2.
    + split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    + reflexivity.
    + constructor.
    + rewrite Esp80. lia.
    + exact Esp16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART1.
    + split; [rewrite Esp80; exact Hst1|]. split; [exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    + rewrite Esp80. lia.
    + lia.
    + pose proof ge_mcost1. lia.
    + lia.
    + intros [] st1 cf1 (Σ1 & HAf & Hfrf & Hcrf & Hsp0f & Hvsf & Hlvf & Hlkf).
      apply implMA_gret.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
               (ge_at14 g err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) Σ1
                  st1 nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
               cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAf)).
      { intros ms [Hpost Haft].
        exact (geA_wafree g p (zlen bs0 + 1) err A Orest a2 sp gp tp lo c s st1 m m1 Σ Σ1 nxt inp outp start skip how eof
                 past rst pad0 pad1 junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA HA0 ltac:(lia) HE3 HsA Hlo80 HI1
                 FR1 Hhead1 Hfrf Hcrf Hsp0f Hlvf Hlkf Hpost Haft). }
      intros ms2 c2 H14 HA14.
      apply (ge_tailA g err msg M A Orest ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) Σ Σ1 st1
               (fun _ => True) (cfg_model cf1) c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
               start skip how eof past rst pad0 pad1 a2 Herr EA HA0 ltac:(lia) Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp
               Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg Hfrf ltac:(lia) Hsp0f Hvsf ltac:(lia) Hlkf mat_stable_true
               fdfs_only_true).
      eapply asta_mono; [exact HA14|]. intros x <-. exact H14.
  - (* no old message *)
    apply implMA_gret.
    replace (ge_k err msg g) with (ge_k err msg (set_msg None g))
      by (f_equal; destruct g as [self x]; cbn in Emsg; subst; reflexivity).
    unfold msg_allocs in Henv, Henv0, Hlive, Hbd |- *. rewrite Emsg in Henv, Henv0, Hlive, Hbd |- *.
    cbn [app] in Henv, Henv0, Hlive, Hbd |- *.
    unfold msg_addr in Hhead. rewrite Emsg in Hhead.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (ge_at14 g err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: Orest) Σ s nxt inp outp start
                skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf Hms HAp).
    { intros ms <-. exact (geA_w0n g err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 a2 EA HA0
                             ltac:(lia) Henv Hhead Hlo HART Hcall Hfc). }
    intros ms2 c2 H14 HA14.
    apply (ge_tailA g err msg M A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) Σ Σ s PMc (cfg_model cf) c2 ra sp gp tp s0
             s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip how eof past rst pad0 pad1 a2 Herr EA HA0
             ltac:(lia) Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg eq_refl ltac:(lia)
             eq_refl eq_refl ltac:(lia) (live_keep_refl _ _ _) Hms Hfd).
    eapply asta_mono; [exact HA14|]. intros x <-. exact H14.
Qed.

End GzErr.
