(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Image.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocNat.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W1.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_I.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RF_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM03 () := KReplay.lz_vm "#%iJC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW7PlainS9:RM!sG$Rep5rmrepI47Corelib4Init5Logic3and00!tY~!tY2;rregions_wf!tD~!tD29!uw$_ctx!tB~!tB2=!tB%globals!w$~!w$4!tF$area!tD~!tD3<!ud&roup!tE~!tE:shadow!tE~!tE28rstatics!|b,7Numbers7BinNums1N00I9!t_tSpec6!tV%6!|X%00!~782eq!s@49Datatypes6opt!sb$C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!u]%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!v9~oc9s_!#3m%K!uxC1C56Stdlib6ZArith6BinInt1Z2ltK!xM=Z01!u:~!xM$_base!yx>Z00!u3<6modulo!u7@2!sD=8positive!sKI3!vc>e!vE~loc5r_len!tN<3add!tO~loc;round_up_pg!t8u3Lib8RunConst4ATOP!~2<4bool00!ud~!ud$anges_free!#85~!#852ef_reservedK!uwA1C!#@v7not!#5~8or00C;!u@x!vR&4MM159!#Bl+lr_lo!x5=prod!#92~!ta$area!yB~!yB$4aptr!#8n'decidable;prod_!#94%!#9M2Z!#9M;>!s]$!#9P3!#9n,Z!sD-!uO~oc7s!#B=$!#<g9x00C!xL;3fst!sC=snd!xf~loc5rkind!xg~!xg$6r_kindK!uA~!uA+3!|7~loc4ghdr!vN~!vN$8s!#G_&4!#:e%5Lists4List2InK!#32@1!#7/y!tl&:!s,%Tree>!#8L,_In!#9a~oc;live_!t@%!v779in_or_ap!#D{~loc:s!#9q'!}p,!tV%7ListDef3ma!tS~llocA!#FN$_!v2,!#5W&8fin_maps;map_to_list!#HF/9gmap_fol!#<%2!#;H+!#;{88eq_ind_r!#:K<list!#V>~!#V>2A!#N8&!wZ6!#6L2appK!u/A!#F[G1!skB1C8!uts6RunHit:vdso_resvZ!t2yCtx6rc_inp!t-|5rc_s!t,~rc_mb!{>9eq!x&4!{X,2!#Cz~!#Cz3>!#JC,_g!#@,u6Common7RunDraw:atop!#3-%<!}R~S94PM03=!}W&Kit_A27CANSEC1!#\x&g!#JJ~!#JJ36RMLOCK!#8b~oc:s_next_rid!#:9'9micromega;ZifyClasses7rew_iff!#QX;4of_N!skB5mkrel!#7J77iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sW'!uK;>pow_pos!sNC3pow!#Gl74True!#X-=:pow!t'&!#:;;:comparison!sp>7!sL%eI!us5:ZM!wT,!s\$!y_$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#=P<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E3!#bhC2!skE7!#`^=N02!xz<8B!v|&!sH6!{K-CZ!sT$Checker_sound!sXA=!sX0!sR6!{_&4find!}9=div_mo!sG=3mul!sC=div!sC<=mod_pos_b!uC$!sM@neg!sM25!u:$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#54<1!#aex9LiaTuning9zify_doneK!x4@!#53/2!{YD5Psatz06!sOK!|s=3nat!sEC1!u2N1!#7??3!#4WE6!#DE~!#DE$3;!#Ac+B8!s\$_on!#~L~!#~L1RLIBC!#v'~!#v'1RGOT_SSP!tA~!tA2:RSSP_GUARD!#ci~oc4conc!uN~!uN3rarea_concI!#dh%9bitvector;definitions2bv!#]Kv3Lib3Mem2wa!$$_~!$$_2!uk$lr_loC=!#L;~!#L;>9NEWREGION@rnr_old_disjoint!#5^J4!#=w=3Pol!#Qd-!#wU53!#53?!#@8I!#CWF3!xJ~!xJ4group!{8$!#T?~!#T?3;!ye$!#eM$!yk~!ykL8rnr!u|$!#>n73and01!tv~!tvL>rnr_!$7%,!#V[~!#V[?>!$79'_extP!#lt~oc4mctx!#lt~lloc3ctx!vn~!vnDarea_rep!vn~!vn,et!#yu~!s>$7s_metas!vr~!vrB?!#54%!vs'!}w~!}wQ!$6B$_inv!#89~!#892!$<T$_rep!#@$|5wr_atC4ELinuxProcessSemantics?!s<23Run<run_segment!$?`~!wh%Img5psegs!|o~loc7cellva!$2,~!s>$9cell_rea!$5{~loc:get!$C+%K!vW~!vW-1!zb}8bytes_at!#A$~!#A$32b8!{}K>Riscv!sE+5wviewI!scJ<MemImageType7S!|g%00!tJZ<find!}U'C!#Lb?;bv_unsignedC!t{W<seg_wri!$2`$!t~Y?!ty&_byte!#48M!tW09seg!sg$s!#mL<to_N!#^Q<sub!tHX8!tH$ase!#n&76!#~N$!#kw75False!$4h3!sC%9!sC$!sb$!}t~oc6!#3%$00!#<X~!#<XJ:rnr!$Ph&!ul~oc8s!t5'!$'|%!#gx%;from_!s2%!$%\;2i!#7a~loc7!wZ&!#5C~!#5C$4<!wW/A!#:9'!v<&!zY97f_equa!#h,<6of_na!$<c<6lengthI!#cK?!tJ4Peano2lt!#9\|3mrd!$5M7nth_error!#ykA;!#zX%_rev!$2=8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#{qD!$7xw!$&?%8PropExec7seg_ro!#|f85Nat2Z6inj_lt!sH>!#|i,!#p&;add_0_r!sl>8inj_suc!#bg~!#bg1?!#IC,_ext!#6n~!#6n@:DROP!#Y:&d!#Y:$!t\~!t\M>rd!#N#~!#N#%!#GF&!s,%Tree7optr_i!$B;~loc@c!$CK$meta_h!#Iv~!s>$<c_avail!t>$!uP~!uP%!uK$are!uP~!uP+!t=0tail!t=~locB!vg/!$lS%!#Bq~c6active!#C~~oc8brkstate!#RN~lloc5c_brk!vP~loc6m_prev!|_~loc<get!xr%rec!uF~!uF%next!w_~loc5m_mem!{1~!{1$!u?~!u?'6g!w]$!$Eh9x!#lt~!#ltB!#:{9old!#FDx4Step8rw_cel!${H~!${H24RCTX!#B&~!#B&2ctx_head!u_&!vkx3Arr6u64arr!#\e~!#\e37!#8N$s!tC~!tC56usage!vh~5u8!vg~!vg8:unmap_seq!vj~!vj68bounces!tD~!tD6>ctx_tail!{z&!#5e'!$^w1seq!#RC6:!#TC$_seq!#e;~!#e;4pw!t]?map!t]~!t]6wz!#<e~oc5!|w$!t2~loc9!{_+!t6~loc7!{O&!|l~!|l6!$,^%e!#\n<!$u#$!#\N16Specif7sum!$}M%!#Uv<!$Tp';!#:q~94PM22!#:v&_fpCr!$e9&!$5@'2!$3DE7!#}F~!#}FB!#?S&!sq%!#c9~!#c96<!s]$_on_sub!#:[x5Cells:!u[%siz!$`m~!$`mA=r!#?u$!so%!$QsD5!ty~!tyB<ru8!tx+I!w_~4cell00K!t1~!t1%2!$+#~!$+#1RNEED_LOCKS!uO~!uO&4!$'I~!$'I&:RPAGE_SIZE!uH~!uH&!$#py!%7|'3CA!$gfB9and_morph!#lYBeq_if!%Mp~!%Mp3!$9m&!#na75proj1!uTCnot!uT&!w0~nst6SECRET!#@U~oc8a_nslot!#`f~loc6NSLOTS!uB~loc8AREA_HDR!#E8~oc9META!~+$!#O8~!#O84meta!#UJz!uV/4aadd!#4W~!#4W$5!v\~!v\55zeros!$`kM3!#J]~oc7m!#jx$!t4~!t4%freed!w1~!w159!zg$word!$]A~!$]A2!$Fz'!$4s<lan!#t#~loc<g_!#]W$_idx!#eQ~!#eQK:rd!$2u'!#G7~!#G7Awr_at!sn%!#No~!#NoB!$AA&!sq%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RMallocKit_A2.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Export MM14.MallocKit_A2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Section PEXT.
Variables (st st' : mstate) (P : N -> Prop).
Hypothesis HP : ptrs_in P st.
Hypothesis Hconc : forall q, P (fst q) -> conc st' q = conc st q.
Hypothesis Hctx : ctx st' = ctx st.
Hypothesis Hmetas : s_metas st' = s_metas st.

Lemma rpw_extP p : optr_in P p -> pw st' p = pw st p.
Proof. destruct p as [q|]; cbn; intros H; unfold pw, oconc; [rewrite Hconc by exact H|]; reflexivity. Qed.

Lemma rget_meta_rec_extP g : get_meta_rec st' g = get_meta_rec st g.
Proof. unfold get_meta_rec. rewrite Hmetas. reflexivity. Qed.

Lemma rmeta_cells_extP g : meta_cells st' (get_meta_rec st g) = meta_cells st (get_meta_rec st g).
Proof.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & _). destruct (H8 g) as (X1 & X2 & X3).
  unfold meta_cells. rewrite !rpw_extP by assumption. reflexivity.
Qed.

Lemma rmrep_ctx_extP m : rmrep_ctx st m -> rmrep_ctx st' m.
Proof.
  intros H. destruct HP as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _).
  assert (E1 : rctx_head_cells st' = rctx_head_cells st).
  { unfold rctx_head_cells, rsecw. rewrite Hctx. rewrite !rpw_extP by assumption. reflexivity. }
  assert (E2 : actives st' = actives st).
  { unfold actives. apply map_ext. intros a. unfold active. rewrite Hctx. apply rpw_extP. apply (H6 (Z.of_nat a)). }
  assert (E3 : usages st' = usages st). { unfold usages. apply map_ext. intros. unfold usage. rewrite Hctx. reflexivity. }
  assert (E4 : unmap_seqs st' = unmap_seqs st). { unfold unmap_seqs. apply map_ext. intros. unfold unmap_seq. rewrite Hctx. reflexivity. }
  assert (E5 : bouncess st' = bouncess st). { unfold bouncess. apply map_ext. intros. unfold bounces. rewrite Hctx. reflexivity. }
  assert (E6 : ctx_tail_cells st' = ctx_tail_cells st).
  { unfold ctx_tail_cells, brk_word. rewrite Hctx. destruct (c_brk (ctx st)) as [| |rid off]; try reflexivity.
    rewrite (Hconc (rid, off)) by exact H7. reflexivity. }
  unfold rmrep_ctx in *. rewrite E1, E2, E3, E4, E5, E6. exact H.
Qed.

Lemma rarea_rep_extP m a ar : (s_areas st) !! a = Some ar -> rarea_rep st m a ar -> rarea_rep st' m a ar.
Proof.
  intros Ha (A1 & A2 & A3). destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & H9 & _).
  destruct (H9 a ar Ha) as [Pa Pn].
  unfold rarea_rep. rewrite (Hconc a Pa). rewrite (rpw_extP _ Pn). split; [exact A1|]. split; [|exact A3].
  intros k Hk. rewrite rget_meta_rec_extP, rmeta_cells_extP. apply A2. exact Hk.
Qed.

Lemma rgroup_rep_extP m b gh : (s_groups st) !! b = Some gh -> rgroup_rep st m b gh -> rgroup_rep st' m b gh.
Proof.
  intros Hb (w8 & R & Hw8). destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H10).
  destruct (H10 b gh Hb) as [Pb Pg]. exists w8. rewrite (Hconc b Pb), (rpw_extP _ Pg). auto.
Qed.
End PEXT.

Lemma rbytes_at_agree m m' A bs : bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m' A bs.
Proof.
  intros (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rwr_at_agree m m' A n : wr_at (run_segments psegs rc_inp rc_sp rc_mb) m A n -> agree_on m m' A n -> wr_at (run_segments psegs rc_inp rc_sp rc_mb) m' A n.
Proof.
  intros (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold wview. rewrite (AG (A + i)) by lia. apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree m m' A cs : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' A cs.
Proof.
  intros [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree m m' A ws : u64arr (run_segments psegs rc_inp rc_sp rc_mb) m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr (run_segments psegs rc_inp rc_sp rc_mb) m' A ws.
Proof.
  intros [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree m m' A bs : u8arr (run_segments psegs rc_inp rc_sp rc_mb) m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr (run_segments psegs rc_inp rc_sp rc_mb) m' A bs.
Proof. intros [HB HW] AG. split; [eapply rbytes_at_agree; eauto| eapply rwr_at_agree; eauto]. Qed.

(* [comment removed for export] *)
Lemma rmrep_agree : forall st m m',
  rmrep st m ->
  agree_on m m' RMLOCK 4 -> agree_on m m' RLIBC 0x418 -> agree_on m m' RGOT_SSP 8 -> agree_on m m' RSSP_GUARD 8 ->
  (forall a ar, (s_areas st) !! a = Some ar -> agree_on m m' (conc st a) 4096) ->
  (forall b gh, (s_groups st) !! b = Some gh -> agree_on m m' (conc st b) 9) ->
  (forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> agree_on m m' (r_base r) (round_up_pg (r_len r))) ->
  rmrep st m'.
Proof.
  intros st m m' (WF & CX & GL & AR & GR & SH) AGL AGC AGS1 AGS2 AGA AGG AGR.
  split; [exact WF|]. split; [|split; [|split; [|split]]].
  - destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    unfold RLIBC, RCTX in *.
    split; [|split; [|split; [|split; [|split]]]].
    + eapply rrw_cells_agree; [exact C1|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C2|]. rewrite L1. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C3|]. rewrite L2. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C4|]. rewrite L3. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C5|]. rewrite L4. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact C6|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RLIBC, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]].
    + eapply rrw_cells_agree; [exact G1|]. eapply agree_on_sub; [exact AGL| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G2|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G3|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G4|]. eapply agree_on_sub; [exact AGS1| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G5|]. eapply agree_on_sub; [exact AGS2| lia| cbn; lia].
  - intros a ar Ha. destruct (AR a ar Ha) as (A1 & A2 & A3). pose proof (AGA a ar Ha) as AG.
    split; [|split].
    + eapply rrw_cells_agree; [exact A1|]. eapply agree_on_sub; [exact AG| lia| cbn; lia].
    + intros k Hk. eapply rrw_cells_agree; [apply A2; exact Hk|]. unfold meta_cells. cbn [cells_size csize Nat.add length].
      unfold AREA_HDR, META_SIZE, NSLOTS in *. eapply agree_on_sub; [exact AG| lia| lia].
    + eapply rrw_cells_agree; [exact A3|]. eapply agree_on_sub; [exact AG| lia| cbn; lia].
  - intros b gh Hb. destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. cbn. exact (AGG b gh Hb).
  - intros rid r Hr Hk. destruct (SH rid r Hr Hk) as [HWr HB]. pose proof (AGR rid r Hr Hk) as AG. split.
    + eapply rwr_at_agree; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply rbytes_at_agree; [exact Bt|]. cbn. eapply agree_on_sub; [exact AG| lia| lia].
Qed.

Section NEWREGION.
Variables (st : mstate) (m m' : mem) (x len : Z) (k : rkind).
Let rid := s_next_rid st.
Let L := round_up_pg len.
Let r0 := mkRegion k x len.
Let st' := fst (new_region k x len st).

Hypothesis MR : rmrep st m.
Hypothesis PT : ptrs_in (fun r => r <> rid) st.
Hypothesis FRr : (s_regions st) !! rid = None.
Hypothesis FRs : (s_shadow st) !! rid = None.
Hypothesis X0 : 0 < x.
Hypothesis XA : x mod 4096 = 0.
Hypothesis LEN : 0 <= len.
Hypothesis XC : x + L <= ATOP.
Hypothesis RF : ranges_free (live_ranges st) x L = true.
(* [comment removed for export] *)
Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < x \/ x + L <= a) -> m' (wa a) = m (wa a).
Hypothesis ZF : k = RKGroup -> forall a, x <= a < x + L -> m' (wa a) = Some (b8 0).

Lemma rnr_regions : s_regions st' = <[rid := r0]> (s_regions st).
Proof. reflexivity. Qed.
Lemma rnr_lookup_new : (s_regions st') !! rid = Some r0.
Proof. rewrite rnr_regions. apply lookup_insert_eq. Qed.
Lemma rnr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. intros. rewrite rnr_regions. rewrite lookup_insert_ne by congruence. reflexivity. Qed.
Lemma rnr_lookup_inv q r : (s_regions st') !! q = Some r -> (q = rid /\ r = r0) \/ (q <> rid /\ (s_regions st) !! q = Some r).
Proof.
  intros H. destruct (N.eq_dec q rid) as [->|NE].
  - left. rewrite rnr_lookup_new in H. inversion H. auto.
  - right. rewrite rnr_lookup_old in H by exact NE. auto.
Qed.
Lemma rnr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. intros. unfold conc, get_region. rewrite rnr_lookup_old by assumption. reflexivity. Qed.
Lemma rnr_conc_new off : conc st' (rid, off) = x + off.
Proof. unfold conc, get_region. cbn [fst snd]. rewrite rnr_lookup_new. reflexivity. Qed.
Lemma rnr_shadow q : get_shadow st' q = get_shadow st q.
Proof. reflexivity. Qed.
Lemma rnr_lr_lo_new : x <= lr_lo r0.
Proof. unfold lr_lo, r0. cbn. destruct k; lia. Qed.

(* [comment removed for export] *)
Lemma rnr_old_disjoint q r : (s_regions st) !! q = Some r ->
  x + L <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= x.
Proof.
  intros Hr. pose proof (In_live_ranges st q r Hr) as HI.
  unfold region_live_range in HI. unfold lr_lo. unfold PGSZ in HI.
  destruct (r_kind r); (pose proof (ranges_free_In _ _ _ _ _ RF HI); lia).
Qed.

Lemma rnr_regions_wf : rregions_wf st'.
Proof.
  pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (RFimg : ranges_free ref_reserved x L = true).
  { apply ranges_free_intro. intros b n HI. apply (ranges_free_In _ _ _ _ _ RF). unfold live_ranges. apply in_or_app. left. rewrite (rstatics_reserved _ RS). exact HI. }
  split; [exact RS|]. split; [|split; [|split]].
  - intros q r Hq. destruct (rnr_lookup_inv q r Hq) as [[-> ->]|[NE H]].
    + unfold r0. cbn. fold L. repeat split; try lia. exact RFimg.
    + exact (WR q r H).
  - intros q1 r1 q2 r2 H1 H2 NE.
    destruct (rnr_lookup_inv q1 r1 H1) as [[-> ->]|[NE1 H1']]; destruct (rnr_lookup_inv q2 r2 H2) as [[-> ->]|[NE2 H2']].
    + congruence.
    + cbn [r_base r_len r0]. fold L. pose proof (rnr_old_disjoint q2 r2 H2'). pose proof rnr_lr_lo_new. lia.
    + cbn [r_base r_len r0]. fold L. pose proof (rnr_old_disjoint q1 r1 H1'). pose proof rnr_lr_lo_new. lia.
    + exact (DJ q1 r1 q2 r2 H1' H2' NE).
  - intros a ar Ha. destruct (WA a ar Ha) as (r & Hr & REST).
    destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct (P9 a ar Ha) as [Pa _].
    exists r. rewrite rnr_lookup_old by exact Pa. auto.
  - intros b gh Hb. destruct (WG b gh Hb) as (r & Hr & REST).
    destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10). destruct (P10 b gh Hb) as [Pb _].
    exists r. rewrite rnr_lookup_old by exact Pb. auto.
Qed.

Lemma rmrep_new_region : rmrep st' m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_PM03 ()) [] "#'}Ep%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p,2MRg0000S10p,4RCa1p,2rcp,2stp,1mO4g001`S11g002;S12!sM4O3S13Q!sG$41S14!sn:S15!sK%5eS16!sK11mO3S17!sF%7]S18!sk<9!sK%9SS1:!sK,!sF&3S1;g00;JS1<!sC7=O2S1>O2S1?O2S1@O2S1AQ!uq33st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!vU'=A!vs8C!sD%?4S1Dg00?RS1Eg00A9S1Fg00ASS1GQ1EO1g00B5S1HQ1DQ!sI$BIS1IQ!s\$B]S1Jg00C6S1KQ1EO4S1Lg00CTS1M!sW$JQ!s?+Nf1g00CmS1O!tT%1O6g00EUS1PQ1Ef0O2S1QO3S1R!tj%F7S1Sg00FSS1Tg00G1S1Uf1O1O2S1V!um$Fg00HVS1Wg00I4S1XQ!sH%g00ITS1Yg00J2S1ZQ!s%Cg00JWS1[O1O1S1\O1S1]O1S1^O1S1_O1S1`!sA%aO1!s$%S1bO1S1cO2Q1TO3S1d!u+%K<S1eQ!u#$KXS1f!u#%!t|$eg00M<S1g!tt,MYS1hQ!sL&1S1iO2g00OCS1j!wv$!uc%k!u`%PgS1lg00QGS1mg00S1S1n!xL&O1!s{&Q1iO3g00ThS1oO3O2!s$%pB1000i201rpB1120i213rid!s3$1S1p!tp$DQ1E!s+'FQ!xp&Q!xk'Q1LQ1Nf3Q!x0-Q!x'%2O2O3S1q!s]>2!s]6!uT$r!t~$UHS1s!se$Df5f3O3!v>$UaS1tQ1eQ!vS%5O1Q!vN%5!vN%uO2S1vg00V;S1wf3!w2%!sU'3!sU+3O!yN&xQ1w!sc$!v2+!s+/i222r2!v2$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S1y!xh%WnS1z!ui$WO2S1{g00XNS1|!v2'|!v2&{Q1|Q1Ig00Z3S1}g00[V!|;'Wg00\4S1~O4S20g00\!|V/WQ1~g00\nO6S21Q1|O4S22Q1MQ1}Q20Q!s:+3!|z$]LS24!w91|!|u$25!w9$_2S26!wg$E!|\%!x%:g00_LS27!uR%f3O!xp2QO3S28!{I%!{`%_iS29!sU,S2:O2S2;!sI'gQ2:Q!|I%!wd$0!x;$2<!|6&F!u`$X!sK,TO3!s?$s!{n%`FS2=g00alS2>f0!y?$cQS2?O3S2@O1S2A!t5$wf0O1!xy&0O1Q2:!{t'!{z'0120!|&,62a!|'%6i271a!s1$7S2BQ!x:$e7S2C!vC&2C!x:+2CQ1I!wF,2CO4S2D!wZ0!s:%E!wZ$f\S2F!wZ02C!wZ%GO3Q!wU/!vp%2@!s+$!vY2YQ1^O1S2HO2Q!vU%!vR-!s<$1T!~Z/!u^182gh!uS$8i291b!s1$9S2IO2S2JO2S2KO2S2L!#9F%CQ2L!tL$pQ2K!s:&!s1%1Q1yQ2J!s:&!s1%1Q2BQ2I!s:%!s1&W!{>%hCS2MQ1z!s7%O2S2Ng00hZS2O!s9%f1f0O4Q!#5&,O3S2Pg00i:g00k2S2Q!vY&p,1xp,1Lf2f1p,2RFg00l\Q!sx$m:S2R!sN&g00ncQ!}M&EO2S2SQ2NQ2Sg00o?Q!zc&Ef0O3O1i2:2kr!vL$:g010o!{k+g011L!#:o0!{i-5O4S2TQ!u=+2f1O4S2Ug011cS2VQ2M!tC$UQ!tf+O3!s;-TO3g012=S2Wg012[S2XQ2NO1S2Y!v'/Q2Y!s['!t8'3f2O4f0O3i2;1l!u0$;f0!t5,g013;!#>>3f@O4O6O3O5!tS-!vx'O3eO7i2<2HI!sv$<i2=1n!s1$=!s+$9!tJ%Q2PQ!#7A&!wT'O2S2Zf2!#7%&!v#$2p,1x!#6l/!so$1129f0!{0$!#<w-b!~h%[!#<R%2\Q1YQ2[O1S2]Q2VQ1F!uv/Q2\Q2]O4S2^Q2^!vr,^g0157S2_!y#$15TS2`!s^0!tE3!#>Y@164S2a!s4$!#>_$2bO1S2c!#>I&!s$7!t1K!s~%2a!t%+dO1S2e!t%>4S2fQ!uFY2a!#3>%g!t-=S2hQ1cO4S2iQ!vT\2aQ1]!t2=!t6%j!swR!s/'!vK-k!t2A!sK%lO4S2mg016YS2n!|h&oO3S2pO3S2q!}4$79g018]S2r!|~+g01:=S2s!s7/;\S2t!#4M/uO3S2v!sj$=;S2w!z?%O2O3O3!|/&2ZQ2\!#?~'!zr%!{}+f1Q!w8$g01=US2x!{I'^Q2i!{8,iQ2vO3Q!sE,f!sE3_!s/$qQ!t_%yO3!|=-i!sS9p!sS&zO3Q!u/&i!u/%!u32h!u3,!y3$2S2{!u6+2Q2jQ2lQ!u10m!t=,m!u16!sE1y!sE0i!sE3z!uB0m!sE3!uB%o!uB$!u?,m!u?,!uA0j!uA,jQ2lO2S2|!uA'g01=op,3lenO1Q1e!s1%Q1h!s:'!sI$?k!#Hh%!#=%&!#3RM!s%?!{@%!s%5!sA>!s%0!{r<S2}!sA;!s$MQ!#KW-2~!uo$!s8'!uy~!uy%2aQ!u:gS30!xU&AW!#Ti'p,2m'p,2MRQ1W!#Ne&1C]S31f0O2Q1Sf0Q1gQ3!u]%\O1S3!#B6&,2AGf1Q2w!sa$!y=-!#Bn$p,1L!s=/3S33eS34Q3!ze$1Dg01ENS35!#<i&!s^%Dp,3ridQ!s>,3S36eS37Q36g01G7S38Q36!t3%g01G^S39!s[%O1Q39!s`-1S3:O3S3;g01H<S3<!#Hc$!t6%!sS%!sl$O!#Oc$Dg01Ha!#D|%39f1!sI$f0O1O3!sZ%f1f0O3g01I>!s1$2O3i2>1ypB012>i2?1x!s1$?!u;'!tg,!vE%!s7,O2!tw,Q3:!sF':O2O<f0O4S3=Q!u/$I_S3>!uK1?!#K1$!sT$S3@Q3>!t5+!s?&!t5-S3Ag01JBS3Bp,1x!#4p$3C!sP%!~[%S3D!s_&!sC%E!s4'X!sX-FO2S3G!#P>-S3Hg01K3!{h'!#:5$3I!s6$`O1S3JO2S3KQ1S!tc$IO2S3L!tq'J!yu$Q1Tg01K[Q3I!s9$S3M!#Ac&S3N!s/'O!s['!si$Pg01L8S3Qg01LT!s`%f1O3pB0000i2@2Ha!wM$@S3RQ3PQ3Q!sf'M!#Bh/@S3S!{$$g01M8S3Tg01M^S3U!t:'O2Q3LeO1S3VQ3NQ1WQ2ng01N?S3WO1Q2XQ3WO1g01NkS3XQ1Wf!w7$Yg01OIS3Z!yr$g01OgS3[g01PKS3\!s;'Q6S3]g01QUS3^Q3^g01R5S3_g01RUS3`Q!sQ&Q3]Q!sG$Q!sB$S9S3a!sB;]S3b!{}%THS3c!#@F2!#BN+!s+1!#?A+!sM+!~I$d!#3K4!#B{5S3fO2S3gg01TkS3hg01URS3i!tL$[O2S3jO4g01V5S3kO7Q!u59Q!u0$Q3jg01VUS3lg01W<S3m!s<$gQ!uD%32O2O3O4Q3kO7O7S3ng01W_S3oQ3^O1Q!vU9!tAB!vF%TO2S3pQ3hQ3j!t/&S3q!t|CQ!tw$XA!so,3IO2g01XdS3r!{n&sO3S3t!u+-uO8g01YB!t%,_O2S3vg01Ydf0f2!~n$lQ1o!#5m%lg01ZVf0!#J~$oO3dg01[B!u/%f1O3O4S3wi2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!|;$!#5p$1Q1eQ3f!#8K0fQ!#8C&S3x!#X8'!{R%yQ1Sf1!|h$O2S3z!|m-Df0f;f:O2S3{i2E7__arith!tJ$Ei2F6__sat3!s6$Fi2G!s6%2!s6$G!s<'H!s<%4!s6$Hi2I5cstr0!s5$Ii2J4cstr!s4$Ji2K8heq_rid!sF%Ki2L7!s8&!s7$Li2M5heq_L!s5$MQ3zeQ!#:1$37Q36Q3=Q3;Q3?Q!#6T03AQ3CQ3Hg01[aS3|!#5m,}!#Z7$!v[$c!#d;$3~O1S40!#;M'xQ1gg01\BS41!#Fj$\_S42!sk,43O2Q3FO2O3!#5H%44g01]<S45!sL-6!#6G%!s4%7Q11Q3GQ1SQ3F!s:$O2S48!sg'9g01]cS4:!sg-;!sg$!tt$2S4<!x8$!s7$3F!#DG$3F!sB$!#7$'4=g01^JS4>!sl-?Q3~!uh&43!uh$!sT'@g01_0S4A!sT-B!sT,3Fp,1x!sU,Cg01_VS4Dg01`2S4E!s]-FeS4GQ4Ff4Q2wQ3TQ!#7;$!u]%Q47eS4HO1S4IQ48Q!#N_%WQ2`Q3Wg01a\S4Jg01bHS4K!#5f$c1S4L!s1&ZS4MQ!s%-g01d9S4NO1O1S4OO1S4PO1S4QO1S4RO2S4SQ!sn$Q!si$Q4PO2S4T!s4'NO2S4UO3O3g01dXS4VO2!tY%Q4J!s_1QO2S4W!s:'!sh+MQ!tK$2S4XO3O3Q!sh%nQ3WO1O3O3S4Y!#9c,eDS4Z!vo$XQ1Wf!xf$[f1!s5&3O2S4\O4S4]Q!#9x%Q3[!#4r8nQ!#66'[!#9I9ebS4^!#6RU!#7]$!#8R$!#>Z%2S4_!s9&!#Q|&2S4`O3S4aQ3h!#6=%2jO2S4b!#6'%!t4G4b!sa'lO2O3Q3hQ4_!#6k+4c!u\B!t2BpQ3l!sw,S4d!su+!v7Xj!su0!sSA!v6&!#:,&O7O8S4eO8S4fO8Q3vQ3w!#89$!#8,$!#7|$!#7t$i2N4__x!#d,$Ni2O4__x3!s4$!#Wx'WQ3x!#]]'f2!yQ%g!#P5'2|f2!|}$1SQ1T!sD%h!sV$Sf3f4!#^#'4f5O2S4if3!#3A-j!s/'k!#8a-!s+$N!s+$Of0p,1Lp,1xf?f>fBp,2X0O6S4l!#8q&P2H!#7p$!#_T$Sf=!#F/$!tl$Zf=!#5J$mei2Q2H!#8q$Qi2R2H!#9K$Ri2S2H!#9G$Si2T2H1!s2$T!sz%i2U1H!s1$U!s+$!s2%I!s+$J!s+$K!s+$!#8{&!tQ%1!tQ01!tQ%neO!vz%@!s+$7g01fFS4o!#Mz'Q31Q32O4eQ!#M~,h>S4p!#<Y/4p!#C622aQ1_!#BL/4q!#N?0!#:^MQ3KQ3OQ3RQ3SQ!#FR,Q!#FM-Q3Y!#3?C!#BD\!uT4!#EL'!#E1$S4r!#E414sO2S4t!{p0!|rG!~{&t!tH&!vU$!#Dh,4u!~u,u!|\C!w|+Q4s!ww1sQ!wV'S4vQ!#A60Q3{!sk$E!s+$F!s+$G!s2-!z/C!#@+QQ3}Q44Q46Q49Q4;Q4=Q4?Q4@Q4BQ4CQ4GQ4FQ!#;x1!#9O+Q!#8~D!vQ-!#4/D!#4#$!#3w24vQ!~o=Q!~X'!s+$PQ4me!s0$Q!s+$R!s+$S!s+$!}x&!s+$!}sI!}Y4Q!}T/4pQ4q!}T2inS4w!x[1w!z~$]O1S4x!};~!};~!};4!#Oa1!}P0!#jG>4yO2S4z!}L[z!}L'xO2S4{!}O0|!}OYy!wr1yQ!wj'S4}!}O~!}O~!}OM|!#@qB!#@9V!#Bt/hO2S4~!#BtN~!z+'cO2S50!#Bw3!#3R+eO8S51!#3WY}!#@P%4g!#kq'2{!#@G%!#?k&!#?hIC!#?h%!y2-!#43~!#433wQ4x!#431kaS52!{?052Q!#4'~!#4'~!#4'3!#4$'!#>3353O2S54!#3eY54Q!#3Z055!#3ZW53!wA13!#3Z+56!#3Z~!#3Z~!#3ZI!vQ-!#>'Z56!#>'~!#>'[!|P%4eQ1}Q!$9W4!s:$22Q23f1Q!$8P-25O3!}Q/mVS57!$,%$!zk$8f0O2S59!yE,8!#WV%O2g01o9!$,a44f3f]f2O7Q!$9AGQ!$9<'5!$9<65:!sd'WQ!th'5O2!$7j-9!sf,S5;O2O3S5<!#``'Q5;O2S5=!s7'gQ5;!u9$Q!$9T3!s?'!$9T&2A!#\<&T!t;&O2S5>!sZ0!tS&!s^-e!tj/!t1$!#vf,5?!|y'@!s/%O!$74,!vOS6!vO8A!vO56!vO96O3S5B!vO%C!vO-BO2S5D!vO-B!vO;B!uo-!uH5!u:%g020nQ3r!$+n%S5EO1S5F!zu$g021QS5G!$Bl$p,1mQ!s3'O3S5Hf0!v+M8!v+8I!v+58!v+98O3S5J!v+%K!v+-JO2S5L!v+-J!v+;J!v+:!u7J9!u73rO3S5M!u759!u7+1!u7/9O3S5N!u7%O!u7-NO2S5P!u7-N!tv&i!u73N!{f1!#g'$2=Q2>!t8%?O3S5Q!$%^%!$N-$dQ1k!u`,!ud%FQ!xM&Q5Gf7!xH/7!xH'Rf0!v1G;O!$Jy63O2S5SO3S5T!v;5<!v;+4!v;/<O3S5U!v;%V!v;-UO2S5W!v;-U!uz&hQ1ff4!zp%X!vG3U!vG=4!vG+Y!vG&!#3F&4!~`%Z!sq0!tv&!su+S5[!#3I+4O1Q!tK%!#3I-\!w63!uy3=!uy+5!uy/=O3S5]!uy%^!uy-]O2S5_!uy-]!t]&u!um3]!um=5!um+`!um25!u+%a!um35!um1b!tL$v!ua1c!yo>;!yo/;!yo'd!yo&!v+,?!v++7!v+/?O3!v%%e!v%,!sC+@O3S5fO2S5g!v6-f!y1/8!y1%h!vB3f!vB=8!vB+i!vB28!ue%j!vB38!vB1k!y1,8O1Q!tK%!vN/l!y/4!uN1AO3S5mO2S5n!uN-m!uN/9!uN%o!uN3m!uN=9!uN+p!uN29!te%q!uN39!uN1r!uN,9O1Q!tK%!uN/s!xt<?!xt/?!xt'tf0!uq3CO3!v1,g!s>,DO3S5u!ux/<!ux%v!ux3u!ux=<!ux&!uu2<!u4%w!uu3<!#>p8<O1Q!tE%!ur/x!x@5!u5-EO3S5y!u5/=!u5%z!u53y!u5==!u59=!tO%{!u53=!u59=O1Q!tE%!u5/|!x#:C!x#/C!x#'}!x#&!uX-GO3S5~!uX/!xU%!$Up1!sU'HO3S60!ub=@!ub9@!t|$61!ub3@!ub9!s=$!t[$@!w5$62!un263!w{0!tu4IO3S64!tu=A!tu9A!t'%5!tu3A!tu9A!tu+A!tu%6!tu37!wc8G!wc/G!wc&68!#6Z'!u@/KO3S69!u@=D!u@9D!tN%:!u@3D!u@9D!u@+D!u@%;!u@3<!w5-!tM-E!tM9E!s[%=!tM3E!tM9E!tM+E!z;'!tJ/>!vb6K!vb/K!vb'?f0!tm0G!tm9H!s~%@!tm3H!tm9H!tm+H!tm7A!v7+!t-'I!s?%B!t-3I!t-9I!t-+I!t-7C!us4O!us/O!us'Df0!tQ,K!sb%E!tQ3L!tQ9L!tQ+L!tQ7FO2!so3M!so9M!so+M!so5!u=2S!u=/!s3$O3!{k/1UfO!t49P!t4+P!t45g022n!#S@4YfXfQp+01CfWfMO9!st$wfQO!$c9&Q!#@O-Y!$`]$g024dS6G!#G[+ZO3fRfNO!$LS,1wfRO!$j#/R!tn+R!tn%p!$Z3&,2AGfX!#ZUJB!t_,`O3Q1cfLO3S6HQ!$Ag,!sI,a!sI$O!#|@+6I!#[@&BQ1UfZ!vk&S6J!sd'!s;$O2!sv01Uf\!sP+K!$k}0S6L!#aF4p-0!wx$!s%4!$-P8!$/l'RO1S6MO1S6NO1S6OO2S6P!sR06MO2S6Q!s:%g0279S6R!s1&b!s-%8C!$+F&6SQ4SO3!sg'WQ4UO3S6T!$QJ%!$02=MQ6OO1S6UO2S6V!tP1NO2S6!$0N'S!$0W,!sh/!u2$X!t@$O3S6Y!tB0!$0d,6Z!#_6+Z!s`$!s+-!$0\$5O2S6[f7g028aS6!#_N$O4f2!sL07O2S6]f3Q!sG+O4f1!su66O2S6^f7!sO,f7!sA&4O2S6_O4O4S6`!#f=C!$12K]O2S6a!$1,&!y\$bO3S6cQ3h!s<'dO2S6d!$/G&6e!$0>e6a!su+f!sua!uC-3!tw$gQ!#nK&6!$3+&S6h!u&dhQ6g!su+i!sua!vu%kO2S6jg029?S6k!u@&6aQ6gO3S6l!t;+m!t;D!#ksU6j!$FH06n!#kEL6j!w%$!#kE+6o!tqYg029fS6p!sB7f9O6!u9Bd!#tn+30O2S6q!uD+r!#t-,!#v1:d!#mJ/S6sO8S6tO8!s$,!#j3Li2V4__x4!s4$Vi2W4__x5!s4$Wi2X4__x6!s4$Xi2Y4__x7!s4$Yi2Z4__p!$H1$Z!#7B;1e!$6G$!~~$uf2O2S6v!$6v%5O2S6w!sI&7Q1cO2!#`f$eQ1Tf8O2S6x!#==$f7Q1gf8f9O2S6yO3S6zQ11Q1ef8!sl%{Q1Sf5!sK$!#9H%|O!t:$}Q11f=!sP$!w1$O!$8C&!t,$~Q11Q6xQ1Sf8!$I`%!#9}/70!#wM1!s+;!#mY1!s+$V!s+$W!s+$X!s+$Y!s+$Zf0Q2~!#=O%_O!#a5/gO3S71Q1Uf_O1!#XL'g!#?`-p,1xfdf>fCfOfSfWfcfh!#xm$@!xR$!#rE;i2[!$K9$5!s6$[i2\!s6%!#yM$\!#nyA!#?2H6HQ!#>M'6JQ6LQ3|Q1Uf[!#B@&!$J]&!#>>'gQ41Q1cQ42!#>Q-O2Q6K!$JV+Q45!sD/Q!$JC$!#?2-]!#?2&7!xR&72!#@4/Q4:!sM/Q!$JD-!sh%^!sh+3!zC%73Q!$JS-Q4>!sM/!$JK,2!ww'!#Dr'!sX'A!s@0!sX+!t?%`!sX+!s2$!s\,DQ4E!sG/S74eQ74!#vXG3|!yd,o!#C0%!w;,!sA+pO3S75!wD075!w@'1X!s3,!wH/!s;&!wD3!s{+qO3S76!u%&7!wM&7!wM4!sI&!wI3!sm+rO3S7!}~&79!wR&9!wR4!sI&!wN0!sj+sO3S7:!wW7!s<'!wS/!s]+tO3S7!#sH%7;!wX2!s?&S7<eQ7<Q4I!u|9u!w<&S7=!uy&=!uy&f;Q4HO1S7>Q48fB!s3$!{-3o!xb+?!sd&?!w]+!#6_7!#F~?6UO1S7!#Xf$7A!sG&!#F|'!#EG/X!$pe'4VO2S7B!s~&!s/+!t/,W!#Eu3!#Ej$S7C!#G&2!sd5!tU+!tv%7@O2S7D!t`'R!s+$SQ6W!#H1'6Q!#Fo%!tk-E!t,'!s/8!#G0+!s$/!#G9=6[f8Q!#G&46]!s=/S7F!#F{36^f8!#Fe%8O2S7GO4f3Q!#Fl$!$52C!$4h\!#Be$eO2S7H!$,ZG!#G<$!$OR+7I!#?MD!sw@7HQ3hQ!#Cr'!srC!#GRD!#FgD!#D}D!#CTD!$S9,51!#Ag-!#AiN!#Aa$!#AY$!#AQ$!#AI&]4__x8!s4$]Q!}e;!$QN'1f2O2S7Jf7!#5:$6u!$N4%7K!#@?$1gf5f6O2S7L!#@F'6!sR&|f9O2Q6zQ6}!sx,7!zD%M!$RH-7!#3B$!sI$6y!$9A-8!#AE,9!sJ&Sf9f:O!$R_&:f;O2f9!#AN2!s+P!#AQN]f0Q1wfqO!#W~&q!#AU0yO3Q1U!sF$!#AR&yO2!$;1'vfNfOfUfafifuf|f}!#AN$A!#AN,Si2^2H8!s2$^i2_3H1!$Se$_!uu&r!$Rd/rO2O2ei2`3H1!s[%`i2a3H17!s3$ai2b3H1!#Aw$bi2c3H1!#B<$c!s{%i2d3H1!$Tc$di2e3H1!$Td$ei2f3H1!$Te$fi2g3H1!$Uh$gi2h2H9!s2$h!tv'i2H!t@%ii2j2H!t?%ji2k2H!t>%k!s+$!$3i:!$3]$[!s+$!#CnAO!t{%!$4C%i2l3RB!{j%li2m4RBAL!s4$m!$xv$n20010!s#$12!s/&!sF$Ui2n3RB!s3%n!sSEo2NK!s2$o!sREp3Sa!tT%p!sS+1!sS;q3Sa!#Kl$q!sSEr3Sa!s3%r!sSEs2C!$w5$s!sREt3Hr!sS%t!sSEu2!sR&u!sR712?000i2v1!$9N$vi2w3H!u,&wi2x2!s2&x!$8k0!|?&2O2S7NQ1cO4e!sM$!$9@$!#OK$7Q1}Q!%FN4!s:$2DQ2Ef1Q!%F#-2GO!$91&!$8n1YQ3dO1S7OO2O!#ch$:J!$8vJ!$8>$!$7f$!%Fh$!$7a1!%F`,!#ut-;!%Fc+!s[$>Q5?O2S7PO!#v|'!$6g9!$6/$!$5W$!t@&!$5R0!t@:B!t@-!t57Q!$4m,!$45$!$3]$!t2&!$3X0!t2:J!t2<!sj$M!s+$O!s+$Q!s+$!$2E0!sc%!$2E5!vJ01V!$1z1Q5Rf0Q!$0k$!$0;$5Y!s+$!$060!sk$!$0&6!wP1ZQ!$-p0!s;$^!s+$`!s+$!$-90!sc%!$-95!s|1aQ!$,3-Q5df0Q!$+9$5i!s+$!$+#0!tz%!$'s5!s|1jQ!$&a-!s9$p!s+$!$&M0!st%!$&A5!st1qQ!$%/+Q!$$b$!#s=&;!#s=%!s}'TQ5!ui'!t3%u!t3&!$$T5!t31wQ!$#H+!st-y!st0y!st&!$#;5!st1{Q!#~/&Q!#}b'TQ5~!st/60!s[%62!st2!s?'!st'61Q!#|5&!sd-4!sd&6!sd34!sd25Q!#z|$Q!#zW$!sd%9!sK&hQ1f!$#]$S7Q!sp2!#>r'LO3!sz2:Q!#y^$!sV9M!sV4=Q6>O2Q!#xE$!sV4O!sV4@Q6A!t+%6BQ6CQ6Df0Q6EQ6Fg02<@S7RfMf!sH$!ss%w!#t}$UfMO1O3Q!#re-VO3fNfJO!#re0N!#re0N!#Ae'N!#re6T!#reU\!uK$fDO3S7S!xo&!u[%!#RM3]!uv&!#rm'7T!$T@:!#a\;!#nn,!#m9D!#l5D!#k`g6!%0h&!uS$!#k]17U!tRDi!#L>d!#j=9!#ihQ!u<%7O!$m<07V!tL+!#gaZ!s+$!#Lv5!s+$!#g9<6vQ!#ft,2H!#ft$S7WQ6xQ!#fW$!#fN/!#?%&S7XQ!#eg~!#eg$Z!#K80bO3Q!#zr%!#Aw&bO!#ed2_f=f>fFfJfRf^fc!#edG!s+$!#H`$!#eJb7SQ!}&,!#aYQd!#4l'!%1c&2HQ1TO3S7YO!#5u&!sT+eO3S7Z!#al%2HQ42Q7Z!~\&Q1X!s3,!#al/!s;%!$+c%2HO2S7[!#8Z&!#3R0fO3S7\!sJ&]!sZ%7]!#3e/Q4:Q!sI&Q1S!t|&!#7q$!s4%XQ71!sh&^!#4_$7^Q!#ar3!sI%Q7Y!uY&!#ar-hO3S7_!#7{+!s]'AQ!s<'!s]+!u3/iO3S7`!sG&`!#ar2!s?%S7aeQ7a!%1s1!v_&7[e!#aF1!t&+j!wm&S7b!v4&b!s\+>!$^I/!s%2!#_c2D!#a:3Q!#`d,XO3S7c!#_P/d!#_>&d!sr=V!#b-2!#`U+Q!$%`+S!#aZ%e!#`Z1f!t0'f!#`H2!#`@B7GO4f2Q!#_~:!#`_+!#_y~!#_y-1ZQ2!%Jz$7!#|a&Q!#_QdgQ6k!$#^+!srC!#:9~!#:9+!#95,!#_/0!#95i!#^}<7K!}2%f8f5O3Q!#9,'7X!#AZ%7M!#]{-!#Dl%~!#Z}%8!#^$$eQ1g!#^$$!#^D$!#9LI!#9XZ!#]n%e!#C/'e!#9\0m!#9\$e!#9\,m!#]n,jfFfGfQfUf]fifq!#9V4!#[2$^!uZ&g!#]Y/gO2O2!#V$$!s+%!%G'$g!s+$!#\O%!s+$i!s+$j!s+$!#\=L!#\7I!xC$!%nI$!#[SEy3SbA!s3$y!sSEz3Sb!#[#$z!sSE{3Sb!s3%{!#Y~D|2Kb!s2$|!sRE}2C!sR%}!sRE~3Hr!sS%~!sSD302!sR%30!#[S<!w&$v!sX$w!s+$!#[A07NQ7OO4ei312H!ss%!vO%!#hy$!zD%EQ1RQ5Q!|t$!#9y$Uf3O!tA$!#Zw%!%fW$Ef5f4!%~+$1Q!$]_$5!#=e-!$^o$!#S>$\!}a$lQ1mQ!&,i1!$]l%3Q!&,d-!sZ$a!s+$b!sx05!sx+c!sx<5O1Q1u!sx0!#Yt%!$EC&7!sl+k!t+08!s>+l!t+<!$Ya%!t+011Q5r!sp09!sp+s!sp<!$X'%!sp,Q!$d7'WQ!#xR$;O!$#1,!t/0<!t/+x!t/<!$V@%!t/-!sh/=!sh+|!sh<!$Ts%!sh'!#YO$!sh+?!sh'63!sh<@O1Q62!sh,11Q67!sT<AO1Q66!sT&Q!$ZW'gQ1UfCO1Q!#U3$!$Ho0!so8DO1Q6;!so'7RfEf!$K]%1WQ1w!$O$$!$O^$3Q6GfGfFfE!#Sc1F!#Sc0F!#7Z'F!#Sc6D!%$2`!#M;5!#BD16QQ6Y!$DF:SQ6T!$CF5!#An@5!#{00\!#As,!s?&f5!#AfI!#SMFjQ6aO3S7hQ3hQ!$B''!#TO`!$B$$j!srK!#SM^7h!#S:,i!t9[!$>#87O6Q6rO7S7j!#T;+s!#B$e!#T'7eQ1g!%Ke$S7k!%^m$SQ1T!%Kv$1Q1ef5!s<&f2Q7LO2O2S7lQ11f8!sC$!$;F&6w!#3W'!$|t$Sf5!$;C5!#AkW!#T9/QO!~5&QO1!#Sx1Nf=fIfMfS!#AB$;!v8$!%,w[!%,s~!~8>WQ7c!#Lt'm!#Lt&m!sN6!~i+!#MS$!sY&n!sY'n!#MOP6!~_0!s2,!#MY36!#MY~!#MY3!$K+'!#L}Ah!%;u:!#3QV6!#Ms$!#3QJ!~`-!#Le&!#L_^Q!y;5!#L2%J!|i%eQ7k!$+C$!#Lc%6f4O3Q7l!%=r&i!#LZ-4!}V+t!}L$!$+[&1gf6f7O2f5!}[hX!#L<$U!#;`'U!}_'U!}U$!#K{$Rf>f?fQfZ!}Y5S!to&P!#Ko/PO!#Ko'!#KKL!$$VJ323_H1pB0132i332!$$b$33!#JPC343_H!s3$34!sSE52_H!sR$5!sRE62!$%T$36!#I{>212!$MH$!#IO61Uf2!wL+2O1O1O4ei372Hk!t$$7i382Hq!s2$!#Ib$0i391!s7%9O;Q!&Y97!&VE$7of0Q7oQ11!&UK$Q!&Xu7!sR&!&ON$!&Xq12m'O3S7!$xG$8!sc=!#Gj$!&Xi1!sc&sQ!&Xe2!s?&tO2S7uO2S7vO2S7wO2S7x!&Db%3Q7xQ11Q7pQ7w!s:%!s1&1Q7qQ7v!s:&!s1%1Q7rQ7u!s:&!s1%1Q7sQ7t!s:&!s1%{!#dR&D!#qV+0O3S7y!#8u%3O1g02>9!x=%!w;,39!sc$D!sf+f0!sX,!w\%S7zQ7yO!#eG&57!&Zq$f1O2!#Uh'1!#e,+pB1139g02@FS7{Q!&]x23st'O!wz8!&[n-7|!v-&!we6!sN0}!wf2!sC,3S7~!wg/!s@/80O2S81O2S82O2S83O2g02@aQ7{Q7|Q83g02C!%?+$!s_%Q7zp,2PTf0Q2wg02E=g02Fb!uE&1O2!t$$f>O8!si$qQ82f:!s1$}Q81!%@BI!sr&!%@C$g02HD!tP7!&0W$!&N>+g02JMO4g02L2!t^32f1f0f9!s-%O3O;!x@$!$/{07}e!tw$~Q80!$00I!tw,G!tw$MX!tw8!tR/5!tR+:p!#U:47~e!#U>&!&YC;1Q1O!tI-1QO3Q5Qg02Obf3f2f1!#MB%!zf%Df3!{-'S84!s9$Ef2p,2r0!%&F'sQ84O1Q1q!#:b$!sb-4!sb,5!sb&3!sb45!{y&!t}9!&MD-6Q5SO!yz%R5S86!zR5f5f4O5f0!tQ,5!tQ,!#QS$Ef4!tQ1!sM$6!sM,8!sM&5!sM&Q!t787f6O5S89!#U,%Df8!sh,:Q2W!&73+1D!uU>0!wT2PQ1Ef9O2O!#S~$Ef:!tT@2f;O5!#36,!#4:'!t?;!tb'!tC-S8;!tF&8O2S8<!tI+9!tI'2WQ1E!s3$!yq28;!yV'!tm8!t;%f2!tq$137!tq,20!sm3P!t1'!ur'2=Q2>!s8%!$/i%7{g02SkS8=g02UKg02VDQ!&HD,Q!&H?,Q!&H:-4S8>!t_&!&P|%4!#Bh&1Q!&'K%!&Q;$O2S8?Q1Fg02WnS8@g02YVS8Ag02[>S8B!uS'!xX$2S8Cf!$:V$\gS8Df!${D$8EQ11g02^OS8FQ!tH&!&RI%f3O2S8GQ2`Q5Eg02`2S8Hf2O1Q2nQ5EO1S8IO3S8JO4Q!#N?'!#No'1YQ1aO1S8K!tx%L!$&n'8M!s/%i3:1v!w,$:i3;1o!s1$;Q7{Q3!$:J&2ZQ3MO2S8N!uw&!t3%0O2S8OQ1S!%[]$!t/%P!#:m%5Fg02ab!uC+5G!uF'1O2S8QO1S8RO3Q3o!u;&SO3O1S8T!td'<1i!tY$<S8UO2!#NLNp,2ZFf6O1!t|+!tF$!#c8'2Z!#G`&!$}e,1!#F'$PQ5EQ8HQ1TO!tv$V!#<J-27S8!#Nq$!%[FT!#W_D!$n:+8X!#K7+q!%YtGS!wV&Q3y!#H~-!w_$x!#H8$!$J?$Ei3=2ZFpB213=!s8$G!#GW@Q7{Q8NQ8U!#]ha!wZ$9O1Q8W!#W+/!#R4'6Y!#]G1!#Qd2[!#Q@+\!$y10!%_cY!#Yu95!$pvB!$Xv%bO2S8YQ3hQ!$pv'!#]Wb!$wb$jQ4_O3S8ZQ3hQ8Y!#Q:I!yK/!t3?!s}%!&;d+!#QdV!#\711f3Q1ef2!$oq'eQ7Jf3O!#\9&!s:'k!&D?0!#PkB!#[<&!#[%,!#PR$`p,2X!%hK%!$Qv$E!{7-!#[0T1WQ8PQ2WQ5FQ8VQ5F!#4r'Q1GQ5EQ5Ff0!~z%!#5K$[!%Vz$b_!#5=$c^Q8>g02dbS8\Q3s!#5C,2O2!#g_$Y!%'o$3Q1l!s[%eL!&mc$2fNg02gU!s4&hTg02i2Q!so+8G!sg$39g02iO!&n|$!s{&8Sn!#PU&20000Q8Si3>3segn10!#rb%21113>00!s8/012901Q!#6q$pB013;!ue&8V!s<$S8]g02jMS8^!v2-GQ5Ep-0f0Q3Qg02jiS8_!s}$3;!s}%!#Q~+vQ4DQ8Sf0O6Q8_g02kFQ8_f!#44&P!sK$UQ1sQ8]O1e!#7+$8RO1!#3-$2Q8Q!#8@T8O1Q8!#_?-!#7L1!&7GE`!#7cX!$d2-8`!#]lA_Q3lQ4`!#395!tLWjQ3hQ8Z!#^bG8Z!$=X+3jQ4`!$=P,!~bOS8a!~\/!#AF&f2O2S8b!#GJ%ef1Q7!&Q'%7J!$bw$!#uy%!~T;S8c!#?1$f9!|K$8O4!~<4!#:MAO3O6Q8Tei3?2Hi!{B$?!s+$<O4!#CI'8?Q8EQ8^g02keS8dQ8CQ8dQ1FQ8@Q8Af0f4O2Q8Df3O1O3i3@1s!sj$@f0Q8B!#N/&!#CV%eg02mLS8f!zT'O6!sp+Q8ef3!sq%2!~[$8^Q1GQ8d!#H3'8dQ1IQ1!&rJ&8dO4Q!'-L-8dO!#M$%g02o[!#LE+!sm+!t9&g031BS8gQ8dQ8dg031]S8h!sJ$g0329S8if0O5f5!t]%4!$xg$013;f0Q3o!sO$p,3FRs!u60!sv&Q!sq&Q8i!sS'O5!vD0Q8^!sZ'i!t3%@!sm%f0Q8Df5!vh%A1c!tC$A!s<$Q1T!tl$3_!sF$!tF+!s?%!tu+!s=2!s|%!sE$7!sE%1Q!#G\49!#un$5EQ8H!~x%I!{T$!%&x,!#G:$!zM'!#NT$!tM15!tM68Df6O1O3g035a!u\$W!sE$@Q1Wf!sl$Ti3B4hintn0113A!#6q%3:1013B!#5u%!st-7O1f0!us%1WQ1Tf7!#Me%!s3$8!%DD-Tf9!y[&WQ1T!}4&!ur5<O2S8j!uu,0!uu0!#I%%!uu+i3C1z!w\$C!t%1!um30!w4==!w4-!sV&IO3S8k!#K[,!$B0%SQ1T!tJ&S8lO2i3D2HcpB113D!tT$:!tH4!#H\$3Q7{!tI/8jQ!t-$8lQ7{!t1&8j!#4+&Q1gQ8jg036>S8mg036^!tm$kO2S8nO1S8oO2!#LE%pg037>S8qg037]S8rf0Q8nO2S8!#L9'385S8t!#L<0!us'>O2S8uQ8mf!#=1&3g039SS8v!tA%f1O3S8w!#`5/<S8x!#LEVC!#Gi1!#rt2XQ7C!#~:3!#Gq6!#Gf'!#;[Y8`!#Gg:4O6!#F,l!#<M$!#;#'!#F'O!#E}-1Q3y!#z|,!$'S&TQ4g!#Ei3!#:50Zf0Q1SfD!#RB$!s-$x!&Gc&5!#:>R!{&$pQ8x!xh/g03:!zr+uQ8m!&QX'1S8yO2S8z!zh$!sI,!#D}&2S8{!sA%3<!u`'eQ1Wf!#Be$!&i/$WQ1Wg03:\Q1e!#hS$!#h-%>!sK&8zQ8{g03;:!sj'!s%/g!sv0!s19g!zL'w!t:%;`!tE+<C!#>:$0O2O4O2i3E1m!~F$E!sc$=!uh$u!&kV%8uO2Q8y!uV'g03<gS8|Q8q!t_,8mQ8m!tW:8q!so'm!%|B$!s>&!vn&!s~'!&pS&!vd,}O<OBQ3MQ3M!&m1&MO2O<!#RHZF!}]'!$&Q2!$0z2W!$1>-!}f;!$0T/2Q6_!#},-\f4!#Rk|6!#RkB!#FM$!#Q\'!#{rEj!#S&h8Y!$^|%d!#S#q!t0%8Z!&6>,!y;&~!t@%!#SB1!#~&YZi3F4__p!#rp$F!yA611f4Q!#Gv%f6Q1ef4!#Sh,1gf2f4!#}T$Q4h!~z&4i!u#,!#St<!#Sz<!#}g$ZpB113F!#T-%eQ1TfGO!$]50LfGp,1xfEfm!#T<,:!#5f3!#T<G!#I^%!#5z&8peQ8qQ8s!s+&!#QR%!#<m9@O2S90!#<m/Q!#<[%13?f1Q8rQ4N!#=g$91Q2!#5+%!sb$?O2S9!%:a$!#UE/!#aM'0O1O1Q8[g03=LS93Q8>!s='2!#SY30Q!#af$013C!#VM0!#VJ28[Q!sr'Q9!ssD;Q2w!ss%!#sd%!s]$2O1!#S6&@Q9!#?178Q9!%eo&8oO2S94Q3<!#6K%8rQ8mQ1Sg03?6S95Q4NQ1T!#5p&TO2Q8nQ8o!#6N&oO2O<f3O4Q94!#5e6g03?XS96Q8!'-M$!tB'!#@J-H!#TO$8aQ!#OO'I!wM$G!#OO6i3G5cstr1!s;$!#<F/i3H3Hi0!s?$!ye%!#Ok41gQ92!u?$g03@=!vN%6!yb;92Q8m!&g<%O1O3S97!wF$e!sW&97Q!#CT&Q4NO3O3e!wa$?!za$rQ4M!#H4$n!#CZ88!sJ&4O1!&hL+!w`$gQ8m!&',$!}m+!#3x+98!wv5Q95!sp'!{-$f0!sW,!#;4$S99!s{&O1Q!#<'$!#<-'4M!#<-%99g03@^f4!tN'!#;~'4!uz$<!#;z38}!xo'8Q96!$M/$!xU%m!$M`%!#F9AJ!#F9-!#Z;3!#;05!s<'3Y!#F--O4!#F<O!#E3D!$q6'!#:7e6bQ!#8u$lQ8~!s}3!#<R93O6!#9<I!#FO&8O!yR%f!yM8f3!#879Z!#PX$!#6J=KO!{n%M!&-t%!#6L%!{`+!s>%3O3Q8mf;O1f5f6!#ZC:3!#G13!}b7p!#ZA,f0O1n0112=0102011112=f0!#c&%!#Zf-!#MMY!z44!y]&!y[,!#a7[3p!#_iG!#rI%c!x4$KO2!#Am,!xl9Q8lf0!w#9!#^D=4!vJ$Df:f1f5O7f:f!&Sm&T!y_$P!vt%!#ea+!w+'2Un2002!#W]$010101!#Zh16!#U\<8!#Yj-7!#Vs/!#?'$!%T'$f7!#Yq1!t{$A!#Yg&1f0Q2w!#UX$!t<$2!ty&U!uw$D!s+1013Di3I2Ho!s2$I!s+$!$-g$;!#X>%=Q!#}b,!';%-!#}i4!';^/O2Q!#{k&pB1!s|$113;O2e!s}1Q1U!$#[&1hQ1f!s3&O1S9:!t279:!t&%E!vd4!sp,!#am$JO4Q!#}I+!tY9!$%|<!sq%5!#:G$7!s+$8f:f0f1f8O!$&2$U!s<&9f0f7O!$>P$U!$?JBf!u`$!$0X$7O!$0X>5!&AX54O2!$1A-8!sg@6!sg65O2O3Q!$/m$sQ8:!sg@9!sg08<O3g03AB!$>:0!$/C+:f9Q8ff:O1f<f:!v5&4!vK'i3J2NE!vQ$J!vC60!vC-!|o$!sD-21100!$Bg$!zx$;!w[/!sX$!{l%9Q80eO4!s$'i3K5Hconc!s[$Ki3L3S!$EF%Li3M3GR!s3%M!$DFDN3A!sS&N!sSEO3GL!sS%O!sSEP3CX!sS%P!sSC!sL$!$FC?!$G}$Q3MR!#C~$Qi3R5ATOPR!s5$Ri3S2L!#9V$Si3T3RI3!s3$Ti3U3RI2!s3$Ui3V3RI!sh%Vi3W2RI!s2$Wi3X2WG!tU$Xi3Y2WA!s2$Y!ta'1!$jO;Z2DJ!sR$Z!sRE[2WR!sR$[!sRE\2RS!sR$\!v5+1!v5;]2S!$I~$]i3^2G!t2%^!whE_2A!sR%_!sRE`2GL!sR$`!sREa2CX!sR$a!sREb2WF!sR$b!xmCo").
Qed.

Lemma rticks_ok_new_region : ticks_ok st -> ticks_ok st'.
Proof. intros H. exact H. Qed.

Lemma rptrs_in_new_region (P : N -> Prop) : ptrs_in P st -> ptrs_in P st'.
Proof. intros H. exact H. Qed.
End NEWREGION.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section DROPREGION.
Variables (st : mstate) (m m' : mem) (rid : N) (r : region).
Let st' := drop_region rid st.
Hypothesis MR : rmrep st m.
Hypothesis Hr : (s_regions st) !! rid = Some r.
Hypothesis PT : ptrs_in (fun q => q <> rid) st.
Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < lr_lo r \/ r_base r + round_up_pg (r_len r) <= a) ->
  (RMLOCK <= a < RMLOCK + 4 \/ RLIBC <= a < RLIBC + 0x418 \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8
   \/ exists q rq, (s_regions st) !! q = Some rq /\ lr_lo rq <= a < r_base rq + round_up_pg (r_len rq)) ->
  m' (wa a) = m (wa a).

Lemma rdr_regions : s_regions st' = delete rid (s_regions st).
Proof. reflexivity. Qed.
Lemma rdr_lookup_inv q rq : (s_regions st') !! q = Some rq -> q <> rid /\ (s_regions st) !! q = Some rq.
Proof.
  intros H. rewrite rdr_regions in H. destruct (N.eq_dec q rid) as [->|NE].
  - rewrite lookup_delete_eq in H. discriminate.
  - rewrite lookup_delete_ne in H by congruence. auto.
Qed.
Lemma rdr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. intros. rewrite rdr_regions. rewrite lookup_delete_ne by congruence. reflexivity. Qed.
Lemma rdr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. intros. unfold conc, get_region. rewrite rdr_lookup_old by assumption. reflexivity. Qed.
Lemma rdr_shadow q : q <> rid -> get_shadow st' q = get_shadow st q.
Proof. intros. unfold get_shadow. unfold st', drop_region. cbn [s_shadow set_shadow set_regions]. rewrite lookup_delete_ne by congruence. reflexivity. Qed.

Lemma rmrep_drop_region : rmrep st' m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_PM03 ()) [] "#/Abp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4p,2MRg0000S10p,4RCa1p,2rcp,2stp,1mO4g001`S11g002;S12!sM4O3S13Q!sG$41S14!sn:S15!sK%5eS16!sK11mO3S17!sF%7]S18!sk<9!sK%9SS1:!sK,!sF&3S1;g00;JS1<!sC7=O2S1>O2S1?O2S1@O2S1AQ!uq33st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!vU'=AS1C!vv8D!sG%?4S1Eg00?RS1Fg00A9S1Gg00ASS1HQ1FO1g00B5S1IQ1EQ!sI$BIS1JQ!s\$B]S1Kg00C6S1LQ1FO4S1Mg00CTS1N!sW$KQ!s?+Of1g00CmS1P!tT%1O6g00EUS1QQ1Ff0O2S1RO3S1S!tj%F7S1Tg00FSS1Ug00G1S1Vf1O1O2S1W!up$Gg00HVS1Xg00I4S1YQ!sH%g00ITS1Zg00J2S1[Q!s%Cg00JWS1\O1O1S1]O1S1^O1S1_O1S1`O1S1a!sA%bO1!s$%S1cO1S1dO2Q1UO3S1e!u+%K<S1fQ!u#$KXS1g!u#%!t|$fg00M<S1h!tt,MYS1iQ!sL&1S1jO2g00OCS1k!wv$!uc%l!u`%PgS1mg00QGS1ng00S1S1o!xL&O1!s{&Q1jO3g00ThS1pO3O2!s$%S1qpB1000i201rpB1120i213rid!s3$1S1r!ts$EQ1F!s+'GQ!xs&Q!xn'Q1MQ1Of3Q!x3-Q!x-%!t3$sO3S1t!s`>2!s`6!uZ$uO3S1vg00UHS1w!sh$Ef5f3O3O1S1xg00UaS1yQ1fQ!v_%5O1Q!vZ%5!vZ%zO2S1{g00V;S1|f3!w>%!sU'3!sU+3!sU%}O2S1~Q1|!sf$2O2!v>%S20!s/%!vM'22r2!vA$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S21!xz%Wn!ur$XO2S22g00XNS23!v;&2!t_$IQ22Q23Q1Jg00Z3S24g00[V!|J'Xg00\4S25O4S26g00\M!|e-XQ25g00\nO6S27Q23O4S28Q1NQ24Q26Q!s:+9!}1$]LS2:!wB023!}+$2;O3S2<g00_2S2=!ws$F!|n%!x5:g00_LS2>!uU%f3O3S2?!xH1RO3S2!#4v$!{u&_iS2A!sX/BO2S2C!sI'hQ2BQ!|^%!wm$0!wm$2DO2S2E!t\'XQ1Y!sN,UO3S2!tx%w!|1%`FS2Gg00alS2Hf0!|r$cQS2IO3S2JO1S2K!t;$|f0O1!y0&0O1Q!tZ%L!|<'O2S2MO2pB012!v@$N!x|'62a!|L%6i271a!s1$7S2OQ!xO$e7S2P!xO'P!xO,PQ1J!w[-PO4S2Q!wo1!s:$R!wo$f\S2S!wo1P!wo%TO3S2UQ!wj/!w&%2J!s+$!vk2ZQ1_O1S2VO2Q!vg%W!vd0!s?$!vd%X!um'Y!um/Z!um'82gh!ub$8i291b!s1$9S2[O2S2\O2S2]O2S2^!#9|%DQ2^!tX$rQ2]!s:&!s1%1Q21Q2\!s:%!s1&1Q2OQ2[!s:&!s1$22Q!~b'Q!y|+0O3S2_p,3ridO3O1g03C<f1f0O2i2:2Hq!u-$:i2;1!s1%;!sn$E!sq+f0!sc,!sG%S2`Q2_O!yr&g01mVS2a!#=?$f1O2Q2a!wN$f1O2O3!~v+12;f:!sr%p,1rp,2HrO3!uh$TQ1UQ1Vp,1rO1O2S2b!zy0!s@'!{#/c!|3+Q1g!s_,d!x:,!s\,i!sI,1S2eO2S2fQ!#8z-2g!t;$mQ1nQ!#8k0!si&2eO3Q1pO3S2hO2S2iO2S2jO2S2k!#:E$2bQ2k!wS&!s1%1Q2cQ2j!s:&!s1%1Q2dQ2i!s:&!s1%1Q2gQ2h!s:&gQ2hg01?!tk'!uE'ZQ!#<~E!s%Dg0164S2lQ!s%81[Q!sA;!sS6!#>4$2m!s,%n!s,%o!#>#&!#>/'2p!s93!s$U!wr1q!v/$!v?,!v9i!ue@!u:fS2rO2O2!#8^&S!|n,2!|n,S2sfLf3!s9'p,1rf1!|7$f0O7i2<2NE!}:$<!}l'=2r!}m%=!}s&!t-+2sQ!#>7-2!#=`'2!t_$2Q1|!|E'Q1fQ2fQ1|!sB$!#=k'!}p-=!}v%g02@FS2tQ!#K>23st'!~&&4!#I4<2u!sH$!#K412m'O3S2v!sB$8!sd>w!sH$!#K,+!sC,3S2xQ!#K&,!s@0yO2S2zO2S2{O2S2|O2Q2tQ!#IX2!u8-!#CMA1Q1P!sV&!#=J+}Q!#DY&!#DT$!#DM%2~!sx-!#DMG!s~,sO3S30!#DDC!sW,uO3S31Q!#Bi0!#Bc$!#B[$!#BU$!#BM%3!#4f$!#B#$!#B;528Q29f1Q2:!t2-2;O3S33Q!#@~GQ!#@l%!vI134Q!#>d-!tt-6!#>V%35!#>=&!#>Q52QQ2Rf1Q2S!te/TO3S36!te034Q!#=,-!t6-8!#<w%37O2S38O2S39O2fQQ2tQ2~Q39!u;&2}g03EJS3:f2f1f0!y5%2sQ1v!#Kb%!}y'3!}y-3;Q1tQ!#:t,!#Gz&!#:o/!#H$$!#:m&Q!#:j,!sU-fQ1~!#5R-!#:C:!ss%}!#:A%!#Bk&f0!to,5!to,!yg>6!#K,55O2O3S3<fUf7f6f0O3i2>1H!vu$>i2?2_!s2%?!#?:$n2001000010120!s#%pB2127!#4`$!#4Z/2tQ32Q38!|/030Q31Q1xQ3:f6f5f2!v=&!uA'6!w2/=Q3<!wR27!uaH7!ua66!ua%>!#66/7!#66'7O1O1S3?O2S3@!#Lp'!sP${Q1|!sF$!w=29!tz/A!t]>:!t]69!t]%BQ3:f9f8f6!v#%!sn@9!sn68O2O3!vC2:!vC-3B!ug0<!ug+<!ug%CO2S3DQ1|f:!#P'0:!sP+:!#9I'!s[$!u|2<!wXH=!u16<O2O3fZf@f?f>f=f5f0f:O7i2@3H2'!y\$@!z<80!z<3i2A3H1!sY%A!sY<1!zo4<i2B2H!#3L$Bi2C2H!#G'$C!s+$2i2D2q!sD%D!s+$4i2E2q!sJ%E!{G$5Q37!#6Q%33fH!#3Q'2N!#6DJ!#IA&4O3!#P<43E!#3C+!#P7'4O3S3FO2S3G!sD'hQ3F!#3w$2DO2S3H!#4?/!sB'1UO3S3IQ11Q!#OZ9!s}%J!#OZ+!#6a&!uDS5O3!#8l6K!uE65O3S3LO2S3M!uE-L!uE,!uB1L!#6W0!u?;!#Qn,!u<,!zx%!u:K6!wX8N!u966O3S3OO2S3P!u9-O!wX/Q!u<1O!wX/R!u??!s}$S!uB/!u5J7!u53uO3S3T!u567O3S3UO2S3V!u5-U!tq&jO2S3W!u51U!u5/X!sB$!~n$2GQ2Hf1O1Q2IO3S3YO1S3Z!uO&1!uO+1O1Q!t?%[!uM-!yyR9O3S3\!y|7]!uZ6!sT$^O2S3_!uZ-^!y|;^!y|I^!y|=!u7<!u&&!#5b03O2S3`O3S3a!u36:O3S3bO2S3c!u3-b!#[a-4!#7u$dO2S3e!uB1b!ws/f!ws34!ws+gO1S3h!u_&4!u_+4O1Q!tK%i!u`-,2PTQ11g03G^S3jQ2`g03IOg02FbS3k!uV'1O2S3lQ11Q!sJ'K>Q!sE2m!sE/Li!sE3n!sE/NX!sE3o!sE/PG!sE3p!uf$X!sH+R8S3q!#Wg$0O2O2i2F2scpB112FS3r!uI%S]S3sp-0g03UF!sx/S3tg01L8S3uQ3uQ2`f1O1i2G1xi2H3offn0112G000300002012112H!yY$4!tw/VjS3vg03XOS3w!t]+S3x!#DM&!sO'Z:S3yQ!s>&!s;'[_S3z!s;&!u;%I1g!u:$IS3{Q!#Ip'2<!s2$`!|C,2O3S3|O1S3}!st+]CS3~!#m[%4!#I'7!#Hl&U!th$!s`,^hS41!s`'2!#HU6!|-1O2O2S4!#@w$!y'%!xj%!xQ%!x8%!ww$!wO$Q!wJ$Q3tQ!w4%!#?Y'1!#?Y+!w69S4!w3%!v%4!#_$'3|!#CC,45Q!un9S46!uq045Q!u]9S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?!#5=R>!#<874!#gm+!#3,+>O3S4AO2S4B!sD'hQ4A!~]$S4C!#5=4!sB&!~y%4DQ!#5@<4AO!#5@:3lQ4?!x;&4>!uUSB!uU9!#A-6BO3S4FO2S4!#A-,4!#@j$S4H!uU6!#A--4!#A->4F!uU=!uL$!zd%4=!uUSF!uU9J!uU6FO3S4KO2S4L!uU-K!#:@9!s?'!uR%M!uR?K!uR=!uI$!}2%4<!uRSJ!uR9!#AW6JO3S4OO2S4!#AW,4O!uR;O!#<lG4O!uO=!uF$!#3U$4;!uOSN!uO9Q!uO6NO3S4RO2S4S!uO-R!uO;R!uOIR!uO=!uF$!#5x$4:!uOSR!uO9!#DB6!s?$UO2S4!#DB,4U!uO;U!uOIU!uO=!uF$11Q44Q49!uOSV!uO9W!uO6VO3S4XO2S4Y!uO-X!uO;X!uOIX!uO<!uF%!#:+$48!uOSZO3S4Z!uR7[!uR6!sT$\O2S4]!uR-\!uR;\!uRI\!w{=!uI$11Q46Q47!uRS^O3S4^!uR7_!uR6!sT$`O2S4a!uR-`!uR;`!uRI`!w~=6Q47f1f`f_f^O!#]</!u9,`O!#aS-4b!#AP$Q3~f_!#Bz$!s]9a!s]1c!s],`O1!#LxTcO3S4d!vg7e!vg6!sT$fO2S4g!vg-f!vg;f!vgIf!vg<!uu+4d!uk'S4hO1S4i!un,cO1O2g03`MS4j!usPfO3S4k!us7l!us6!sT$mO2S4n!us-m!uZ$S4o!uv6m!#<V-p!uy?m!uy7f_g012=S4q!u@DeO3S4r!#P'-S4s!s\,!v+/f0!#PF%`O2O3S4tQ11Q!uI+4o!#O{%`O1O1S4u!uJ%!u4%!#Ob-`!#Ob&4vO!v'%|!s:$!uK%`!uK6i2J1o!uP$JQ2!$4C/4s!ta&_!ta%w!wD6!uX$xO2S4y!wD-x!w$&!u%$_!u%%z!wM3x!zE1!u</_!u<+{!u<+_!u<+_O1Q4x!u:/f[fZO4!wM3!w@&!yZ'S4|g03`gQ4rf1O2S4}O6O4!up$?i2K2Pa!s2$K!#j75!#bF%i2L2a!#bL$Li2M3_H!#bS$Mi2N2P9!s2$N!se'11!se3!sF$>i2O3_H6!s3$O!t:+!sS<P3_H5!s3$P!sSEQ3_H!uH%Q!sSER3_H3!s3$R!sSES3_!#e+%S!sSET3_!#eM%T!sSEU3_H!s3%U!sSC!s+$?!sL=i2V1p!we$Vi2W4REST!sY$Wi2X3Hr!xN%X!taEY2!sR&Y!sR7!#QT$i2Z1e!t:$Zi2[2H!sW%[!s+$!xK%!#Sj&36fG!#gl+Z!#uK0EQ1!$4F&!#fz1!$4>+4~!|D,!s?'1UO3S50!#4H0!t%1K!t%-!#e^0!t%+!s~-L!s~,!s{1!#e8,!#dX$!sy&!#dF0!t|,5!~B-!s?'!t|%!}e+!sf$T!s+$Y!s+$!#c'0!sY%jO2S53!sr-U!sr/4!sp&!uh0]!tm-!#aJ0!uh7^!uh@!#`D$3g!s+$!#`20!s]$3dO2S55!sv-b!tn/6!sw&,2PTQ!#Xn'!#V&14!$:4,!#U712VO2S57!u&2!s?&!t2&8!u,7!#Ti<4!z&-!#Sv1!t<%9!t<3!z&0:!t<7!#SP<!#Ro$!t<&!#R]0!t<%;!t<3K!t</<!t<7!#R:<4!zX-!#QG1!xi64!zU0=!t97!#P|<!#PC$!t9&!#P10!t97R!y|A!#Oc<!#O&$!t6&!#Np0!t67U!t6A!#NJ<!#Mi$!t6&!#MW0!t67X!t6@!#M1=!#LM$!t6&!#L;0!t67\!uFA!#Km<!#K1$!t6&!#Jw0!t67`!uFA6Q47f0!#JQ-!#J1'41!#J1-!#Ii'41!#Ii5!#I,$!tc&!#Hs0!tc7f!tcAi!t9,!$,>$!#H/-!#GK$!t9&!#G90!}/%>!t<3m!{t/?!t?1f_Q!#Ff,!#F;0!#Ez%v!t805>Q4uO2Q!so2JQ2tQ!#Dp$4{!s+$!#D^0!tP$!#DR$!tf+x!u|3!#Cm%4|Q!#CB0\2Pb!s2$\!#CB<!$#=&]3P1!#>#$]!s+$M!#C6B!s+$O!#@%GP!sLHQ!sLHR!sLHS!sLHT!sLH!#B]c!#BX$!sL$Wi2^3Hr!w\%^!#BPD_2!sR&_!#BP<!#BK&`2H!sR%`!s+$8!s+$9O4!s$%Q2tQ2uQ2|g02C4p,2st!#Iy$Q2`p,2PTfCg01=;S5@g02E=Q3k!#JA'2p,2m'!#s7$c;S5Ag02UKg02VDg018]!$7&'g01:=!s4/;\!s4+O4S5Bp,1mg03d_S5Cg03fN!$b6,2S5DO4S5E!t7%hHS5FQ!sY%Q1hQ5C!$Fa2!$Hy$!$HO%5GO1S5H!s2%I!s,%JO2S5Kg03iiS5L!#Pz&4S5MQ11Q!t+H2mO1S5NO!$F@-5OO2S5Pg03k^S5Q!s~-R!u1%mRS5S!t'G!s++!u:&TO1S5U!t;/O1S5VO2S5Wg03o2S5X!t=-Y!u=$!t8D2lQ!s{5ZO2S5[g040jS5\!s{-]Q5A!u2F!v21O1S5^O2S5_g042`S5`!sx-aO2S5bO2S5cO2S5dO2S5eQ!$kX7!$F`$5ffbQ5EQ5e!uW$MQ5dQ5ff0!s1&11Q5RQ5c!s:&!s1$11Q5YQ5b!s:&!s1$11Q5]Q5a!s:&!s1$4qg037>S5gg036^S5hQ5gg044\S5ig01d9S5jg01cZS5kQ!s%~!s%Vj!w-%lO1S5!zU$nO1S5oO1S5pO1S5qO1S5rO1S5s!wb3t!s71O1S5u!s95v!s95w!s95xO2S5yO2S5zQ5gQ1GQ5gf0Q5xO3i2a1npB012aS5{Q4qQ5gQ5xQ5{Q5@!s2%O2Q5zg0458S5|!sB$jO2O6S5}Q5hg020nS5~g01XdS60Q1aO1S61O1S62g00ncS63Q5gQ62!w}%5WS6!#4{$Q!$$z%g036>S65f0!#?j$i2b1i!ta$bS66Q5yO4O2g047GS67!sq&!s>'6!uC%Q5h!t/$!#38'2S68!uV$S69eQ69!uO'z!uO$}!sV&!th17fS6:g049V!tm%!t`+1!t[';!t[&Q!tV,;!tV8Q!tV-<!tV&=eQ6=!tV'h!s+$iQ5jQ5vO2S6>O2S6?!wd0vO!#Wz$aS6@!s^'vQ6@!w_'vO2Q6?Q5|Q5v!wZ'6A!t&$~Q60Q1^O1S6BO1S6C!ua'C!ua$2`2S6Dg04;:!ua;EQ6>!ua/CQ!s9'!ua/CQ!#54+2S6F!u'$S6GeQ6G!u%&6?Q6@Q!tf%!tV1Q!tQ$<b!tQ;H!tQ5H!tQ8\!tQ-I!tQ&JeQ6Jg01=o!$_$-6!#dL$g!$^Z+2S6Lg04>HS6M!$_[&f!$_g,!$Vh'S6Ng04@>Q2eQ1UO2S6Og04@^S6!$OT$X!s?&3S6QQ1wQ6QO1S6RO2S6SQ6PQ6QQ6RQ1!#DZ$yQ!$W^%!$[H1c!}n-!$F,$!$[iH2l!$fx$6T!~[3!s$,S6!$c/-O2S6V!tW,6U!t>P!tD,!s+%]O1S6WO1S6X!tO=!tU'Y!tU0O2S6ZQ6QO2S6[f0Q6Qg01=US6\Q!s>$g01G7S6]Q6J!w-&65Q6IO1S6^!t}$`O1S6_O3S6`g01H<S6a!|U$X!y;%O1Q6!#X&%O1!yK$gg01HaS6b!sv+f1!sL$!z?$3!}7&1f0O3g04A>!#CN$O3i2c1y!z[$c!s+$GS6cQ6IQ6^Q5@!so$^O2!}Y$_!s7'_O2S6dO<S6ef5O4S6fQ6`Q6]Q6G!uC-FO1S6gQ!u;%hQ!u6?6cQ6FQ6g!t/'g!t@+!t5%if7O4S6jQ6h!t5$=!t5-<O1S6k!xQ05TO1S6lO1S6!$d<$6nO3S6o!tRD<Q6k!tR'kO2Q5xQ6n!s7'nO2S6pO<S6qf9O4S6rQ6o!t]$9!t]-8O1S6sQ!t@%t!t@D8Q6s!t/'s!t@+!t5%uf;O4S6vQ6tg03?XS6w!ue&x!{;$U!ts$S6yQ6w!yR&z!s?'^O2S6{!s?$!t`$|!s?'sO2S6}!s?$!wg$~!s?'gO2S70!$mV$5TS71g01N?S72g01a\S73g01bHS74!sI$279S75!s1&b!s-%8C!#Dn$2S76g01c1S77Q1X!#>q'2S78O3Q!s;&jO2S79O3S7:g01dXS7;O2g016YS7<Q72O1O3g012[S7=!s5$g01NkS7>Q1Xf!ss$?g01OIS7@!vm$g01OgS7Ag01PKS7B!s;'Q6S7Cg01QUS7DQ7Dg01R5S7Eg01S9S7FQ!sQ&Q7CQ!sG$Q!sB%]S7G!v+%URS7H!x2$\O2S7Ig029?S7Jg01THS7K!sA$UO2S7LO4g01V5S7MO7S7Ng01W_S7OQ7DO1Q7NO8g01YB!tA,EO2S7Pg01Ydf0f2!xx$mQ1p!#Sm%mg01ZVf0f2O2Q1pO3dg01[B!t?%f1O3O4S7Qi2d4__ffpB212di2e8__varma!#k1$ei2f5__wit!s5$fi2g4__x!#:/$gS7R!z]&1Xf0!#89$7S!s6&1!s6$!$<&,gS7Tf0Q2ef9O2i2h7__arith!t$$hi2i5cstr2!s5$ii2j!s5$1!s5$ji2k!s5$!#P6$ki2l4cstr!s4$li2m2L!s@%m!s+5!#>q%Zf0O1Q6Rg011cS7U!#6I&4AaS7V!#I<%!$s&-fOQ!#4J%!#3A$!}h%vQ6tQ6|Q6}Q6xQ6yQ6~Q70Q6zQ6{!v&$XQ71Q72Q73Q!{U$!zq'mO2S7W!s:1lO2S7XQ78O3S7YO3S7ZQ7;O2Q!{'+Q!z~,eDS7[!|;&aS7\!xt$f1Q!{;%2O2S7]O4Q!{8&Q7A!z[94Cd!s?7Q7NO6Q!z++!sc8Q!{W9Q!{R$Q!{M%!#On&2S7^g01TkS7_Q7IO4Q7MO7!t/aLQ7_Q7^!sr4!s[Ag01VUS7`!tT,O8O8O8Q7PQ7Q!{^%!{R%!{I%!{A%i2n4__x!#]v$nS7a!xK'Sg02ji!{=%Q1ff2!#3V$b!#5a$f3O2S7c!$gU$!s3%d!$l/1!{u+!s+$nS7ef0!#B^-f9f=f]O5!{}%!{t%!{k%!{b%!{Z%!{T<5!#GI&f0O1i2o1sn200112o01021112Z1112a!sU$oQ6[!uO$1Q1fg01h>S7ff0O2Q1Tf0Q1hQ7!#A70!$x}%`!#@M/7gO2S7hO!#oy$AGf1!|H=!|B%!|<$!|T&~Q70g01K3!t7'!#VE$7i!s6$aO1S7jO2S7k!$kJ%7iO2S7l!#9q%7j!t{$Q1Ug01K[Q7i!s9$S7mO!%4<&7n!s/'o!s['!si$pQ3ug01LT!s[%f1!vX$!#]N&[S7qQ!sJ$!s['!sx+!x#$[S7rf1Q5@g01M8S7sg01M^S7t!t/'O2Q7leO1S7uQ7n!yR$!~4%!~2'Q7?!}dD1RUS7v!|:V!#9O$!x$4!#\\%!#F&,!xC,[Q!#F%2S7wO1S7xO1S7y!s;,z!s/'{O2S7|Q!~@1!te@IQ7`g01W<S7}!s7$|!ty&7gO2O3S7~!}Z'7S80!~A,v!#35[!tgQXA!v\,7iO2Q61O3!ta-1!#3>B!|\+Q7{!|W1{!uZ$S8!#IW$83!#j@&Uf1O2S84Q1Tf1!y|$O2S85!#30-f0f=f<O!#;a$hi2p6__sat6!s6$pi2q!s6%!#39$q!s<%!#3?R!#;3Rp-0!#5i%!#;<>nO2S86Q7ZO3!#:x%!sM2!#;X'X!s/'8Q79O3S87O3S88!s^;!t,%oO2S89!sr-9O3!sX+!#<2&O3O3S8:!},,[!sT$!s+%>Q1Xf4O2S8;f2Q!#<D%O4!#<F'3O2S8<O4S8=!}cBQ!zn/!~,;ebS8>!zF9!{I8g029fS8?!sB7f6O6S8@Q!sw;!{V@!}4%^!#=L%1]O2S8AO3S8B!|D$!{g$6UO2!|LI!sU%YO2!#=8/O7!s_C8AQ7JQ7L!sW+!#>_`^!tM$!uH%!#9?%2S8C!t+&S8D!t,+!vRXIQ7`Q!su+!uPBB!#4+/O7S8EO8O8S8F!#3IB!#?Y$i2r4__x!#=c$ri2s4__x!#uk$si2t4__p!#HT$t!}@383!#YJ$f5!$xY'f3!{J%G!#W|'6Yf!#vv%!#H}%4!#w1%Q1ff4f!s/$yQ1T!s`%!sl&5f6O2!s^%S8H!#@`-S8I!#@i4!s+$!%Cq$s!s+$tf0Q6VQ2e!#\<4f:f9f;f<O8!#5;$!#4mT\!#@T'C]S8Jf1!#6{$1Q1hQ8JQ1Z!#Z2$8!$Xm%S8L!#\i&fQ7f!sU,!#@W$S8M!sE+g01inS8N!sy1N!sy$^O1S8!$W?%S8P!sZ/kaS8Q!sZ1QQ!sR,RQ2=Q1EQ1E!$Iv0!$,L'|f0O1!wP%Tf3Q!$EP+2DO2S8!$s&%!xr$=!s-&;S8TO2S8UO2S8VO2S8WO2S8XQ7UQ8MQ8W!#BwR!{^$!#@ER!#5`-80!#;xF!#;T'7{!vO,!#;p&Y!#;Q1:f9!#;Q&!y<T8MeO3O3!$#D%!$=#$7g01fFS8Zp,1m!#xs$7fQ7gO4S8[eQ8[Q2t!#sU&2m'!#tJ8!s/%7!#n$%S8\!#A~/8]Q5DO4Q!#wW+!so$hQ8]Q5JO2S8^!#kp,4S8_!sQ9OO2S8`!#jk,4S8aQ!#v>+!sQ-!xl$b!#h[,4S8c!sQ9ZO2S8d!#g[,4S8e!uh0!sN%^O2S8fQ!#um-8gO2S8hO2S8iO2S8jO2g04DHS8k!vl,!ut$fIg04FRS8l!w,-{Q7gQ8]Q65g04HOS8mQ5D!vP%nf0Q!#ci$6`Q6ef4O4S8o!#ab+6hQ6if6O4S8p!#`i+6oQ6qf8O4S8q!#_H+6tQ6uf:O4S8r!{S?!{P4!#>M$!{U,!#8m?|!#<$+8]O2S8s!#8x'!{f9!{W%!sS$f0!{7Yg03:1S8t!#7G$!vi%!#w7Q!s%Vx!{C/!s$WS8uO1S8vO2S8w!~G$Q1fQ8^!s1$S8xQ6!#Sv&1fQ1Xf!#NQ$G!s4%Q1Xg03:\S8yQ1f!#hY%!#;R$!#hT&8zQ8wQ8^g03;:S8{!#;f/!s%&h!t#0!s19h!sS&5@!tC%;`S8|!tQ+<CS8}Q1h!tQ&4O2i2u1m!sc$u!s+$aS8~Q8]!{h$@!y/'Q8vQ5Jg03<gS90!#fa&!s%$65Q65!t[:5!#iX'!#ru%!ub&91Q8uQ5J!sD&5JO2O<OBQ82Q82!tE'2O2S92O<Q!|Q%!|A%!|1%!{y~!#E<$8s!{|&!ti$3S93!|7$~!|+C8x!{|[O4!{v,8nO2!uv$eO9O6Q2tQ8_Q8jg04J6S94!#4T,!#7%,fE!#~5,gQ!#8i-8^g01\BS95Q8O!wR+S9!$9h&aQ!#585^Q!sU'!|K$S97O2S98f0!wV~!wV7|Q7_Q93!#4FI^!#4F\Q!#4A+^Q98O2S99!zD&:!s?-!v3%nO2S9;O2S9<!sJ&=!~_>8zQ99Q9<Q!~5_8~Q8^!xa$!|-%^O2Q98Q9;!s|995!s|E!sJ$Q!#33&Q!#3-&Q8}Q95!#3%+!~|/Q8OQ8O!sW'OO2S9>Q97Q6nQ!~wN91!#rX,OBS9?!~\+!~Q~!~Q@93g04L>S9!uP$!#;Z%!uV$A!#P;&n!~j%BO!~lJ9=!~l^9:eO9Q68f7O6!~c&aQ8iQ!~^0!#B6,fA!~^=`Q!~JA`Q!~7~!~7@!#6m2O!w%%C!~MJ`!~Mh`!~M&D!~%&E!s?-!~B$F!s?&G!~BBDQ9F!~Bd`!xE$!|n%`!~B+!|0~!|0LCQ!{bNG!{b_E!{b$<f6!{b+cQ8hg04LaS9H!{@-!#JL,f!$6U'v!{g4b!#;<&!{k>bQ65Q5vO1S9I!{s~!{sNV!{s%J!{sJb!{shbQ9IO2S9K!{Z&L!s?,6_O2S9M!s?&N!{sBKQ9M!{sdb!xQ$!{s%bO2Q9IQ6_!#9`R!$0$+9O!|T~!|TJJ!#9E&!vl$P!|_LN!|__L!|_$Ff5!|_+eQ8gQ!|Z0!#SU,f9!|Z=d!|ZFdQ!|R~!|RPZ!|R%Q!|RJd!|Rhd!|R&R!|9&S!s?,!xd%T!s?&U!|RBRQ9T!|Rdd!xI$!|R%d!|R,!{q~!{qKQQ!{fNU!{f_S!{f$If4!{f$!#[0/!#[d,f8!{37fQ65Q8m!#\3,1O1S9V!{G~!{GN^!{G%W!{GJf!{Gh!v1$5tO1S9XO2S9Y!#X_'!sD%2VO2S9Z!{L&[!{LBYQ9Z!{Ldf!x8$!{L%fO2Q9XQ2V!#8xRtQ2V!sk&2V!#W;/!|2~!|2AW!xW&!vq%\!|=L[f!#W0cfQ9V!#W0-!$bq&!#g<%!#eC+5C!#gR65K!#gG-!sC3P!#g9-!#fc15W!#g'-!sC3[!#fu-!tU0_!#fg-!#n&$O2O2ei2v3AGC!uV$vi2w2DD!s2$wi2x2H!vF%x!s+$>i2y2L4!s2$yi2z2L3!s2$zi2{2L!#l1${i2|2L!$=<$|Q5fei2}2C!%%Z$}i2~2C!%-^$~!$fy'!%kg5012>i302C4pB0130!$gM1!sR612C3!sR$1!sRE22C2!sR$2!sRE32C1!sR$3!sR=O8Q2tQ2vQ2{!xi-1mQ8JQ71g04NhS9]g04PKS9^Q6:Q1UO1O1Q7<Q9]O1O3S9_O4S9`!se0g04QnQ71Q!sb$SdS9aQ6D!sb6bO4S9c!sb3UG!sb+W6S9d!tF$d!sb3eO4S9f!u,2N!s`%Q!s[%8Q!s[1O4S9g!sU/Q!sU+g04XY!%zo&!t60hO4S9iO2S9jO2S9kO2S9lQ2vf^Q9`Q9lQ11Q9cQ9kQ2vf0!s1&11Q9fQ9j!s:&!s1$11Q9gQ9i!s:&!s1$6KQ6LQ!$WC'6NQ6OQ!$VQ-!$S<%Q!$S7&Q7RQ!$ER&1!#t&&!$DF1Q!$DA&Q!$D<8GQ7aQ!$=B31f5fM!$=B&!$<j0!$<eB!#tC<!#t=$!#t119mQ9_!#3s31Z!#tn%!$7;'9nQ!y8%o!sQ51!$WM32lQ7!#l|3S9pQ!y@%q!sj>!#v9-!s82!$Yj?9r!z,0!$?D5[Q!$9d+!s['sO!yx2tO4S9u!tk/9sQ!z6%vO2S9wO2S9xO2!#@n/!vc$f@Q1!$7K&9mf0O2S9y!$7N'9m!#@p%9!%@%$9z!#}>%!$@h&]!sa,1O2S9{!#~]'!sa%5nO1S9|O2S9}O2S9~O2!{+$!sN08KO2S:0O2O2S:1g04Z<S:2Q9{Q9~!sQ2!#=+,8KO1S:3O2S:!$f~$ZeS:5!s\${Q5@p-0Q9{O2Q1G!s1%Q9{O3eO3!#?Y,T!#>//T!s=&8!uv$!#q@6:6f1f1!#>E$!uf$:7Q9}Q:4!#@2b9mQ9m!#?E%9mO2Q9|Q:3!#@2RnQ8K!#@w&K!#@2$O<O6f0O4S:8Q:1Q7kQ7oQ7qQ7rQ!$Bh\Q!$Bc\9mO2S:9Q!$?sQ!#A%%:9!#eU&KO2!$?q-::!$'&+!$?|J!{M'!z7';Q!$?N36f4O2S:<!#5$$i34!$?A$3pB2134i35!s6%2!s6$5!s<'63H!%Fy$36Q!w=$!$4B3!$<m+!$<7D!uQ/!$6+I!s+$r!s+$s!s+$!$5l3:;Q!$4Rc3f1f4f5O8S:=!v?%!uj&7UQ:1Q1yQ8Y!$3[+9!%Jh$:>!~+,r!#jd$:?!wF%@!sS-s!sS%A!sS,s!sS&B!sS%CQ8UO2S:DO2S:EO2S:F!w2%!{7Y!w'-::!yVG:;Q:1!yD23!u'%G!v'/!$0l2!#Y#/9mQ9zO4e!#Yn$9oQ9x!#7G0nQ9bf<!zn&1fQ9nf0O2S:H!#7G+n!#7G&bO1O1S:I!#7G:n!tl%J!vq,!sa$5!$y|':KO2S:LO2S:M!#7L$!sS11Z!$?'&:N!wK%OQ:2Q:JQ:M!sQ3!#4Q,!s\&1S:PO2S:QO2Q:5!s\$J!#7L%:J!#7L'!s=$!#7LB!#7+%:7Q:LQ:Q!#6zcnQ9!$hi&9nO2Q:KQ:P!#6zR!ve%!ue'!su&!vQ+O<S:R!#74-SQ:O!#74~!#74InO2S:T!#74ZT!sm&!y0-U!#7</V!#7<T!{B'!yz'W!#7<1Q!#74&!#6l$p!#6x,!#4,%!vz$!#6q`V!#6qvW!#6qIQ!#6M16\Q:1Q:FQ7UQ8YQ:E!uX%!yBY!uQ/!$?sG:WQ!$?Z0Q!#573!#59?nQ:I!#59+qQ9w!#590pQ9ef8!xk&1fQ9p!#59$X!#59+p!#59&e!#3N$Y!#59:p!#59$Z!#49+!sa$5rO1S:[O2S:\O2S:]!#54%!sN0!#9T$^!z3%_Q:2Q:ZQ:]!sL2!#EU-OO1S:`O2S:a!#5&%ZQ:Z!#5&&Z!#5&+ZQ:Z!#5&M\Q:a!#5&cpQ9p!#5&&pO2Q:[Q:`!#5&RrQ8OQ9>O<S:b!#4k-cQ:_!#4k~!#4kIpO2S:d!#4kZdQ9A!#4[/e!#4[U!zd&!yN'f!#4[TcQ:_!#4[`e!#4[vf!#4[l!yD$!#4[Xe!#4[Rf!#4[`pQ:Y!#4[+uQ9v!#4[0rQ9tf4!xk&!#FS$0O2S:g!#4[+r!#4[&t!#4[$h!#4[6!#G+0!#4I$iO2S:jO2Q:@Q:2Q:>Q:j!sO3`O2S:k!#3t%>Q:>!#3t&>!#3t+>Q:>!#3tMiQ:k!#3tcrQ9r!#3t&r!#3t'!#3;0lQ:@!#3;~!#3;IrO2S:m!#3;Zm!#3;2n!#3;U!yD&!#Lf&o!#3;TlQ:@!#3;`n!#3;vo!#3;b6\!#3;%7U!{m$D!ua%!y;Y!uZ-:n!#3DGoQ:@!#3DB!#3F?rQ:h!#3F$!#3=/sQ9hf3Q!#3=+s!#3=$p!#3=+s!#3=&h!#3=$q!#3=7!#Rn/!#3=$!{6$sO2Q:CQ:2Q:AQ:s!sO3`O2S:t!#3=%AQ:A!#3=&A!#3=+AQ:A!#3=MrQ:t!#3=csQ9!%6q&9s!#3=9uQ:C!#3=~!#3=IsO2S:v!#3=Zv!#3=2w!#3=U!yD&!#XP&x!#3=TuQ:C!#3=`w!#3=vx!#3=k6\!#3=%7UQ:CQ8U!uj%!yDY!uc-:w!#3FGxQ:C!#3FD!#3H?sQ:qO4e!#|@+Q2v!t7%w!s+$!#z&&372G5pB0137i382G!#xz$8!#yND92G!#xz$9!sRE:2G!#xz$:!#xzD;2G!#xz$;!sR=Q2tQ2wQ2zQ24!&vZ54!&vZ?g02HDp,!%c'4FQ5@!'4}-g02JMO4g02L2!%c61!&#B$g01o9!%\X3!sB$if0O!%p20!'9%%!~2$!'13&3O2Q2LO3S:y!sI$C!s+$!%y&$!s[%!&f%$!&u<&!$Xc$:z!sp,!&u?$0O!&u?/fQ8S!''V/:{!#8T$S:|O!$$A'!w7$0!%}f2E!tt54O2Q3JO3S:}!sI$G!s+$H!s+$IQ!sy5g04[KS:~!%_j8f4f3O6!&$n1!t?16O2Q3SO3S;0!sI$P!s+$Q!s+$R!t?0!s9$T!sh57O2Q3[O3S;1!sI$V!s+$W!s+$X!s+$Z!s[$!&Eq$eQ1l!sz,!s~$!u4<8f7!u4$!&aX%!tD0:O2Q3iO3S;!tg%c!s+$e!s+$f!s+$hQ!x=/4!wc$;3Q!x=24!x=31!&a9+!s=$!xI-;4!u02!td4;O2!sg&5O1!&8T+;O3S;!&yp$;6!s\$fQ1UQ;5O2S;7!s7'hQ;5!tZ&!&8[2!s?+!&8[55!&8[&;8!&;{%!uj'5!u+%9!uj35!uj4{!u^1:!wfI<f;!yt%!uz0=!uz+7!uz/=O3!uw%;Q1!&+=,4C!&;M%8O1O1S;!&{E%!&Z9$!u]/8!u]+=!u]28!u'%>!u]38!u]/S;?!xL,8O1Q!t8%!ul/@!xJ4!&=b0?O3S;AO2S;!&-J,;A!&=b-9!u;%C!x,3A!x,=9!uN+D!uN29!te%E!uN39!zq99O1Q!tH%!uK/F!x7G@f?!x7%!ug1A!&|V'fQ4HQ3!uM&!&\F$!u:/<!u:&!u72<!tQ%G!u73<!w_1HQ1fQ3D!u-1I!wQ5h!th,CO3S;J!w@/=!w@%K!w@3J!w@==!u+9=!tO%L!u+3=!w=9=O1Q!tE%!u5/M!w;EDfC!w;+!uQ-EO3S;N!uQ/?!uQ%O!wD&M!u>3@!u>9@!tX%P!u>3@!u>9!s=$!t>$@!t>%Q!uJ3R!wW0!sx'!u/+GO3S;S!w5=A!tu9A!t'%T!tu3A!tu9A!tu+A!tu%U!tu3V!w?CHfG!#4e,!u9/!}=$W!u9=D!u99D!tG%X!u93D!u99D!u9+!$~g$;Y!u93Z!w--!tM-E!tM9E!s[%[!tM3E!tM9E!tM+EO1O1!tJ3\!v[ALfK!v[%!tf-G!tf9H!sw%]!tf3H!tf9H!tf+H!tf%S;^!ti1_!v3+!t1'I!s?%`!t13I!t19I!t1+I!uq7a!uo?PfO!uo%!tJ'K!s[%!'NY2fL!tJ9L!tJ+L!xd%cO2S;d!tP1e!|k21VfM!su9M!su+M!su%fO2S;g!';e/!uB<TfS!{h11VfO!t69P!t6+P!vQ5g022n!#Hc4WfVfQp+01OfUfMO9!st$|fQO1!s{&Q!#>W-W!&4m$!&D94!&Y=+Z!&\&+!&CJ4!sM,^!&Yd';hO1S;i!&Ba4!&]04bO3S;j!t/1!&B#0!t/,k!sM1!&A;0!t%5j!&^3-!&@\4!sW5n!sW3!&?}0!sW5r!sW2!&?F1!sW5v!t03!&>g0!sW5z!t036Q47g04]?S;k!sV6}!sV/!&^++|O1O2f1f}f|f{O3!$DT%M!s+$!&Ui2!#Q_2x!s+$O!#R,A!sL%P!sLHQ!sLHR!sLHS!sLHT!sLHU!sLH?!sL?212V!w]6X!x50Z!s?,YO3S;lfSfOf0O4!'A0/S!~Y+S!#3i$mO!'S+8SO!&Cm$!$KV/MfUO!#C>$V!s0%|fU!s]%!#e$&!#JO&]O2S;nf!%V%-;nQ1d!#;K$!#d|%g01JBS;o!&i^$fLO3S;p!t,$!&q?$S;q!s4'!#=g,_O3!so&!#[%$S;rQ;oQ1VfY!#5E%S;s!s^'!s;$O2Q!sp/1Vf[!sP&O!'U]/S;t!#ch4!#^d2!s%%!%Tg8qO2S;u!s:1pO2S;v!s:&86Q88!#\k$!%UW>rO2S;w!sZ'9!%VT35!s+$6Q7XO3!%VV$;xO3O3S;y!%U~5S;z!#_T+!%U|-!%V&,5O2S;{f6!%V&+S;|f6Q8<!%V4$!sW46O2S;}!%V[/6Q8;O4O4S;~!#g#wH!v:$TO2S<0!#g#/S<1!#g&L<0!$5C&dO2S<!$ET-!#bE'!u+;!$`ZD!%mE%mO2S<3!s4&6WO2S<4!$`e%!u<%GO2S<5!u6+!%nbaLQ7`Q<!u?'S<!u@m1^O2S<8Q<2!u5%<4!#k;'!u#b_Q<8!srg<0Q7J!xJ'3Q<8O3S<9!t$K!zF9!%]098O6!tZB5!xQ$!$fK$r!%\U'S<:!tY-81!%q`$S<;!s/%!#l-Ti3<4__x!#hF$<i3=4__x6!s4$!'Vv$t!#4d811!%r:$0O2S<<!#7@&f2!{r&=O!$lP'f4f6O2f2O2S<>!#GF$f5O2S<!#Yh%f7!sZ$f8!sW&Uf8O2S<@!#EU$f7Q1hf8f9O2S<AO3Q11f<Q1ff7Q!'gI&!#Z$%f7O2S<BQ1Tf7!%gL%!#78-!#7>%<C!s;5!#ngD3<!s+$!'fV$tf0Q2q!#;B%^O1!#F+-dO3S<DQ1Vf^O1!#:a'!v1$E!#GA+f7f6f=fBfNfRfVffO>!#mj$i3>!$PL$!#r=$!s<$3!s2-!%i1&Q6]Q;i!#=^&Xg01G^S<FQ4^O1S<GQ<F!#=d%1O3S<HO1S<Ig04]ZS<JQ;hQ<HQ6a!u$%!#>H$O1Q<!'eC$XO!'eW$EQ!&4Z'<Ff1!sG$!&4Z+1Ef1!&4Z$1I!&4Z'!yE$!$Xe&<KQ4^Q<G!#xZ%<GO!'kl%!tk-!sB'!t|,2S<LO<O3f5O4Q<Ig01I_S<M!#?v+_O3S<N!#>x%UQ<FQ<NO1O2Q<M!s|+!sA'!s|/OQ;o!wl,aO3S<PQ1dfOO3Q!#>Y7b!#>Y1!#>V%\!#Lu'!#>S&\!#>S6^!#>}&<Q!zD1g01[aS<RQ1Vf]!sr+!x6&Q1d!#^2$<SO1S<T!s<'!sv&hQ95Q1dg01\_S<U!t6/O2Q<QO!'y5'g01]<S<V!sI/!#QP&!td$!'1~,!u#%_!u#+X!sQ%<X!uu0g01]cS<!sR0!sx$!u$$2S<!#l3$!s7%!sL$`!sx+[!vM%<[!sQ$!sx-^JS<\!sR/Q<!&/B%Q!uU%aO!#Q',!s]+_0S<]!sE0!s]+!tI%b!s]+!s2$!sa/VS<^g01`2S<_!sQ/S<`eQ<`Q<R!xq,iO3S<a!t0&!wS'!sD+jO3S<b!w\+Q<UQ<b!wS'1Y!s3,!tM'Q<V!s;'Q!wG2!s{+kO3S<c!t`&!w%&<d!wP0Q<YQ!sI&Q!w<2!sm+lO3S<e!sm&f!wE&f!wE0Q<\Q!sI&!w<0!sj+mO3S<g!wE3Q<]Q!s<'!w</!s]+nO3S<h!sG&h!s],^Q<_Q!s?&S<ieQ<if4Q5@Q7sQ!%~Q$!vY&<WeS<jO1!v?9oO3S<k!sl&l!v?&l!sb&f;Q!s`41Vfj!xR+m!sW&m!wn+X!s%<!#Gu1!#HZ';vQ7Z!#HD;!#H9'!#Hv+9Q!#Gx$!#Gu5!#Gr=;}f4!#Gh,<nf2!#G[/8O2f9!sG/o!#H+97O2S<pf9!s5&9O2S<qO4f3Q;{O4O4!#H-v<3!#G{1r!#G{M3Q!#GpO!%x'\<8!#Gi&HO2S<s!#Em$!%ud+<t!slA!%tp%!si%UO2S<u!#Ivh<u!%11+<8Q<4O3S<v!#GTj`!#GTi!tn&4!wu$S<wQ7_Q<s!#HVg3Q7JQ!uh58EO8S<x!#Fi&!$3sX3<!#F[$i3?4__x7!s4$?i3@4__x8!s4$@i3A4__x9!s4$AQ!#3+=!#G,$4!#G,$!$uz'f4!#3w%z!#3l$!%y[&6!}m$!#G@%8Gf9!#GL%f:Q1hf7!#Fw${!#=B&!#G8'hf:!sv$!#~~$G!}}$!s<$f;O2O!%zk$Tf6f7!#88%Af6!#87+S<|!#Fd1!#FvY3?!s+$@!s+$Af0Q1|flO!#[J&l!#G-0rO3Q1V!sF$!#G'&rO2!$mK8EfDfHfJfPf\fdO?!#G1&B2H!#Fy$Bi3C3H1!$pM$C!ud&B!#\Y3fBO2O2ei3D3H1!s`%Di3E3H1!$qR$Ei3F3H1!$qO$Fi3G3H11!s3$G!t$%i3H2H9!s2$Hi3I2H8!s2$Ii3J2H7!s2$Ji3K2H6!s2$Ki3L2H!$<=$L!tw'M2H!t<%Mp!#I22!%5_%i3N3NE!uC%NQ6\Q8LQ8X!s/$!%yv$\Q8PQ8V!s/$RQ8UQ4jQ1EQ8TQ4^Q!'CRH<N!'j00RO!&5c'!%{z$!z5$Tf2Q!%{k$S<}!$2P%=fX!'?m1!'=l2^!'k35XO2!t0/XO1!%}l/1VfX!y?+!&;H$2O2O2fTQ;pQ;rQ;sQ;tQ!#<rC89Q!&4^;!#^V-7:!#<\L!&4D$!#<a&!#]K,!#<=,;|f3!s?/S<!#]+w<4!#9v0=0!#9vACQ7`Q<w!#9kh7I!#9k+7^Q<sO3S=1!#9kl!&Ju5!#9k\s!#\4'8A!#9hg4Q7JQ!ue6v!vg[!&4tJ!x2$8B!xb+2O7S=3O8S=4!#;+fQ!#:Q<1O2S=5!}[%!#:G&f!}g$f3!#97$!#9}%4O2S=6!#:$%8!#:$$6!#:$'8!#:w$9!~a,!&4t$Q1Tf6Q<{!#:$,=7!#9z^f0Q<P!#9D'aO2S=8!#3Z%[O1O1S=9Q!#kV$f4Q1|!s/$3f9f?fKfSO;!vR$!$Lw->!$Gu%!$HP/3!%B7$L!$HP/!tB'\O2S=:Q1dO4S=;eQ=;p+01If]f\f[!ut%!%=\+;n!%7+-g04^C!#{_&!t{$<!sE-!&tJ&~!#VL$O1!sB'^!sa%_iS==f!%:M%Q9_!u$'!w6$X!#^@+!#p2&g04aPO2O2S=>!&}>01h!uD+_O2g04c5S=?O2Q95g04d\!y+%@!sA$fDS=A!th&!'vQ$g04h<S=Bf_Q1hQ=?Q=@O2S=C!#7u$O4!x;%i3O1k!wz$O!tK1;n!%:~21[Q!+L30S=D!#8&$9]g04i_Q5vg04kBQ5vO1!#7u$!%:>%=E!%HC$!w<1!uS'^O2S=F!ve&!w2:]!w25Q==!s=$!w,8!vj>`O2S=GQ!vh$=@O2Q!vW2Q=Bf`Q!vG3!vB7=FQ!uy$!uU%!$'&<_f^O6f0!sc-=G!ueA_!ue9_!ueVcO2!ubAc!ubI8!ub0!tE<<E!t<Ad!t<H!u3'bO2S=H!tH,!w&=cfb!$/-$!v'@fO2S=I!tpAf!tpPeO2S=J!tp-!%FH0=I!xWAe!xW9e!xW2S=K!xZ62!&:+$!t\-hO2S=L!uV,S=M!uY7h!uY&S=NO2S=O!u_1S=P!t02=I!uW$S=Q!uZ$S=R!%Dy1=IQ=Kf5!%^b/=IQ1dQ=I!$dH%=K!#3:$Sf9Q;o!'b9$fTO3S=T!#fT8gO3S=!#\Y&!#:4&V!#fZ%!#b,&S=W!sa'!s;$!#f]4cO!#~27=!#F3$!$\D=!#B_E!$b%+!$a7Cff0f!+&E$12gf0!wx+iO2O1S=Y!#;94!%_;+!vb%5uO1S=ZO2S=[!s<&!ux%\!#Q1&!s9$ZQ6mO1S=]O2S=^Q!sD$!%_K?=[Q=^!$g2b=IQ=I!#m:%=IO2Q=ZQ=]!%$?RuQ=!&8j&=]!%_K%=\Q=\!s;'\O2S=_O<Q=TQ=VQ=WQ!x6b!#Gi$I!#wc%!tC$3S=`!#H,,I!#Y&$=a!xZNQ1hf0!st$!s0%!wn%b!xm'Q!x]7!%_C'=IQ=SO2!uc$!&7M'=PQ=R!tq$>!}/1MQ=Of!%Z>%!}51LQ1d!~}&=L!t[%95Q1ZQ5IO1S=cf!''l$=d!ys$wO1S=ef;!#q2/hO3S=fQ1dfVO3S=g!|j0!#k5%!}R,h!}R&!}$'S=i!}R,c!}R7e!}R:j!#zf/71Q72g04m5Q79!$/[,9Q7W!#PI%!#PK-S=k!#PL2]!#eD+!#P$$f3Q8<O4O4S=l!$-3wL!#P,1m!$#C:5O6S=n!#M%D!$'c-!#P%J=`Q!&3z-=cO2S=oQ8C!#9I$p!#QC&!#K~T!$#O11Q8!&Xt$7dQ1ff!$[;$hf2!z4+=c!&Xw%=q!#~$3!#Jk6tf0Q1Tf4!%Zq%!%X\$6l!#EP+rO2!yW&f4!#6J'kO2S=sf3fIO6!#6N?dQ=eO2S=t!|'&!zl%u!#6F+d!vK&vQ!s<$!#6>@tQ=v!#6>cdQ=!%w1&=dO2Q=eQ=c!#6>RwQ=c!sk'c!#6>&uQ=u!s;'uO2O<Q=gQ=hQ=iQ!|w2!|G-!{}\=n!#SKF!zO&!$/R+!{gn!{a%pQ=o!#Vt$!#7`'!{Nff3!#T2$!u0$!{U&!yG$q!w7$Q<=!{EMf!#T^'w!{1,!z}=O4O9!#RH/=MQ=eO4e!s;3!#BM$!#EC4vQ=N!#ED0!sC-y!sC?z!sC4!#RJ%ma!s@%1!s@4oG!s@4!#Sa$50m!s@-!%ju'!s$,1O1!uK<=O!sE&O6i3P3Hk!{c$3Pi3Q2!s2&Q!#;e0QQ=Ef0!#En6Q!sz'E!#3X$xf9!#?<k!#`,-!#?B'D!#?B$y!#DbO!#?0%DO2S=z!#>~?!#55,Q!&,;$={Q!#DJ-Q!&,8$=|!#DBF{Q=|!#5&cQQ=Q!#4$&Q!&,50!#C\$!#CQt=y!&+g'!#C8RQ=z!v@$Q!#C/KQQ=x!#C/-O4O4i3R2A!$}8$Ri3S2A!$|p$!$P%A3Mi3T2A!$|p$!$P/=i3U2!'7]$3Ui3V3AGA!s3$V!tu$B!s+$!%zk$!%#O$!%,%$>i3W3RBC!t+$Wi3X4RBAL!s4$!'}y+!%#+;Y3RB!ts%Y!sSEZ2NK!sR$Z!sRE[3Sa!tT%[!$RKA>i3\3Sa!v=%\!sSE]3Sa!u%%]!sSE^2Ca!sR$^!sRC!s+$X!sLHY!sL7!'es-O;!sN$!+%<1weQ2tQ2xQ2yQ24!+x754!+x7?g02M!&%T$!%&B2!#Xs$!%%u%2:J!%%uP!%%^%!'zF$!%%d$!'ua$!%4H$zQ:{O2S=}!#Y,%!$T[$B!%$v;!%$_$!+'Q-4~Q11Q50Q!sj7g052dS=!#[@,!%$b-5f!%$b0!%$K$!+&X-51!s+$2!t'2!sG$T!sY$!%$<$!+&?,5!#gG$!#Yi$W!%$61Q!tY78f7!tY$!%$/$!%#p%!+%I,55!s+$6!sD$3Q!$~~0!s;$!sA%8!s+$!$~G0!'r:$!$~G5!'rS'!s[$9Q!$}D-!tt8<f;!tt$!$|h$;=Q!$|n-57!${P%1Q5!tU%>Q!${P-!s9$D!s+$!${<0!tU$!${06!tn1EQ!$yy+!tl8@f?!x=%!$md&;!$md%!tu$!+&f&59!$yu'5:!t#$GQ!$xr+!tg'UQ;J!s4,hQ;J!tu&!$xe5!tu1LQ!$wY&!ts8DfC!ts%!t3%N!t3+5;Q!$v#$1Q5<!sp$PQ!$v#&!tV-S!tV&U!tV3S!tV2TQ!$tn$!tT8HfG!tT+hQ;W!sb&iQ1gfCO1O1S>0!tZ&!xS$;XQ!$sQ$!tB0!#U?'KO3!tL2[Q;\!tJ:LfK!wm'!sm2M!sm4]Q;_!tC%;`Q;a!sv8PfO!zS%bQ;e!$lj=!$J7'U!$i02!$lt9;l!sM1!$lnB]!s~3!$lk04c!$lX=4r!$lNPi!$lNRm!$lNRq!$lNRu!$lN6Q!$lI7x!$lI541fwO1O2f0fxfwfvO!$lI&!'~|8!#;~8O!#<LGP!sLHQ!sLHR!sLHS!sLHT!sLHU!sLH!$lIVS!x00U!s?,TO3fNfJ!$lF3N!$1a'N!#3;$1O!$lF8!#Of$!$lF/g02<@S>2fPf!+/K,|!$xu$VfPO1O3f~fWfVfUO3Q2=Q6CQ6CQ!#xR7X!#y@&!#Q/-41fW!#Q-0af0!#PE-S>!#u[%GQ1Xg054YS>4g02dbS>5Q6Bf0O2Q1ZQ2nO1S>6O2S>7g0557S>8!t%$3O2i3_2w!$>J$_!#@<$!tu>Y!tu:X!tu&!t^/Q>7Q>8!sA$3!#@Y$3_!#5V7YfXO5f0!tC<[!tC:Z!tC=Z!tC%!sv1=:!sm8[!w%3!#TH2!t%+4Q!vt%1O2Q>6O2Q>8!sd$3!uM8]f\!uM$!tO-F!tO8!#}r1af3!tOC4!tO-^!tO$4j!w}42m'Q=8!t@8`!t@%S>9!v[7`!wx/f5!#wx2G!sy8!#}H1af5!u;1S>:!u>55!u>-_!u>$!#Wc/GQ>:f!$+d,=8f!$up-=8!#[2/>9!tK,6!v`21!}u%!%v35=Hf1O2S>;!$=X'=HQ65Q5sO1S><O2S>=O2S>>!yd%!sN11ZQ6WO1S>!+9x%S>@Q:2Q>;Q>>!sQ3!#Ut+>?O1S>AO2S>BO2Q8yQ>;O1!%\fG>=Q>B!#W>cHQ=H!#W>&HO2Q><Q>A!#eBRsQ>?!sk&!uu$!&;s->CQ>@Q;o!+?E$fMO3S>D!#D`%2VO2S>!&rg$!#pV$D!&Uh$!#pV&>F!$yDJ!$wG,!$v:[!$uZW>?O2S>G!$ThM!$tYD!$t+g<8Q!&Wo&!$sy4!$pG\!~i$!$<T%!s8$!$p7<!$p-/!{~'Q<>Q!$oi,!xq%Hf8O2Q!$nbrbO1O1Q=f!$cw&=L!$nI/5fEfFfNfRfZfj!$nI+`7__sat!$N6%`i3a!$nZ$!$M8$a!s<'b!sM&!$Ma$bi3c3Ha!s3%cQ!{[%6]Q4!$nl+Q<FQ4dO1S>I!$ng0>JO1S>KQ<JQ4hQ>J!$nb?<KQ4dQ>!$#F&>I!$mv6!$mc%?O4Q>KQ!$m^-dO3S>LO!#O~&<FQ>LO!$m^1!$mK$4mQ2VfPO3Q!}W/=U!}W0Q<R!s9'!u^,2V!$l<$>MO!#Mv&=fQ!$gW$2VQ<UQ=!&cB$O2!sy$!s3'!$gW-!s;&!$l'%!y;%!+~N,!#|a$!s=%O!sM%>O!th2!sI+Q1T!tb&!#OX$!s4%YQ<!+Y1$S>P!#Cd$>P!$gP4!+YT%>M!x2'UQ<c!#O>+!sP']!s<+!sP+1YQ<e!s:%<e!$g62!s?%S>QeQ>Q!$g61!v8&>Ne!$fQ1<g!s\&R!uh&R!vd+X!s%<!$e~=;yO!$fM;u!%/`286Q7YO3S>SO!$fPV<qO4f2Q!$f+5!$ez$!%/$'!$eua!$eHQ!#7^O!t#A!%,~$lO2S>TQ7J!$bKL!$fG9!$e\H>T!u5j!$c[&!#9%'!$cXg!%,|%!#9u4!$cSi!s+$?!s+$@!s+$!$c;B!$c2/!#=Q$!~Q$!}k%f9!,N&$!$c>&7f9!'],$!s6&4f5O2S>Vf:!sZ%!s;$9!}<$f:!s7&U!s0$!$b[~i!#Q_'iO1O1Q<kQ1V!s<$!#M<&o!$bQ:>f<fHfJfUfYfa!$bQ&pB213!']'$Tf<!$b>4<O2O!w[%3J!s+$K!s+$!$a2%!sd%p!#q&'!#;h$!&oe-3N!#;\%!$a'O;j!$a'I!,$?%!$a'/!$`f,\!$`f@;j!$`f5\!$`f0\!$`f4\!wJ+\!#Jo+fX!#>7%>DQ>FQ!#73C!%?=-87O3S>W!$`tF!sY%X!$`}%!#73>!$`>[!$_iH!#3;'!#6EmIQ7J!$^r+S>X!#5,fs!#5,'!$^uh!#5,%!#5y3!$]R~!$]I&!#4^/1f3O3S>YQ1fQ>Hf5O2Q<@Q!$\^c4xQ=JQ4zQ!%-t$!$\F$_O1f2f>fKfOfW!$\F/!#G:$c!$\FK=G!#T[%>:!$-B'f0!#~p$d3H!#\p%di3e1R!s1$ef!#|/@B!sL$_!#y^@3U!u%$!#~Q-!#Ij$!w=%W!s+$!#}mEf3SbA!sS$f!sSEg3Sb!#}A$g!sSEh3Sb!s3$3h!#dEBi3i2Kb!sR$i!sREj2C!sR%j!#eEG!#~;H!w5B2ZO!,q=$!+d^/Q2xe!#6~%2}Q3YQ3:f3f2f1!#6n$3;Q1t!#Hu%!#fP%f4!#j|,!#7n;f4!#7m/3`O3g02R5S>Z!#_t'3!,}E&f5f4!#z?$=Q3>g03AB!#`A0!sP,8f7g056bf8f1O2fVf8f7!,wI&!%c9'7!#;s$!%b?07O!%7&,!#I>,g!sU-fQ3@!%b9/1!,vx97O1Q3?O!,vx0Q!#z5$11Q;?!t/08!t/';@!sx<!%wR%!sx/Q!vJ-!#c@':f9!#u7$!uc':!uc7;!uc<;!uc-!#<%$;!#<%';!#k-$[O2!u{H;O1Q>[!u%111Q;H!t?0<!us+I!sp<<O1Q3C!sp-!uq8>f=!#x&01Vf>!u_<?!u_4?O1Q!%se$!uSF!sS&!ta-!t'/@!uK+R!sh<@O1Q;Q!sh+!uI8BfA!#}G,1gfB!u+4CO1Q!#{v$!u+F!sS&!tB+11Q;Z!sT<DO1Q;Y!sT&!tn8FfE!#}a,1VfF!yC+F!#BF$!teHG!s\+G!s\$!t@%fJfIfHfAfB!#rX';^!#r@7HO!#r@3Q>2fJfHO!#r;,J!t;%J!t/%!$nM'VfLO1!#hk+;!$TB$!#h:%!#cTC!#DQ;X!%\T$>\!#DQ986Q!#Dm,!#THB!$Ti%4!%\L1]f4!%\0%!#dq~!#dq+<3O3S>]!#Djh>]Q7_Q!%Zq'!#Chc`Q<0!srK!%Wk9@Q!%Vv7!&Cuj!#e:1f3O2S>^!#QR&8Gf2O2Q=6Q11f7Q1ff4!%UR,=w!$Ul$!%UH:!#D_D!#eC0Q!#7s$_Q!%t7%!#e@+5f4f:fFfTO9!#Dc,!%TS/Q6]!#>/+N!#>/&S>`O1!#dn-fNO1!#dj1aO1S>bQ<JQ>`Q>a!#djAfN!sl'!%SI&!#}d$!#dq;GO4Q>b!#dL1<M!#}o$!#dq%fP!#3D$!#I+4!#OX?>\!#_e5>S!}wI!%FV$!#^t'!#_937!#_9~!#_96!%`~'!}/b!%,h$!%dw'!#^{Y!t1A9!%-#NB!#]X/!~'/E!#]VjQ!yQ8!#]D,>V!#OZ,7!--R$!%AR+7!#]:+>Vf8!sQ$!+;K0!#\bR!#\V$QO1Q!~-,!#\>75f4f6f8O:!~7,!#[@0!#[:OfN!#[9HfO!#[8?M!#[8?fN!#[75M!#[70M!#[7-;gO2O2f!#Zn0!}g,W!}g2!&UYM!#9+:DQ=2!{aE!#Xi,=3!zGW!z+37b!#V`%!#98$>!,B4%!#9N$Q1Tf3!zG&!ykGf0Q>1Q!$5m$f2!$5M%f1f3!$_v&!#V+K!&22$!#9\%K!#V/$S>ceQ>cfsfMfLfEfJO4Q11g02SkS>d!%#A'!&2=$;cO4!u\,!+R-&>!#Ci$1Gg02WnS>eg02YVS>fg02[>S>g!#dy$P!%K?$g02\gS>hf!#D}%1g02^OS>i!%%R-VfP!+AN%71Q6CQ6Df2O1Q7<Q6CO1S>jO3S>k!%#c%fQ1U!%D~+1ZQ1bO1S>lO2O2S>m!w+1i3k1v!}R$k!v}$!$H]%!ua0MO1Q;f!ua7!vY%O!#=7$n!#3Q&>eQ>fQ!u^'Q!%Mw%!uY-Q!uT3Q!uT&!u:$!tq3!tl/!#IR7OfNO5f0!u'1OO1Q>n!u'=R!#e4&!u$5T!u$FT!u$L2t!tg'!z2&!#5T$!th7;!+XX$>o!tb5U!tb2S>p!te-!%+0%!&'@$!#C3$q!tiEg0592!{u0!ti%f1f5O6!tm&>oQ>pf4!#YB$!$@%$!v+/!t6/!vF7VO1f4!zv/3O1Q>j!%5+&7c!~]&l!#Dl&!uH4WO1f5!sh/4!sh0!#ED&!sh%O2f0!tR4XO1f6!sh/5!sh0!|?%!%AW'!tY&2t!tY5ZO1f8O2S>r!sr,7!sr&S>s!su%!%uG&!sn%g05;9!w&,>rQ>sf1!$ia/!t#%!zU&Z!|Z%tQ>rQ:Kf>!#Hg+!$eI3!${|,!#Bp&!#k[Z!${?;4O6!#8~-!#C4B!$jn,8CO3S>!%_f'!#9:L!#KR-1Q84!%Z<%!%G-$1f!|/$v!{;-!#8s0!$z2%9Q=9O2f!%EV'7O4!#8k$!$kG+!w#$O2S>w!xL,Q>tO2S>xO2!sK,!';>+>yQ!sA$!$k[?>wQ>y!$;Cb>rQ>!&}B&>rO2Q:K!'?[':ROBQ>xQ>x!sG'xO2O<!%&k0!yB=8<!y=]!$y+H^!#H~5!#pYD>uQ:U!#pY$!$qJ+^!#r\+!$xcif!#`l%!xL%v!xL,!yt%3!#?l/!$xd@9O2Q=9!yz/!'^S&!$xS2>rQ65!,9^%>sO2!#nX,i3l2HvpB013li3m2Bt!s2$m!#lB1!,Tg43n2Hc!sR$ni3o2Ho!s2$!s+%k!ux$JO4i3p2H!#o&$pi3q3HW!v;$3q!$Qm@3Ui3r3AGR!s3$!,#Y$!$nu1012Ti3s3BCq!sx$s!#nCA!&@~2!sL??!sLCi3t2B!tF%t!u@A27O!#m6$!#mp$<!t$?!vu%u2H!v]$3!+@?$!-`?1yeO!'ok'i3v5OTHE!vD%vi3w5ATOP!s5%wi3x3RF!w5%xi3y2!$r8%y!#qdDz3RL!#qd$z!sSC!vNH>i3{2!$r|%{!vNCi3|5Hconc!u=$|i3}2WG!sa$}i3~2W!#tO$!'oB'!$[n:i402DJpB0140!sRE12WR!sR$1!sRE22RS!sR$2!uAB>i432SH!sR$3i442G!t2%4!vMD452A!sR%5!sRE62GL!sR$6!sRE72CX!sR$7!sRE82WF!sR$8!zsB>o").
Qed.

Lemma rticks_ok_drop_region : ticks_ok st -> ticks_ok st'.
Proof.
  intros [T1 T2]. split.
  - intros q sh u hl ch Hq Hu Hin. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T1 q sh u hl ch Hq Hu Hin).
  - intros q sh pg t Hq Hp. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T2 q sh pg t Hq Hp).
Qed.
End DROPREGION.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma rmrep_put_group_new : forall st m b g ai r (w8 : byte),
  rmrep st m -> (s_groups st) !! b = None ->
  (s_regions st) !! (fst b) = Some r -> r_kind r = RKGroup -> 0 <= snd b -> snd b + 16 <= round_up_pg (r_len r) -> snd b mod 16 = 0 ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st b) [C8 (pw st (Some g)); C1 w8] -> Z.land (bv_unsigned w8) 31 = Z.land ai 31 ->
  rmrep (put_group b (Some g) ai st) m.
Proof.
  intros st m b g ai r w8 (WF & CX & GL & AR & GR & SH) Hb Hr Hk B0 B16 BA R Hw8.
  pose proof WF as (RS & WR & DJ & WA & WG).
  split; [|split; [exact CX|split; [exact GL|split; [exact AR|split; [|exact SH]]]]].
  - split; [exact RS|]. split; [exact WR|]. split; [exact DJ|]. split; [exact WA|].
    intros b' gh Hb'. unfold put_group in Hb'. cbn [s_groups set_groups] in Hb'.
    destruct (decide (b' = b)) as [->|NE].
    + rewrite lookup_insert_eq in Hb'. inversion Hb'; subst. exists r. auto.
    + rewrite lookup_insert_ne in Hb' by congruence. exact (WG b' gh Hb').
  - intros b' gh Hb'. unfold put_group in Hb'. cbn [s_groups set_groups] in Hb'.
    destruct (decide (b' = b)) as [->|NE].
    + rewrite lookup_insert_eq in Hb'. inversion Hb'; subst. exists w8. cbn [g_meta g_active_idx]. split; [exact R| exact Hw8].
    + rewrite lookup_insert_ne in Hb' by congruence. exact (GR b' gh Hb').
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rmrep_set_mmap_counter : forall st m v,
  rmrep st m -> 0 <= v < 2^32 ->
  rmrep (upd_ctx (set_mmap_counter v) st) (write_to_mem m (wa (RCTX + 12)) (le4 (wz v))).
Proof.
  intros st m v MR Hv. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (length_le4 (wz v)) as L4.
  pose proof (munch_write [(RCTX + 12, RCTX + 16)] m m (RCTX + 12) (le4 (wz v)) (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(rewrite L4; unfold RCTX; lia) ltac:(rewrite L4; cbn [inside]; lia)) as MU.
  pose proof (wmono_write (run_segments psegs rc_inp rc_sp rc_mb) m m (wa (RCTX + 12)) (le4 (wz v)) (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m)) as WM.
  eapply (rmrep_ctx_frameW st (upd_ctx (set_mmap_counter v) st) m _ _ MR MU WM); try reflexivity.
  - intros lo hi [E|[]]; inversion E; subst. unfold RCTX. lia.
  - left.
    pose proof (rw_cells_write (run_segments psegs rc_inp rc_sp rc_mb) m RCTX (rctx_head_cells st) 12 (C4 (wz (c_mmap_counter (ctx st)))) (C4 (wz v)) X1 eq_refl eq_refl I) as W.
    replace (RCTX + Z.of_nat 12) with (RCTX + 12) in W by reflexivity.
    unfold rctx_head_cells, rsecw, ctx in *. cbn [s_ctx upd_ctx set_mmap_counter c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
      c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
    cbn [cell_upd csize Nat.eqb Nat.sub cbytes] in W. exact W.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold actives, active, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_active]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold usages, usage, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_usage]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold unmap_seqs, unmap_seq, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_unmap_seq]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold bouncess, bounces, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_bounces]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_seq c_brk]. reflexivity.
Qed.

End CANSEC1.
End RMallocKit_A2.

Module RASlot_M0.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W9. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06. Import MM06. Import MM06.ASlot_W18. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01. Import MM01. Import MM01.ASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rgmf_of_facts st LB sc g :
  RISTF st LB -> lmem st g -> m_sizeclass (get_meta_rec st g) = sc -> 0 <= sc < 48 -> gmf st sc g.
Proof.
  intros F (MEM & NX & PV) GSC SCR. assert (SC48 : m_sizeclass (get_meta_rec st g) < 48) by lia.
  pose proof (isf_mf _ _ F) as MF. pose proof (isf_lf _ _ F) as LF. pose proof (isf_ghdr _ _ F) as GU.
  destruct (m_mem (get_meta_rec st g)) as [b|] eqn:Hmem; [|congruence].
  pose proof (mf_gmeta _ _ MF) as FG. change (fact_gmeta (strip st)) with (fact_gmeta st) in FG.
  specialize (FG g b Hmem). cbv zeta in FG.
  destruct FG as (MSL & AVr & FRr & LI & FB & SCr & ML0 & (ai & Hgh & AI & AVAI) & _).
  pose proof (lf_mw _ (isf_lf _ _ F) g) as (MW & _ & _). change (get_meta_rec (strip st) g) with (get_meta_rec st g) in MW.
  pose proof (mf_masks _ _ MF) as FM. change (fact_masks (strip st)) with (fact_masks st) in FM.
  constructor.
  - exact MSL.
  - exact AVr.
  - exact FRr.
  - exact MW.
  - exact SC48.
  - exact GSC.
  - exists b, (mkGhdr (Some g) ai). split; [exact Hmem|]. split; [exact Hgh|]. split; [reflexivity|]. split; [cbn; lia|]. split.
    + intros S0. cbn. pose proof (lf_sc0_full _ LF g b (mkGhdr (Some g) ai)) as X.
      change (get_meta_rec (strip st) g) with (get_meta_rec st g) in X. change (s_groups (strip st)) with (s_groups st) in X.
      exact (X Hmem Hgh S0).
    + intros o Ho. exact (GU b _ o Hgh Ho).
  - intros i Hi Hb. destruct (FM g b Hmem) as (F1 & F2 & _). exact (F2 i Hi Hb).
  - intros i Hi Hb. destruct (FM g b Hmem) as (F1 & F2 & _). exact (F1 i Hi Hb).
  - destruct (m_next (get_meta_rec st g)) as [n|] eqn:En; [|congruence]. destruct (m_prev (get_meta_rec st g)) as [p|] eqn:Ep; [|congruence].
    exists n, p. split; reflexivity.
Qed.

Lemma rtaf_of_facts st LB sc : RISTF st LB -> 0 <= sc < 48 -> taf st sc.
Proof.
  intros F SC. pose proof (isf_mf _ _ F) as MF. pose proof (isf_lf _ _ F) as LF.
  pose proof (lf_lists _ LF) as (L1 & L2 & L3).
  change (fact_active (strip st)) with (fact_active st).
  pose proof (mf_active _ _ MF) as FA. change (fact_active (strip st)) with (fact_active st) in FA.
  pose proof (lf_links _ LF) as LK.
  constructor.
  - intros g Hg. destruct (FA sc g Hg) as (_ & GSC & _). pose proof (L1 sc g Hg) as LM.
    change (lmem (strip st) g) with (lmem st g) in LM.
    split; [| exact GSC]. eapply rgmf_of_facts; [exact F| exact LM| exact GSC| exact SC].
  - intros g n GM Hn. destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & _).
    destruct (L2 g n ltac:(change (get_meta_rec (strip st) g) with (get_meta_rec st g); rewrite Hmem; discriminate) Hn) as [LMn SCn].
    change (lmem (strip st) n) with (lmem st n) in LMn. change (get_meta_rec (strip st) n) with (get_meta_rec st n) in SCn.
    change (get_meta_rec (strip st) g) with (get_meta_rec st g) in SCn.
    split; [eapply rgmf_of_facts; [exact F| exact LMn| rewrite SCn; exact (gmf_cls _ _ _ GM)| exact SC]|].
    split; [exact SCn|].
    destruct (gmf_links _ _ _ GM) as (n' & p' & En & Ep).
    destruct (LK g ltac:(split; [rewrite Hmem; discriminate| split; [rewrite En| rewrite Ep]; discriminate])) as [LKn _].
    exact (LKn n Hn).
  - intros g p GM Hp. destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & _).
    destruct (L3 g p ltac:(change (get_meta_rec (strip st) g) with (get_meta_rec st g); rewrite Hmem; discriminate) Hp) as [LMp SCp].
    change (lmem (strip st) p) with (lmem st p) in LMp. change (get_meta_rec (strip st) p) with (get_meta_rec st p) in SCp.
    change (get_meta_rec (strip st) g) with (get_meta_rec st g) in SCp.
    split; [eapply rgmf_of_facts; [exact F| exact LMp| rewrite SCp; exact (gmf_cls _ _ _ GM)| exact SC]|].
    destruct (gmf_links _ _ _ GM) as (n' & p' & En & Ep).
    destruct (LK g ltac:(split; [rewrite Hmem; discriminate| split; [rewrite En| rewrite Ep]; discriminate])) as [_ LKp].
    exact (LKp p Hp).
  - pose proof (mf_ctx _ _ MF) as (_ & _ & _ & _ & B & _). intros i. exact (B i).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FPER.
Variables (st0 st : mstate) (m : mem).
Hypothesis MR : rmrep st m.
Hypothesis ER : ENTRY_REL st0 st.

Lemma rst0_region rid r : (s_regions st0) !! rid = Some r ->
  0 <= r_base r /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x14000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x14000 \/ 0x21000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x21000 \/ 0x22000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x22000 \/ 0x94000 <= r_base r).
Proof.
  intros Hr. destruct (mrel_regions _ _ (er_mrel _ _ ER) rid r Hr) as (r' & Hr' & K' & B' & L').
  pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (WR rid r' Hr') as (RB0 & RBAL & RL0 & RBC & RF). pose proof (rreserved_disjoint _ _ RF) as (D1 & D2 & D3 & D4).
  pose proof (round_up_pg_mono _ _ L'). pose proof (round_up_pg_ge (r_len r)). rewrite B' in *. atop_facts. lia.
Qed.

Lemma rmalloc_fp_cases_ER stE mE lo sp a :
  rmrep stE mE -> rmalloc_fp st0 stE lo sp a -> lo <= a < sp \/ a < ATOP.
Proof.
  intros (WF2 & _) H. pose proof WF2 as (_ & WR2 & _).
  atop_facts.
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC _]]]]].
  - left; exact H.
  - right. rewrite unsigned_lit in H by lia. lia.
  - right. unfold RCTX in H. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. destruct (rst0_region (fst b) r Hr) as (_ & RC & _). atop_facts. lia.
  - right. destruct (rst0_region (fst b) r Hr) as (_ & RC & _). atop_facts. lia.
  - right. atop_facts. lia.
Qed.

Lemma rmalloc_fp_image_ER stE mE lo sp a :
  rmrep stE mE -> rmalloc_fp st0 stE lo sp a -> ATOP <= lo ->
  0x10000 <= a < 0x94000 -> RCTX <= a < RCTX + 928 \/ 0x72f0c <= a < 0x72f10.
Proof.
  intros (WF2 & _) H CLO HA. pose proof WF2 as (_ & WR2 & _). pose proof MR as ((RS1 & _) & _).
  atop_facts.
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC FR]]]]].
  - exfalso. lia.
  - right. rewrite unsigned_lit in H by lia. lia.
  - left. exact H.
  - exfalso. destruct (WR2 rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (D1 & D2 & D3 & D4). pose proof (lr_lo_ge r). lia.
  - exfalso. destruct (WR2 rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (D1 & D2 & D3 & D4). pose proof (lr_lo_ge r). lia.
  - exfalso. destruct (rst0_region (fst b) r Hr) as (_ & _ & W1 & W2 & W3 & W4). lia.
  - exfalso. destruct (rst0_region (fst b) r Hr) as (_ & _ & W1 & W2 & W3 & W4). lia.
  - exfalso. pose proof (rfresh_image st0 a (conj FC FR) ltac:(rewrite <- (mrel_reserved _ _ (er_mrel _ _ ER)); exact (rstatics_reserved _ RS1))). lia.
Qed.

Lemma rauxv_ok_malloc_fp_ER stE mE lo sp m1 m' B :
  rmrep stE mE -> rauxv_ok m1 B -> rpres_except (rmalloc_fp st0 stE lo sp) m1 m' ->
  ATOP <= lo -> sp <= B -> rauxv_ok m' B.
Proof.
  intros MRE AUX PE CLO SB. eapply rauxv_ok_pres; [exact AUX| exact PE| |].
  - intros a Ha Hfp. destruct (rmalloc_fp_cases_ER stE mE lo sp a MRE Hfp); [lia|].
    destruct AUX as (av & vs & r & rnd & _ & _ & _ & HH). atop_facts. lia.
  - intros a Ha Hfp. unfold RAUXV_CELL in Ha.
    destruct (rmalloc_fp_image_ER stE mE lo sp a MRE Hfp CLO ltac:(lia)) as [X|X]; unfold RCTX in X; lia.
Qed.

Lemma rframe_keep_ER stE mE lo sp m1 m' A cs :
  rmrep stE mE -> rpres_except (rmalloc_fp st0 stE lo sp) m1 m' -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m1 A cs ->
  sp <= A -> ATOP <= A -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' A cs.
Proof.
  intros MRE PE H HA HC. eapply rpres_except_rw_cells; [exact PE| exact H|].
  intros a Ha Hfp. destruct (rmalloc_fp_cases_ER stE mE lo sp a MRE Hfp); lia.
Qed.
End FPER.
End CANSEC1.
End RASlot_M0.

Module RF_malloc_join.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf. Import MM08.F_malloc_join.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. Import PM22. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RF_malloc_enf. Import PM02. Import PM02.RAllocSlot_iface.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Definition renf_hyp {R} (K : mstate -> option (aptr * Z) -> Malloc.M R) (o m0 : mem) (st : mstate) (s : PState)
    (Q : R -> PState -> machine_state -> Prop)
    (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) : Prop :=
  forall (st2 : mstate) (g b : aptr) (r : region) (idx : Z) (m1 : mem) (s' : PState) (errv : word)
         (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 ra' : word),
    rmrep st2 m1 -> ticks_ok st2 -> unk_agree st2 o m1 -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m1 ->
    stk (run_segments psegs rc_inp rc_sp rc_mb) m1 lo (bv_unsigned sp + -48) ->
    rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
    rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
    rpres_except (rmalloc_fp st st2 lo (bv_unsigned sp)) m0 m1 ->
    (forall a, r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx - 4 <= a
                 < r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx + get_stride (get_meta_rec st2 g) - 4 ->
       rmalloc_fp st st2 lo (bv_unsigned sp) a) ->
    0 <= c_mmap_counter (ctx st2) < 2^32 ->
    slot_ok st2 g b r idx n ->
    (expo_cond st n -> rdv pans_mem o st2 (fst b, snd b + (16 + get_stride (get_meta_rec st2 g) * idx) + -3) = 0) ->
    mrel st st2 -> brk_link_ps st2 s' -> ps_m s' = ps_m s -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
    rimplT o (K st2 (Some (g, idx))) s' Q
          (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                   a0 a1 a2 a3 a4 a5 a6 a7 (pw st2 (Some g)) (wz idx) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1a0fc) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).

(* [comment removed for export] *)
Definition rfail_hyp {R} (K : mstate -> option (aptr * Z) -> Malloc.M R) (o m0 : mem) (st : mstate) (s : PState)
    (Q : R -> PState -> machine_state -> Prop)
    (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z) : Prop :=
  forall (st2 : mstate) (m1 : mem) (s' : PState) (errv : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    rmrep st2 m1 -> ticks_ok st2 -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m1 -> stk (run_segments psegs rc_inp rc_sp rc_mb) m1 lo (bv_unsigned sp) ->
    rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
    rpres_except (rmalloc_fp st st2 lo (bv_unsigned sp)) m0 m1 ->
    mrel st st2 -> brk_link_ps st2 s' -> ps_m s' = ps_m s -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
    rimplT o (K st2 None) s' Q
          (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (ret_pc ra) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rmalloc_fp_cases st st2 lo sp m0 m2 a :
  rmrep st m0 -> rmrep st2 m2 -> rmalloc_fp st st2 lo sp a ->
  lo <= a < sp \/ a < ATOP.
Proof.
  intros (WF & _) (WF2 & _) H. pose proof WF as (_ & WR & _). pose proof WF2 as (_ & WR2 & _).
  atop_facts.
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC _]]]]].
  - left; exact H.
  - right. rewrite unsigned_lit in H by lia. lia.
  - right. unfold RCTX in H. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. destruct (WR (fst b) r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. destruct (WR (fst b) r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. atop_facts. lia.
Qed.

Lemma rframe_after_call st st2 lo sp' m0 m m' m2 A cs :
  rmrep st m0 -> rmrep st2 m2 ->
  rpres_except (rmalloc_fp st st2 lo sp') m m' -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs ->
  sp' <= A -> ATOP <= A -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' A cs.
Proof.
  intros MR0 MR2 PE H HA HC. eapply rpres_except_rw_cells; [exact PE| exact H|].
  intros a Ha Hfp. destruct (rmalloc_fp_cases st st2 lo sp' m0 m2 a MR0 MR2 Hfp); lia.
Qed.

Lemma rmalloc_fp_sp_mono st st2 lo sp1 sp2 a : sp1 <= sp2 -> rmalloc_fp st st2 lo sp1 a -> rmalloc_fp st st2 lo sp2 a.
Proof.
  intros H [[X|X]|X]; [left; left; lia| left; right; exact X| right; exact X].
Qed.

Lemma rmalloc_fp_st_mono st sta stb lo sp a : mrel sta stb -> rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof. intros [HR _ _] H. eapply rmalloc_fp_mono; [exact HR| exact H]. Qed.

Lemma rmalloc_fp_image st st2 lo sp m0 m2 a :
  rmrep st m0 -> rmrep st2 m2 -> rmalloc_fp st st2 lo sp a -> ATOP <= lo ->
  0x21000 <= a < 0x94000 -> RCTX <= a < RCTX + 928 \/ 0x72f0c <= a < 0x72f10.
Proof.
  intros (WF & _) (WF2 & _) H CLO HA. pose proof WF as (_ & WR & _). pose proof WF2 as (_ & WR2 & _).
  atop_facts.
  assert (IMG : forall P : Prop, (forall rid r, (s_regions st) !! rid = Some r -> r_base r <= a < r_base r + round_up_pg (r_len r) -> P)
                 /\ (forall rid r, (s_regions st2) !! rid = Some r -> r_base r <= a < r_base r + round_up_pg (r_len r) -> P)).
  { intros P. split; intros rid r Hr Ha.
    - destruct (WR rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint2 _ _ RF ltac:(lia)) as [D1 D2]. exfalso. lia.
    - destruct (WR2 rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint2 _ _ RF ltac:(lia)) as [D1 D2]. exfalso. lia. }
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC FR]]]]].
  - exfalso. lia.
  - right. rewrite unsigned_lit in H by lia. lia.
  - left. exact H.
  - pose proof (lr_lo_ge r). apply (proj2 (IMG _) rid r Hr ltac:(lia)).
  - pose proof (lr_lo_ge r). apply (proj2 (IMG _) rid r Hr ltac:(lia)).
  - apply (proj1 (IMG _) (fst b) r Hr Ha).
  - apply (proj1 (IMG _) (fst b) r Hr Ha).
  - (* [comment removed for export] *)
    exfalso. pose proof WF as (RS & _). pose proof (rfresh_image st a (conj FC FR) (rstatics_reserved _ RS)). lia.
Qed.

Lemma rauxv_ok_malloc_fp st st2 lo sp m0 m2 m m' B :
  rmrep st m0 -> rmrep st2 m2 -> rauxv_ok m B -> rpres_except (rmalloc_fp st st2 lo sp) m m' ->
  ATOP <= lo -> sp <= B -> rauxv_ok m' B.
Proof.
  intros MR0 MR2 AUX PE CLO SB. eapply rauxv_ok_pres; [exact AUX| exact PE| |].
  - intros a Ha Hfp. destruct (rmalloc_fp_cases st st2 lo sp m0 m2 a MR0 MR2 Hfp); [lia|].
    destruct AUX as (av & vs & r & rnd & _ & _ & _ & HH). atop_facts. lia.
  - intros a Ha Hfp. unfold RAUXV_CELL, RLIBC in Ha.
    destruct (rmalloc_fp_image st st2 lo sp m0 m2 a MR0 MR2 Hfp CLO ltac:(lia)) as [X|X]; unfold RCTX in X; lia.
Qed.
End CANSEC1.
End RF_malloc_join.
