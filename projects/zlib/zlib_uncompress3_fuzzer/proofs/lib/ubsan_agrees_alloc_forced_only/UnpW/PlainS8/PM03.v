(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocNat.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_W1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_I.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RF_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM03 () := KReplay.lz_vm "#%iuC:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW7PlainS8:RM!sG$Rep5rmrepI47Corelib4Init5Logic3and00!tZ~!tZ3;rregions_wf!tE~!tE39!uy$_ctx!tC~!tC3=!tC%globals!w'~!w'5!tG$area!tE~!tE4<!uf&roup!tF~!tF;shadow!tF~!tF38rstatics!|i,7Numbers7BinNums1N00I9!t`uSpec6!tW%6!|_%00!~?82eq!s@49Datatypes6opt!sb$C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!u^%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!v:~loc9s_!#3u%K!uyC1C56Stdlib6ZArith6BinInt1Z2ltK!xO=Z01!u;~!xO%_base!y{>Z00!u4<6modulo!u8@2!sD=8positive!sKI3!vd>e!vF~lloc5r_len!tO<3add!tP~lloc;round_up_pg!t9v3Lib8RunConst4ATOP!~7<4bool00!uf~!uf%anges_free!#8>~!#8>3ef_reservedK!uyA1C!#A,7not!#6,8or!#AEw!vO&4MM159!#Bw+lr_lo!x3=prod!#96~!tb%area!yA~!yA%4aptr!#8s'decidable;prod_!#99%!#9R2Z!#9R;>!s]$!#9U3!#9s,Z!sD-!uP~loc7s!#BG$!#<m9x00C!xO;3fst!sC=snd!xi~lloc5rkind!xj~!xj%6r_kindK!uC~!uC,3!|=~!|=$ghdr!vQ~!vQ%8s!#Gm&4!#:m%5Lists4List2InK!#3:@!#?yv!th&:!s,%Tree>!#8M,_In!#9c~loc;live_!tA%!v479in_or_ap!#E'~!ux$s!#9s'!}s,!tW%7ListDef3ma!tT~!tT$A!#FW$_!v4,!#5\&8fin_maps;map_to_list!#HP/9gmap_fol!#<+2!#;K+!#;~88eq_ind_r!#:R<list!#VP~!#VP3A!#ND&!w\6!#6Q2appK!u0A!#FdG1!skB1C8!}5uRunHit:vdso_resvZ!t3zCtx6rc_inp!t/}5rc_s!t-~5rc_mb!{C9eq!x-4!{],2!#D&~!#D&/>!#JJ,_g!#@3v6Common7RunDraw:atop!#30%<!}T~nS84PM03=!}Y&Kit_A27CANSEC1!#]1&g!#JQ~!#JQ46RMLOCK!#8h~!#8h$next_rid!#:@'9micromega;ZifyClasses7rew_iff!#Qd;4of_N!skB5mkrel!#7O77iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sW'!uK;>pow_pos!sNC3pow!#Gu74True!#X;=:pow!t'&!#:@;:comparison!sp>7!sL%eI!us5:ZM!wT,!s\$!y`$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#=U<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E3!#bvC2!skE7!#`k=N02!xz<8B!v|&!sH6!{K-CZ!sT$Checker_sound!sXA=!sX0!sR6!{_&4find!}9=div_mo!sG=3mul!sC=div!sC<=mod_pos_b!uC$!sM@neg!sM25!u:$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#54<1!#apy9LiaTuning9zify_doneK!x5@!#54/2!{ZD5Psatz06!sOK!|t=3nat!sEC1!u2N1!#7@?3!#4XE6!#DF~M13;!#Ab+B8!sW$_on!#~a~!#~a2RLIBC!#v:~!#v:2RGOT_SSP!tB~!tB3:RSSP_GUARD!#ct~loc4conc!uP~!uP4rarea_concI!#dt%9bitvector;definitions2bv!#]Rw3Lib3Mem2wa!$$v~!$$v3!um$lr_loC=!#LB~!#LB?9NEWREGION@rnr_old_disjoint!#5bJ4!#=|=3Pol!#Qi-!#wg53!#57?!#@=I!#C\F3!xL~!xL5group_!|Zz!#TE8;!yc$!#eS$!yi~!yiM8rnr!uy$!#>q73and01!tw~!twM>rnr_!$7C,!#Vb~!#Vb@>!$7S'_extP!#m#~loc4mctx!#m#~!s>$3ctx!vq~!vqEarea_rep!vq~!vq-et!#z1~!#z1$7s_metas!vu~!vuC?!#59%!vv'!~#~!~#R!$6]$_inv!#8@~!#8@3!$<r$_rep!#@3}5wr_atC4ELinuxProcessSemantics?!s<23Run<run_segment!$@$~!wk&Img5psegs!|v~!{h$cellva!$2G~!$2G$9cell_rea!$6@~lloc:get!$CO%K!vZ~!vZ/1!zh~8bytes_at!#A6~!#A6/2b8!|#K>Riscv!sE+5wviewI!scJ<MemImageType7S!|i%00!tJZ<find!}W'C!#Lp?;bv_unsignedC!t{W<seg_wri!$2z$!t~Y?!ty&_byte!#4:M!tW09seg!sg$s!#m\<to_N!#^a<sub!tHX8!tH$ase!#n:76!#~c$!#l/75False!$5%3!sC%9!sC$!sb$!}r~loc6!#3$$00!#<^~!#<^K:rnr!$Q3&!un~!$2t$!t6&!$+<%!#h3%;from_!s2%!$%s;2i!#7c~lloc7!w]&!#5C~M14<!wU/A!#:8'!v9&!zY97f_equa!#h=<6of_na!$<|<6lengthI!#cZ?!tJ4Peano2lt!#9Y}3mrd!$5e7nth_error!#y|A;!#zi%_rev!$2S8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#|&D!$88x!$&T%8PropExec7seg_ro!#|x85Nat2Z6inj_lt!sH>!#|{,!#p<;add_0_r!sl>8inj_suc!#bx~!#bx2?!#II,_ext!#6p~!#6pA:DROP!#YK&d!#YK$!t]~!t]N>rd!#N0/9!#5Vz!$B[,7optr_i!$BT~lloc@c!$Ce$meta_h!#Iw~!#Iw$<c_avail!t?$!uR~!uR&!uM$are!uR~!uR,!t>0tail!t>~llocB!vj/!$l|%!#Bw~oc6active!#D,~loc8brkstate!#RV~!s>$5c_brk!vS~!vS$m_prev!|g~!|g$get!xw%rec!uH~!uH&next!wc~!wc$m_mem!{8~!{8%!uA~!uA+6g!wa$!$F/9x!#m8~!#m8C!#;-9old!#FTy4Step8rw_cel!${}~!${}34RCTX!#B:~!#B:3ctx_head!ua&!vny3Arr6u64arr!#\u~!#\u/7!#8W$s!t?~!t?16usage!va~r5u8!v`~!v`4:unmap_seq!vc~!vc28bounces!t@~!t@2>ctx_tail!{h&!#5W'!$_61seq!#RC6:!#TD$_seq!#e8~!#e80pw!tY?map!tY~!tY2wz!#<R~loc5!|e$!t3~lloc9!{Q+!t7~lloc7!{F&!|_~!|_2!$,d%e!#\f<!$u9$!#\F16Specif7sum!$}_%!#Ul<!$Tx';!#:W~S84PM22!#:\&_fpCr!$eF&!$5D'2!$3HE7!#}E~!#}EC!#?<&!sq%!#c/~!#c/2<!sX$_on_sub!#:Ey5Cells:!uX%siz!$`w~!$`wB=r!#?Y$!so%!$Q{D5!tz~!tzC<ru8!ty+I!wb~s4cell00K!t2~!t2&2!$'~~!$'~2RNEED_LOCKS!uQ~!uQ'4!$'H~!$'H':RPAGE_SIZE!uJ~!uJ'!$#lz!%8>'3CA!$gvB9and_morph!#lXBeq_if!%N>~!%N>4!$9v&!#na75proj1!uUCnot!uU&!w2~onst6SECRET!#@\~loc8a_nslot!#`c~lloc6NSLOTS!uD~!uD$AREA_HDR!#EC~loc9META!~4$!#O1~!#O10meta!#U9{!uS/4aadd!#4\~!#4\%5!vZ~!vZ15zeros!$`zM3!#Jb~loc7m!#js$!t5~!t5&freed!w/~!w/19!zc$word!#7}~!#7}1:!$F~+!$4r<lan!#s|~lloc<g_!#]G$_idx!#eB~!#eBL:rd!$2t'!#G@~!#G@Bwr_at!sn%!#Nx~!#NxC!$A@&!sq%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RMallocKit_A2.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Export MM14.MallocKit_A2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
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
  ltac2:(KReplay.run1z (kr_t_PM03 ()) [] "#'}Sp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p,2MRg0000S10p,4RCa1p,2rcp,2stp,1mO4g001aS11g002<S12!sM4O3S13Q!sG$43S14!sn:S15!sK%5hS16!sK11mO3S17!sF%7aS18!sk<9!sK%9XS1:!sK,!sF&3S1;g00;PS1<!sC7=O2S1>O2S1?O2S1@O2S1AQ!uq33st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!vU'=H!vs8C!sD%?<S1Dg00?ZS1Eg00ABS1Fg00A\S1GQ1EO1g00B>S1HQ1DQ!sI$BRS1IQ!s\$BfS1Jg00C?S1KQ1EO4S1Lg00C]S1M!sW$JQ!s?+Nf1g00D6S1O!tT%1O6g00E_S1PQ1Ef0O2S1QO3S1R!tj%FAS1Sg00F]S1Tg00G;S1Uf1O1O2S1V!um$Fg00HaS1Wg00I?S1XQ!sH%g00I_S1Yg00J=S1ZQ!s%Cg00JbS1[O1O1S1\O1S1]O1S1^O1S1_O1S1`!sA%aO1!s$%S1bO1S1cO2Q1TO3S1d!u+%KGS1eQ!u#$KcS1f!u#%!t|$eg00MHS1g!tt,MeS1hQ!sL&1S1iO2g00OPS1j!wv$!uc%k!u`%Q5S1lg00QUS1mg00S@S1n!xL&O1!s{&Q1iO3g00U8S1oO3O2!s$%pB1000i201rpB1120i213rid!s3$1S1p!tp$DQ1E!s+'FQ!xp&Q!xk'Q1LQ1Nf3Q!x0-Q!x'%2O2O3S1q!s]>2!s]6!uT$r!t~%XS1s!se$Df5f3O3!v>$V1S1tQ1eQ!vS%5O1Q!vN%5!vN%uO2S1vg00VKS1wf3!w2%!sU'3!sU+3O!yN&xQ1w!sc$!v2+!s+/i222r2!v2$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S1y!xh%X:S1z!ui$WO2S1{g00XZS1|!v2'|!v2&{Q1|Q1Ig00Z@S1}g00[d!|;'Wg00\BS1~O4S20g00\[!|V-WQ1~g00]<O6S21Q1|O4S22Q1MQ1}Q20Q!s:+3!|z$]ZS24!w91|!|u$25!w9$_AS26!wg$E!|\%!x%:g00_[S27!uR%f3O!xp2QO3S28!{I%!{`%`8S29!sU,S2:O2S2;!sI'gQ2:Q!|I%!wd$0!x;$2<!|6&F!u`$X!sK,TO3!s?$s!{n%`US2=g00b<S2>f0!y?$cbS2?O3S2@O1S2A!t5$wf0O1!xy&0O1Q2:!{t'!{z'0120!|&,62a!|'%6i271a!s1$7S2BQ!x:$eIS2C!vC&2C!x:+2CQ1I!wF,2CO4S2D!wZ0!s:%E!wZ$foS2F!wZ02C!wZ%GO3Q!wU/!vp%2@!s+$!vY2YQ1^O1S2HO2Q!vU%!vR-!s<$1T!~Z/!u^182gh!uS$8i291b!s1$9S2IO2S2JO2S2KO2S2L!#9F%CQ2L!tL$pQ2K!s:&!s1%1Q1yQ2J!s:&!s1%1Q2BQ2I!s:%!s1&W!{>%hWS2MQ1z!s7%O2S2Ng00hnS2O!s9%f1f0O4Q!#5&,O3S2Pg00iNg00kBS2Q!vY&p,1xp,1Lf2f1p,2RFg00lmQ!sx$mKS2R!sN&g00o5Q!}M&EO2S2SQ2NQ2Sg00oQQ!zc&Ef0O3O1i2:2kr!vL$:g011B!{k+g011_!#:o0!{i-5O4S2TQ!u=+2f1O4S2Ug0126S2VQ2M!tC$UQ!tf+O3!s;-TO3g012PS2Wg012nS2XQ2NO1S2Y!v'/Q2Y!s['!t8'3f2O4f0O3i2;1l!u0$;f0!t5,g013N!#>>3f@O4O6O3O5!tS-!vx'O3eO7i2<2HI!sv$<i2=1n!s1$=!s+$9!tJ%Q2PQ!#7A&!wT'O2S2Zf2!#7%&!v#$2p,1x!#6l/!so$1129f0!{0$!#<w-b!~h%[!#<R%2\Q1YQ2[O1S2]Q2VQ1F!uv/Q2\Q2]O4S2^Q2^!vr,^g015KS2_!y#$15hS2`!s^0!tE3!#>Y@16HS2a!s4$!#>_$2bO1S2c!#>I&!s$7!t1K!s~%2a!t%+dO1S2e!t%>4S2fQ!uFY2a!#3>%g!t-=S2hQ1cO4S2iQ!vT\2aQ1]!t2=!t6%j!swR!s/'!vK-k!t2A!sK%lO4S2mg016mS2n!|h&oO3S2pO3S2q!}4$7Mg0192S2r!|~+g01:SS2s!s7/<3S2t!#4M/uO3S2v!sj$=SS2w!z?%O2O3O3!|/&2ZQ2\!#?~'!zr%!{}+f1Q!w8$g01=mS2x!{I'^Q2i!{8,iQ2vO3Q!sE,f!sE3_!s/$qQ!t_%yO3!|=-i!sS9p!sS&zO3Q!u/&i!u/%!u32h!u3,!y3$2S2{!u6+2Q2jQ2lQ!u10m!t=,m!u16!sE1y!sE0i!sE3z!uB0m!sE3!uB%o!uB$!u?,m!u?,!uA0j!uA,jQ2lO2S2|!uA'g01>Gp,3lenO1Q1e!s1%Q1h!s:'!sI$@?!#Hh%!#=%&!#3RM!s%?!{@%!s%5!sA>!s%0!{r<S2}!sA;!s$MQ!#KW-2~!uo$!s8'!uy~!uy%2aQ!u:gS30!xU&Al!#Ti'p,2m'p,2MRQ1W!#Ne&1D3S31f0O2Q1Sf0Q1gQ3!u]%\O1S3!#B6&,2AGf1Q2w!sa$!y=-!#Bn$p,1L!s=/3S33eS34Q3!ze$1Dg01EeS35!#<i&!s^%Dp,3ridQ!s>,3S36eS37Q36g01GOS38Q36!t3%g01H6S39!s[%O1Q39!s`-1S3:O3S3;g01HTS3<!#Hc$!t6%!sS%!sl$O!#Oc$Dg01I!s9&Q39f1!sI$f0O1O3!sZ%f1f0O3g01IV!s1$2O3i2>1ypB012>i2?1x!s1$?!u;'!tg,!vE%!s7,O2!tw,Q3:!sF':O2O<f0O4S3=Q!u/$J7S3>!sm+1eQ1T!sm0S3?Q3>!ul1@!sN':O2S3Ag01JZS3Bp,1x!#4p$3C!sH%!~[%S3D!sW&!sC%E!s4'X!sX-FO2S3G!#P>-S3Hg01KK!{h'!#:5$3I!s6$`O1S3JO2S3KQ1S!t[$IO2S3L!ti'J!yu$Q1Tg01L3Q3I!s9$S3M!#Ac&S3N!s/'O!s['!si$Pg01LPS3Qg01Ll!s`%f1O3pB0000i2@2Ha!wM$@S3RQ3PQ3Q!sf'M!#Bh/@S3S!{$$g01MPS3Tg01N6S3U!t:'O2Q3LeO1S3VQ3NQ1WQ2ng01NWS3WO1Q2XQ3WO1g01OCS3XQ1Wf!wW$Yg01OaS3Z!yr$g01P?S3[g01PcS3\!s;'QNS3]g01QmS3^Q3^g01RMS3_g01RmS3`Q!sQ&Q3]Q!sG$Q!sB$SQS3a!sB:T5S3b!{}%T`S3c!#@F2!#BN+!#3x,!s28!~I%d!#3I2!#By7S3fO2S3gg01UCS3hg01UjS3i!tL$[O2S3jO4g01VMS3kO7Q!u59Q!u0$Q3jg01VmS3lg01WTS3m!s<$gQ!uD%32O2O3O4Q3kO7O7S3ng01X7S3oQ3^O1Q!vU9!tAB!vF%TO2S3pQ3hQ3j!t/&S3q!t|CQ!tw$XY!so,3IO2g01Y<S3r!{n&sO3S3t!u+-uO8g01YZ!t%,_O2S3vg01Z<f0f2!~n$lQ1o!#5m%lg01Znf0!#J~$oO3dg01[Z!u/%f1O3O4S3wi2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!|;$!#5p$1Q1eQ3f!#8K0fQ!#8C&S3x!#X8'!{R%yQ1Sf1!|h$O2S3z!|m-Df0f;f:O2S3{i2E7__arith!tJ$Ei2F6__sat3!s6$Fi2G!s6%2!s6$G!s<'H!s<%4!s6$Hi2I5cstr0!s5$Ii2J4cstr!s4$Ji2K8heq_rid!sF%Ki2L7!s8&!s7$Li2M5heq_L!s5$MQ3zeQ!#:1$37Q36Q3=Q3;Q!#6n,3?Q3@Q3AQ3CQ3Hg01\9S3|!#5m,}!#Z7$!v[$c!#d;$3~O1S40!#;M'xQ1gg01\ZS41!#Fj$]7S42!sk,43O2Q3FO2O3!#5H%44g01]TS45!sL-6!#6G%!s4%7Q11Q3GQ1SQ3F!s:$O2S48!sg'9g01^;S4:!sg-;!sg$!tt$2S4<!x8$!s7$3F!#DG$3F!sB$!#7$'4=g01^bS4>!sl-?Q3~!uh&43!uh$!sT'@g01_HS4A!sT-B!sT,3Fp,1x!sU,Cg01_nS4Dg01`JS4E!s]-FeS4GQ4Ff4Q2wQ3TQ!#7;$!u]%Q47eS4HO1S4IQ48Q!#N_%WQ2`Q3Wg01b5S4Jg01baS4K!#5f$cJS4L!s1%d3S4MQ!s%-g01dRS4NO1O1S4OO1S4PO1S4QO1S4RO2S4SQ!sn$Q!si$Q4PO2S4T!s4'NO2S4UO3O3g01e1S4VO2!tY%Q4J!s_1QO2S4W!s:'!sh+MQ!tK$2S4XO3O3Q!sh%nQ3WO1O3O3S4Y!#9c,e]S4!~X$!#9i$!xf$[f1!s5&3O2S4\O4S4]Q!#9x%Q3[!#4r8nQ!#66'[!#9I9f;S4^!#6RU!#7]$!#8R$!#>Z%2S4_!s9&!#Q|&2S4`O3S4aQ3h!#6=%2jO2S4b!#6'%!t4G4b!sa'lO2O3Q3hQ4_!#6k+4c!u\B!t2BpQ3l!sw,S4d!su+!v7Xj!su0!sSA!v6&!#:,&O7O8S4eO8S4fO8Q3vQ3w!#89$!#8,$!#7|$!#7t$i2N4__x!#d,$Ni2O4__x3!s4$!#Wx'WQ3x!#]]'f2!yQ%g!#P5'2|f2!|}$1SQ1T!sD%h!sV$Sf3f4!#^#'4f5O2S4if3!#3A-j!s/'k!#8a-!s+$N!s+$Of0p,1Lp,1xf?f>fBp,2X0O6S4l!#8q&P2H!#7p$!#_T$Sf=!#F/$!tl$Zf=!#5J$mei2Q2H!#8q$Qi2R2H!#9K$Ri2S2H!#9G$Si2T2H1!s2$T!sz%i2U1H!s1$U!s+$!s2%I!s+$J!s+$K!s+$!#8{&!tQ%1!tQ01!tQ%neO!vz%@!s+$7g01f_S4o!#Mz'Q31Q32O4eQ!#M~,hSS4p!#<Y/4p!#C622aQ1_!#BL/4q!#N?0!#:^MQ3KQ3OQ3RQ3SQ!#FR,Q!#FM-Q3Y!#3?C!#BD\!uT4!#Ej-!#E6&S4r!#E914sO2S4t!{u0!|wG!#3$%t!tM&!vZ$!#Dm,4u!~z,u!|aC!x%+Q4s!w|1sQ!w['S4vQ!#A;0Q3{!sk$E!s+$F!s+$G!s2-!z4C!#@1QQ3}Q44Q46Q49Q4;Q4=Q4?Q4@Q4BQ4CQ4GQ4FQ!#;}1!#9T+Q!#9'D!vQ-!#44D!#4+$!#3|24vQ!~t=Q!~]'!s+$PQ4me!s0$Q!s+$R!s+$S!s+$!}}&!s+$!}xI!}^4Q!}Y/4pQ4q!}Y2jDS4w!x[1w!{'$]O1S4x!}@~!}@~!}@4!#Of-!#Ox1!#jL?4yO2S4z!}L[z!}L'xO2S4{!}O0|!}OYy!wr1yQ!wj'S4}!}O~!}O~!}OM|!#@vB!#@>V!#By/hO2S4~!#ByN~!z+'cO2S50!#B|3!#3R+eO8S51!#3WY}!#@U%4g!#kv'2{!#@L%!#?p&!#?mIC!#?m%!y2-!#43~!#433wQ4x!#431l8S52!{?052Q!#4'~!#4'~!#4'3!#4$'!#>3353O2S54!#3eY54Q!#3Z055!#3ZW53!wA13!#3Z+56!#3Z~!#3Z~!#3ZI!vQ-!#>'Z56!#>'~!#>'[!|P%4eQ1}Q!$9\4!s:$22Q23f1Q!$8U-25O3!}Q/mnS57!$,-$!zk$8f0O2S59!yE,8!#W[%O2g01oR!$,f44f3f]f2O7Q!$9FGQ!$9A'5!$9A65:!sd'WQ!th'5O2!$7o-9!sf,S5;O2O3S5<!#`e'Q5;O2S5=!s7'gQ5;!u9$Q!$9Y3!s?'!$9Y&2A!#\A&T!t;&O2S5>!sZ0!tS&!s^-e!tj/!t1$!#vk,5?!|y'@!s/%O!$79,!vOS6!vO8A!vO56!vO96O3S5B!vO%C!vO-BO2S5D!vO-B!vO;B!uo-!uH5!u:%g021HQ3r!$+s%S5EO1S5F!zu$g021kS5G!$Bq$p,1mQ!s3'O3S5Hf0!v+M8!v+8I!v+58!v+98O3S5J!v+%K!v+-JO2S5L!v+-J!v+;J!v+:!u7J9!u73rO3S5M!u759!u7+1!u7/9O3S5N!u7%O!u7-NO2S5P!u7-N!tv&i!u73N!{f1!#g0$2=Q2>!t8%?O3S5Q!$%c%!$N3$dQ1k!u`,!ud%FQ!xM&Q5Gf7!xH/7!xH'Rf0!v1G;O!$J~63O2S5SO3S5T!v;5<!v;+4!v;/<O3S5U!v;%V!v;-UO2S5W!v;-U!uz&hQ1ff4!zp%X!vG3U!vG=4!vG+Y!vG&!#3F&4!~`%Z!sq0!tv&!su+S5[!#3I+4O1Q!tK%!#3I-\!w63!uy3=!uy+5!uy/=O3S5]!uy%^!uy-]O2S5_!uy-]!t]&u!um3]!um=5!um+`!um25!u+%a!um35!um1b!tL$v!ua1c!yo>;!yo/;!yo'd!yo&!v+,?!v++7!v+/?O3!v%%e!v%,!sC+@O3S5fO2S5g!v6-f!y1/8!y1%h!vB3f!vB=8!vB+i!vB28!ue%j!vB38!vB1k!y1,8O1Q!tK%!vN/l!y/4!uN1AO3S5mO2S5n!uN-m!uN/9!uN%o!uN3m!uN=9!uN+p!uN29!te%q!uN39!uN1r!uN,9O1Q!tK%!uN/s!xt<?!xt/?!xt'tf0!uq3CO3!v1,g!s>,DO3S5u!ux/<!ux%v!ux3u!ux=<!ux&!uu2<!u4%w!uu3<!#>p8<O1Q!tE%!ur/x!x@5!u5-EO3S5y!u5/=!u5%z!u53y!u5==!u59=!tO%{!u53=!u59=O1Q!tE%!u5/|!x#:C!x#/C!x#'}!x#&!uX-GO3S5~!uX/!xU%!$Uu1!sU'HO3S60!ub=@!ub9@!t|$61!ub3@!ub9!s=$!t[$@!w5$62!un263!w{0!tu4IO3S64!tu=A!tu9A!t'%5!tu3A!tu9A!tu+A!tu%6!tu37!wc8G!wc/G!wc&68!#6Z'!u@/KO3S69!u@=D!u@9D!tN%:!u@3D!u@9D!u@+D!u@%;!u@3<!w5-!tM-E!tM9E!s[%=!tM3E!tM9E!tM+E!z;'!tJ/>!vb6K!vb/K!vb'?f0!tm0G!tm9H!s~%@!tm3H!tm9H!tm+H!tm7A!v7+!t-'I!s?%B!t-3I!t-9I!t-+I!t-7C!us4O!us/O!us'Df0!tQ,K!sb%E!tQ3L!tQ9L!tQ+L!tQ7FO2!so3M!so9M!so+M!so5!u=2S!u=/!s3$O3!{k/1UfO!t49P!t4+P!t45g023I!#S@4YfXfQp+01CfWfMO9!st$wfQO!$c>&Q!#@O-Y!$`b$g025@S6G!#G[+ZO3fRfNO!$LX,1wfRO!$j+/R!tn+R!tn%p!$Z8&,2AGfX!#ZUJB!t_,`O3Q1cfLO3S6HQ!$Al,!sI,a!sI$O!#|E+6IQ3BQ1UfY!ve&S6J!s^'!s;$O2!sp01Uf[!sP&!$ky0S6K!#aC:p-0!wu$!s%4!$-R8!$/n'RO1S6LO1S6MO1S6NO2S6O!sR06LO2S6P!s:%g027VS6Q!s1%8?!s-&`!$+H&6RQ4SO3!sg'WQ4UO3S6S!$QL%!$04=MQ6NO1S6TO2S6U!tP1MO2S6V!s:'S!$0Y,!sh/OO2S6!t@%O3S6X!tB0!$0f,6!#_3,Z!s`$!s+-!$0^$5O2S6Zf7g029>S6[Q1WO1O4f2!sL07O2S6\f3Q!sG+O4f1!su66O2S6]f7!sO,f7!sA&4O2S6^O4O4S6_!#f:C!$14K]O2S6`!$1/&!z1$aO3S6bQ3h!s<'dO2S6c!$/I&6d!$0@e6`!su+e!sua!uC-3!tw$fQ!#nH&6a!t3+g!u&dhQ6f!su+h!sua!vu%kO2S6ig029\S6j!u@&6`Q6fO3S6k!t;+l!t;D!#kpU6i!$FJ06m!#kBL6i!w%$!#kB+6n!tqYg02:CS6o!sB7f9O6!u9Bc!#tk+30O2S6p!uD+q!#t',!#v-:d!#mG/S6rO8S6sO8!s$,!#j0Li2V4__x4!s4$Vi2W4__x5!s4$Wi2X4__x6!s4$Xi2Y4__x7!s4$Yi2Z4__p!$H3$Z!#7B;1e!$6I$!~~$tf2O2S6u!$6x%5O2S6v!sI&7Q1cO2!#`c$eQ1Tf8O2S6w!#=:$f7Q1gf8f9O2S6xO3S6yQ11Q1ef8!sl%zQ1Sf5!sK$!#9u%{O!t:$|Q11f=!sP$!w1$O!$8E&!t,$}Q11Q6wQ1Sf8!$Ib%!#:'0~!#wJ1!s+;!#mV1!s+$V!s+$W!s+$X!s+$Y!s+$Zf0Q2~!#=L%_O!#a2/gO3S70Q1Uf_O1!#XI'g!#?]-p,1xfdf>fCfOfSfWfcfh!#xj$@!xR$!#rB;i2[!$K;$5!s6$[i2\!s6%!#yJ$\!#nvA!#?/H6HQ6IQ6JQ!#=^+!#rjE3|Q1Ufa!#Ba&!$K'&Q1Ufb!#Al$41Q1cQ42!s9+!$GX$!#?1$!s7,!$HT&Q45!s?/Q!$Ju$!#?e-c!#@7&71!y&%7!#?u0Q4:!sM/Q!$Jv-!sh%d!sh+!tX$eQ72Q!$K,-Q4>!sM/!$J},!u<$e!#EG-!sX'A!s@0!sX+!t?%f!sX+!s2$!s\,DQ4E!sG/S73eQ73Q3|!yp,o!#C9%!v{,!sA+pO3S74!w+074!w$-!s3+!v|/!s;&!vx3!s{+qO3S75!t]&6!w%&6!w%4!sI&!v}3!sm+rO3S7!~z%S7!~{&78!w-4!sI&!w&0!sj+sO3S79!w37!s<'!w//!s]+tO3S7!%-+%7:!w42!s?&S7;eQ7;Q4I!u|9u!w<&S7<!uy&<!uy&f;Q4HO1S7=!zX3n!x4+>!sZ&>!sZ'B!sZ$!#{~/1!#G2K6TO1S7?O1O2S7@!sG&!#G0'!#ES/X!$ps'4VO2S7A!s~&!s/+!t/,W!#F%3X!#G8$7B!#G62!sd5!tU+!tv%7?O2S7C!t`'Q!s+$RQ6V!#H='6P!#F{%!tk-D!t,'!s/8!#G<+!s$/!#GE=6Zf8Q!#G646\!s=/S7E!#G/36]f8!#Fq%8O2S7FO4f3Q!#Fx$!$5;C!$4q\!#Bq$eO2S7G!$,cG!#GH$!$O`+7H!#?YD!sw@7GQ3hQ!#C~'!srC!#G^D!#FsD!#E1D!#C`D!$SG,51!#As-!#AuN!#Am$!#Ae$!#A]$!#AU&]4__x8!s4$]Q!}e;!$Q\'1f2O2S7If7!#5:$6t!$NB%7J!#@K$1gf5f6O2S7K!#@R'6!sR&{f9O2Q6yQ6|!sx,7!zD%L!$RV-7!#7y$!sI$6x!$9J-8!#AQ,9!sJ&Sf9f:O!$Rm&:f;O2f9!#AZ2!s+P!#A]N]f0Q1wfqO!#X/&q!#Aa0yO3Q1U!sF$!#A^&yO2!$;:'vfNfOfUfafifuf|f}!#AZ$A!#AZ,Si2^2H8!s2$^i2_3H1!$Ss$_!uu&r!$Rr/rO2O2ei2`3H1!s[%`i2a3H17!s3$ai2b3H1!#B'$bi2c3H1!#BH$c!s{%i2d3H1!$Tq$di2e3H1!$Tr$ei2f3H1!$Ts$fi2g3H1!$Uv$gi2h2H9!s2$h!tv'i2H!t@%ii2j2H!t?%ji2k2H!t>%k!s+$!$3r:!$3f$[!s+$!#CzAO!t{%!$4L%i2l3RB!{j%li2m4RBAL!s4$m!$y+$n20010!s#$12!s/&!sF$Ui2n3RB!s3%n!sSEo2NK!s2$o!sREp3Sa!tT%p!sS+1!sS;q3Sa!#Kx$q!sSEr3Sa!s3%r!sSEs2C!$wC$s!sREt3Hr!sS%t!sSEu2!sR&u!sR712?000i2v1!$9W$vi2w3H!u,&wi2x2!s2&x!$8t0!|?&2O2S7MQ1cO4e!sM$!$9I$!#OW$7Q1}Q!%F\4!s:$2DQ2Ef1Q!%F5-2GO!$9:&!$8w1YQ3dO1S7NO2O!#cq$:g!$9#J!$8G$!$7o$!%Fv$!$7j1!%Fn,!#u}-;!%Fq+!s[$>Q5?O2S7OO!#w,'!$6p9!$68$!$5`$!t@&!$5[0!t@:B!t@-!t57Q!$4v,!$4>$!$3f$!t2&!$3a0!t2:J!t2<!sj$M!s+$O!s+$Q!s+$!$2N0!sc%!$2N5!vJ01V!$2'1Q5Rf0Q!$0t$!$0D$5Y!s+$!$0?0!sk$!$036!wP1ZQ!$-y0!s;$^!s+$`!s+$!$-B0!sc%!$-B5!s|1aQ!$,<-Q5df0Q!$+B$5i!s+$!$+00!tz%!$'|5!s|1jQ!$&j-!s9$p!s+$!$&V0!st%!$&J5!st1qQ!$%8+Q!$$k$!#sF&;!#sF%!s}'TQ5!ui'!t3%u!t3&!$$]5!t31wQ!$#Q+!st-y!st0y!st&!$#D5!st1{Q!#~8&Q!#}k'TQ5~!st/60!s[%62!st2!s?'!st'61Q!#|>&!sd-4!sd&6!sd34!sd25Q!#{,$Q!#z`$!sd%9!sK&hQ1f!$#f$S7P!sp2!#>r'LO3!sz2:Q!#yg$!sV9M!sV4=Q6>O2Q!#xN$!sV4O!sV4@Q6A!t+%6BQ6CQ6Df0Q6EQ6Fg02<^S7QfMf!sH$!ss%w!#u-$UfMO1O3Q!#rn-VO3fNfJO!#rn0N!#rn0N!#Ae'N!#rn6T!#rnU\!uK$fDO3S7R!xo&!u[%!#RM3]!uv&!#rv'7S!#r+S!#nz,!#mED!#lAD!#klg6f!$[q&H!$w1&!#ki+7T!tRDh!#L>d!#jI9!#itQ!u<%7N!$mE07U!tL+!#gmZ!s+$!#Lv5!s+$!#gE<6uQ!#g$,2H!#g$$S7VQ6wQ!#fc$!#fZ/!#?%&S7WQ!#es~!#es$Z!#K80bO3Q1UfZ!#K8,bO!#ep2_f=f>fFfJfRf^fc!#epG!s+$!#H`$!#eVb7RQ!}&,!#ePH!uV+d!#4l'!%1q&2HQ1TO3S7XO!#5u&!sT+eO3S7Y!#al%2HQ42Q7Y!~\&Q1X!s3,!#al/!s;%!$+l%2HO2S7Z!#8Z&!#3R0fO3S7[!sJ&\!sZ%7\!#3e/Q4:Q!sI&Q1S!t|&!#7q$!s4%XQ7!#9y$S7]!#4_$7]Q!#ar3!#:D%7X!uY&!#ar-hO3S7^!#7{+!s]'AQ!s<'!s]+!u3/iO3S7_!sG&_!#ar2!s?%S7`eQ7`!%2%1!v_&7ZeO1!v79j!wm&S7a!v4&a!s\+=!#aRM!#_O+O!#_D,!#`d'XO3S7b!#_P/c!#_>&c!sr=U!#b-2!#`U+P!$%l+S!#aZ%d!#`Z1e!t0'e!#`H2!#`@B7FO4f2Q!#_~:!#`_+!#_y~!#_y-1ZQ2!%KP$7!#|m&Q!#_QdfQ6j!$#j+!srC!#:9~!#:9+!#95,!#_/0!#95i!#^}<7J!}2%f8f5O3Q!#9,'7!#_@&7L!#]{-!#Dl%!$pd$S!#yF$!#9s%9f:!#9r$!#]tW!#]nUe!#C/'e!#9\0m!#9\$e!#9\,m!#]n,jfFfGfQfUf]fifq!#9V4!#[2$^!uZ&g!#]Y/gO2O2!#V$$!s+%!%G9$g!s+$!#\O%!s+$i!s+$j!s+$!#\=L!#\7I!xC$!%nW$!#[SEy3SbA!s3$y!sSEz3Sb!#[#$z!sSE{3Sb!s3%{!#Y~D|2Kb!s2$|!sRE}2C!sR%}!sRE~3Hr!sS%~!sSD302!sR%30!#[S<!w&$v!sX$w!s+$!#[A07MQ7NO4ei312H!ss%!vO%!#hy$!zD%EQ1RQ5Q!|t$!#9y$Uf3O!tA$!#Zw%!%fe$Ef5f4!%~:$1Q!$]h$5[!#:T,!$^x$!#S>$\!}a$lQ1mQ!&,w1!$]u%3Q!&,r-!sZ$a!s+$b!sx05!sx+c!sx<5O1Q1u!sx0!#Yt%!$EL&7!sl+k!t+08!s>+l!t+<!$Yj%!t+011Q5r!sp09!sp+s!sp<!$X4%!sp,Q!$d@'WQ!#x\$;O!#~e,!t/0<!t/+x!t/<!$VI%!t/-!sh/=!sh+|!sh<!$T|%!sh'!#YO$!sh+?!sh'63!sh<@O1Q62!sh,11Q67!sT<AO1Q66!sT&Q!$Z`'gQ1UfCO1Q!#U3$!$Hx0!so8DO1Q6;!so'7QfEf!$Kf%1WQ1w!$O1$!$Og$3Q6GfGfFfE!#Sc1F!#Sc0F!#7Z'F!#Sc6D!%$;`!#M;5!#BD16PQ6X!$DR:SQ6S!$CR5!#An@5!#{00\!#As,!s?&f5!#AfI!#SMFiQ6`O3S7gQ3hQ!$B7'!#TO`!$B4$i!srK!#SM^7g!#S:,h!t9[!$>387O6Q6qO7S7i!#T;+r!#B$e!#T'7eQ1g!%Ks$S7j!%^{$SQ1T!%L+$1Q1ef5!s<&f2Q7KO2O2S7kQ11f8!sC$!$;R&6v!#3W'!$|}$Sf5!$;O5!#AkW!#T9/QO!~5&QO1!#Sx1Nf=fIfMfS!#AB$;!v8$!%-$[!%,|~!~8>VQ7b!#Lt'l!#Lt&l!sN6!~i+!#MS$!sY&m!sY'm!#MOP6!~_0!s2,!#MY36!#MY~!#MY3!$K8'!#L}Ag!%;~:!#3QV6!#Ms$!#3QJ!~`-!#Le&!#L_^Q!y;5!#L2%I!|i%eQ7j!$+C$!#Lc%6f4O3Q7k!%={&i!#LZ-4!}V+t!}L$!$+[&1gf6f7O2f5!}[hX!#L<$U!#;`'U!}_'U!}U$!#K{$Rf>f?fQfZ!}Y5S!to&P!#Ko/PO!#Ko'!#KKL!$$VJ323_H1pB0132i332!$$b$33!#JPC343_H!s3$34!sSE52_H!sR$5!sRE62!$%T$36!#I{>212!$MT$!#IO61Uf2!wL+2O1O1O4ei372Hk!t$$7i382Hq!s2$!#Ib$0i391!s7%9O;Q!&YG7!&VS$7nf0Q7!#uJ$!#E[$4!sR=o!sG$!&Y#12m'O3S7!&Ox$8!sc=!$xq$!&Xw1!sc&rQ!&Xs2!s?&sO2S7tO2S7uO2S7vO2S7w!&Dp%3Q7wQ11Q7oQ7v!s:%!s1&1Q7pQ7u!s:&!s1%1Q7qQ7t!s:&!s1%1Q7rQ7s!s:&!s1%{!#dR&D!#qV+0O3S7x!#8{%3O1g02>S!x=%!w;,39!sc$D!sf+f0!sX,!w\%S7yQ7xO!#eG&57!&[#$f1O2!#Uh'1!#e,+pB1139g02@aS7zQ!&^-23st'O!wz8!&[|-7{!v-&!we6!sN0|!wf2!sC,3S7}!wg/!s@0~O2S80O2S81O2S8!$+3$A<Q7zQ7{Q82g02CP!xC&3st'Q7yp,2PTf0Q2wg02EZg02G@!uE&1O2!t$$f>O8!si$pQ81f:!s1$|Q80!%@KI!sr&!%@L$g02Hc!tP7!&0e$!&NL+g02JmO4g02LS!t^32f1f0f9!s-%O3O;!x@$!$/{07|e!tw$}Q7~!$00I!tw,G!tw$N:!tw8!tR/5!tR+:p!#U:47}e!#U>&!&YQ;1Q1O!tI-1QO3Q5Qg02PEf3f2f1!#MB%!zf%Df3!{-'S8!#Or$Ef2p,2r0!%&O'sQ83O1Q1q!#:b$!sb-4!sb,4!sb&3!sb44!{y&!t}9!&MR-6Q5SO3!yz$RYS85!zR5f5f4O5f0!tQ,5!tQ,!&5[$Ef4!tQ1!sM$6!sM,!#Qz$Ef5!sM&Q!t787f6O5S8!${z&Df8!sh,9Q2W!&7A+1D!uU>0!wT2PQ1Ef9O2O!w2':!tT@2f;O5!#36,!#4:'!t?;!tb'!tC-S8:!tF&8O2S8;!tI+9!tI'2WQ1E!s3$!yq28:!yV'!tm8!t;%f2!tq$137!tq,20!sm3P!t1'!ur'2=Q2>!s8%!$/i%7zg02TPS8<g02V1g02VjQ!&HR,Q!&HM,Q!&HH-4S8=!t_&!&Q2%4!#Bh&1Q!&'Y%!&QI$O2S8>Q1Fg02XUS8?g02Z>S8@g02[gS8A!uS'!xX$2S8Bf!#5I$]QS8Cf!${M$8DQ11g02_:S8EQ!tH&!&RW%f3O2S8FQ2`Q5Eg02`^S8Gf2O1Q2nQ5EO1S8HO3S8IO4Q!#N?'!#No'1YQ1aO1S8J!tx%K!$&n'8L!s/%i3:1v!w,$:i3;1o!s1$;Q7zQ3!$:J&2ZQ3MO2S8M!uw&!t3%0O2S8NQ1S!%[f$!t/%O!#:m%5Fg02bJ!uC+5G!uF'1O2S8PO1S8QO3Q3o!u;&RO3O1S8S!td'<1i!tY$<S8TO2!#NLNp,2ZFf6O1!t|+!tF$!#c8'2Z!#G`&!$}n,1!#F'$PQ5EQ8GQ1TO!tv$U!#<J-27S8VQ!%[OX!#W_D!$nF+8W!#K7+q!%Y}GS!wV&Q3y!#H~-!w_$x!#H8$!$J?$Ei3=2ZFpB213=!s8$G!#GW@Q7zQ8MQ8T!#]ha!wZ$9O1Q8V!#W+/!#R4'6X!#]G1!#Qd2[!#Q@+!$y=1!%_lY!#Yu95!$q&B!$Xv%bO2S8XQ3hQ!$q&'!#]Wb!$wn$jQ4_O3S8YQ3hQ8X!#Q:I!yK/!t3?!s}%!&;r+!#QdV!#\711f3Q1ef2!$o}'eQ7If3O!#\9&!s:'j!&DM0!#PkB!#[<&!#[%,!#PR$`p,2X!%hT%!$Qv$E!{7-!#[0T1WQ8OQ2WQ5FQ8UQ5F!#4r'Q1GQ5EQ5Ff0!~z%!#5K$Z!%W'$cG!#5=$dFQ8=g02eJS8[Q3s!#5C,2O2!#g_$Y!%'{$3Q1l!s[%f4!&mq$2g6g02h=!s4&i<g02iZQ!so+8!#hH$39g02j7!&o2$!s{&8Rn!#PU&20000Q8Ri3>3segn10!#rb%21113>00!s8/012901Q!#6q$pB013;!ue&8U!s<$S8\g02k5S8]!v2-GQ5Ep-0f0Q3Qg02kQS8^!s}$3;!s}%!#Q~+vQ4DQ8Rf0O6Q8^g02knQ8^f!#44&P!sK$UQ1sQ8\O1e!#7+$8QO1!#3-$2Q8P!#8@T8O1Q!#7F$!#3a%!#7L1!&7UE`!#7cX!$d2-8!#]lB_Q3lQ4`!#395!tLWjQ3hQ8Y!#^bG8Y!$=X+3jQ4`!$=P,!~bOS8`!~\/!#AF&f2O2S8a!#GJ%ef1Q7I!~b%7I!$bw$!#uy%!~T;S8b!#?1$f9!|K$8O4!~<4!#:MAO3O6Q8Sei3?2Hi!{B$?!s+$<O4!#CI'8>Q8DQ8]g02lMS8cQ8BQ8cQ1FQ8?Q8@f0f4O2Q8Cf3O1O3i3@1s!sj$@f0Q8A!#N/&!#CV%dg02n5S8e!zZ'O6!sp+Q8df3!sq%2!~[$8]Q1GQ8c!#H3'8cQ1IQ1!&rX&8cO4Q!'-Z-8cO!#M$%g030E!#LE+!sm+!t9&g031mS8fQ8cQ8cg032HS8g!sJ$g032dS8hf0O5f5!t]%4!$xC$013;f0Q3o!sO$p,3FRs!u60!sv&Q!sq&Q8h!sS'O5!vD0Q8]!sZ'h!t3%?!sm%f0Q8Cf5!vh%A1c!tC$A!s<$Q1T!tl$4K!sF$!tF+!s?%!tu+!s=2!s|%!sE$7!sE%1Q!#G\49!#un$5EQ8G!~x%H!{T$!%'+,!#G:$!zM'!#NT$!tM15!tM68Cf6O1O3g036I!u\$W!sE$?Q1Wf!sl$Ti3B4hintn0113A!#6q%3:1013B!#5u%!st-7O1f0!us%1WQ1Tf7!#Me%!s3$8!%DM-Tf9!y[&WQ1T!}4&!ur5<O2S8i!uu,0!uu0!#I%%!uu+i3C1z!w\$C!t%1!um30!w4==!w4-!sV&HO3S8j!#K[,!$B0%SQ1T!tJ&S8kO2i3D2HcpB113D!tT$:!tH4!#H\$3Q7z!tI/8iQ!t-$8kQ7z!t1&8!$]#&eQ1gQ8ig036fS8lg037F!tm$jO2S8mO1S8nO2!#LE%og037fS8pg038ES8qf0Q8mO2S8r!#;^$g038]S8s!#L<0!us'>O2S8tQ8lf!#=1&3g03:<S8u!tA%f1O3S8v!#`5/<S8w!#LEVC!#Gi1!#rt2WQ7B!#~:3!#Gq6!#Gf'!#;[Y8!#Gg;4O6!#F,l!#<M$!#;#'!#F'O!#E}-1Q3y!#z|,!$'S&TQ4g!#Ei3!#:50Zf0Q1SfD!#RB$!s-$x!&Gq&5!#:>R!{&$oQ8w!xh/g03:Z!zr'tQ8l!&Qf'1S8xO2S8y!zh$!sI,!#D}&2S8z!sA%3<!u`'eQ1Wf!#Be$?!s4%Q1Wg03;EQ1e!#hS$!#h-%>!sK&8yQ8zg03;c!sj'!s%/g!sv0!s19g!zL'w!t:%<!'0e'3<l!#>:$0O2O4O2i3E1m!~F$E!sc$=!uh$t!&kd%8tO2Q8x!uV'g03=PS8{Q8p!t_,8lQ8l!tW:8p!so'l!%|K$!s>&!vn&!s~'!&pa&!vd,|O<OBQ3MQ3M!&m?&MO2O<!#RHZF!}]'!$&Q2!$0z2W!$1>-!}f;!$0T/2Q6^!#},-\f4!#Rk|6!#RkB!#FM$!#Q\'!#{rEi!#S&h8X!$^|%c!#S#q!t0%8Y!&6G,!y;&}!t@%!#SB1!#~&YZi3F4__p!#rp$F!yA611f4Q!#Gv%f6Q1ef4!#Sh,1gf2f4!#}T$Q4h!~z&4i!u#,!#St<!#Sz<!#}g$ZpB113F!#T-%eQ1TfGO!$]50LfGp,1xfEfm!#T<,:!#5f3!#T<G!#I^%!#5z&8oeQ8pQ8r!s+&!#QR%!#<m9@O2S8~!#<m/Q!#<[%13?f1Q8qQ4N!#=g$90Q2!#5+%!sb$?O2S9!#a^$!#UE/!#aM'0O1O1Q8Zg03>5S92Q8=!s='2!#SY30Q!#af$013C!#VM0!#VJ28ZQ!sr'Q8~!ssC;Q2w!ss%!#sd%Q5GQ91O1!#S6&@Q9!&@,78Q9!$F#&8nO2S93Q3<!#6K%8qQ8lQ1Sg03?`S94Q4NQ1T!#5p&TO2Q8mQ8n!#6N&nO2O<f3O4Q93!#5e0g03@BS95Q8mO!#Cq&!#B;$!#@J2H!#TO$8`Q!#OO'I!wM$G!#OO6i3G5cstr1!s;$!#<F/i3H3Hi0!s?$!ye%!#Ok41gQ91!u?$g03@g!vN%6!yb;91Q8l!&gJ%O1O3S96!wF$e!sW&96Q!#CT&Q4NO3O3e!wa$?!za$qQ4M!#H4$m!#CZ88!sJ&4O1!&hZ+!w`$gQ8l!&'6$!}m+!#3x+97!wv5Q94!sp'!{-$f0!sW,!#;4$S98!s{&O1Q!#<'$!#<-'4M!#<-%98g03AHf4!tN'!#;~'4!uz$<!#;z38|!xo'7Q95!$M/$!x[%l!$M`%!#F9AJ!#F9-!#Z;3!#;05!s<'3Y!#F--O4!#F<O!#E3D!$q6'!#:7e6aQ!#8u$lQ8}!s}3!#<R93O6!#9<I!#FO&8N!yR%f!yM8f3!#879Z!#PX$!#6J=KO2!#EU$!&-}%!#6L%!{`+!s>%3O3Q8lf;O1f5f6!#ZC:3!#G13!}b7p!#ZA,f0O1n0112=0102011112=f0!#c&%!#Zf-!#MMY!z44!y]&!y[,!#a7[3p!#_iG!#rI%c!x4$JO2!#Am,!xl9Q8kf0!w#9!#^D=4!vJ$Df:f1f5O7f:f!&Sv&T!y_$P!vt%!#ea+!w+'2Un2002!#W]$010101!#Zh16!#U\<8!#Yj-7!#Vs/!#?'$7O2Q1Sf7!#Yq1!t{$A!#Yg&1f0Q2w!#UX$!t<$2!ty&U!uw$D!s+1013Di3I2Ho!s2$I!s+$!$-g$;!#X>%<Q!#}b,!';7-!#}i4!';l/O2Q!#{k&pB1!s|$113;O2e!s}1Q1U!$#[&1hQ1f!s3&O1S99!t2799!t&%D!vd4!sp,!#am$IO4Q!#}I+!tY9!$%|<!sq%5!#:G$7!s+$8f:f0f1f8O!$&2$U!s<&9f0f7O!$>P$U!$?JBf!u`$!$0X$6O!$0X>5!&Aa54O2!$1A-7!sg@6!sg65O2O3Q!$/m$sQ89!sg@9!sg08;O3g03Al!$>:0!$/C+:f9Q8ef:O1f<f:!v5&4!vK'i3J2NE!vQ$J!vC60!vC-!|o$!sD-21100!$Bg$!zx$;!w[/!sX$!{l%9Q7~eO4!s$'i3K5Hconc!s[$Ki3L3S!$EF%Li3M3GR!s3%M!$DFDN3A!sS&N!sSEO3GL!sS%O!sSEP3CX!sS%P!sSC!sL$!$FC?!$G}$Q3MR!#C~$Qi3R5ATOPR!s5$Ri3S2L!#9V$Si3T3RI3!s3$Ti3U3RI2!s3$Ui3V3RI!sh%Vi3W2RI!s2$Wi3X2WG!tU$Xi3Y2WA!s2$Y!ta'1!$jO;Z2DJ!sR$Z!sRE[2WR!sR$[!sRE\2RS!sR$\!v5+1!v5;]2S!$I~$]i3^2G!t2%^!whE_2A!sR%_!sRE`2GL!sR$`!sREa2CX!sR$a!sREb2WF!sR$b!xmCo").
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
  ltac2:(KReplay.run1z (kr_t_PM03 ()) [] "#/Agp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4p,2MRg0000S10p,4RCa1p,2rcp,2stp,1mO4g001aS11g002<S12!sM4O3S13Q!sG$43S14!sn:S15!sK%5hS16!sK11mO3S17!sF%7aS18!sk<9!sK%9XS1:!sK,!sF&3S1;g00;PS1<!sC7=O2S1>O2S1?O2S1@O2S1AQ!uq33st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!vU'=HS1C!vv8D!sG%?<S1Eg00?ZS1Fg00ABS1Gg00A\S1HQ1FO1g00B>S1IQ1EQ!sI$BRS1JQ!s\$BfS1Kg00C?S1LQ1FO4S1Mg00C]S1N!sW$KQ!s?+Of1g00D6S1P!tT%1O6g00E_S1QQ1Ff0O2S1RO3S1S!tj%FAS1Tg00F]S1Ug00G;S1Vf1O1O2S1W!up$Gg00HaS1Xg00I?S1YQ!sH%g00I_S1Zg00J=S1[Q!s%Cg00JbS1\O1O1S1]O1S1^O1S1_O1S1`O1S1a!sA%bO1!s$%S1cO1S1dO2Q1UO3S1e!u+%KGS1fQ!u#$KcS1g!u#%!t|$fg00MHS1h!tt,MeS1iQ!sL&1S1jO2g00OPS1k!wv$!uc%l!u`%Q5S1mg00QUS1ng00S@S1o!xL&O1!s{&Q1jO3g00U8S1pO3O2!s$%S1qpB1000i201rpB1120i213rid!s3$1S1r!ts$EQ1F!s+'GQ!xs&Q!xn'Q1MQ1Of3Q!x3-Q!x-%!t3$sO3S1t!s`>2!s`6!uZ$uO3S1vg00UXS1w!sh$Ef5f3O3O1S1xg00V1S1yQ1fQ!v_%5O1Q!vZ%5!vZ%zO2S1{g00VKS1|f3!w>%!sU'3!sU+3!sU%}O2S1~Q1|!sf$2O2!v>%S20!s/%!vM'22r2!vA$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S21!xz%X:!ur$XO2S22g00XZS23!v;&2!t_$IQ22Q23Q1Jg00Z@S24g00[d!|J'Xg00\BS25O4S26g00\[!|e-XQ25g00]<O6S27Q23O4S28Q1NQ24Q26Q!s:+9!}1$]ZS2:!wB023!}+$2;O3S2<g00_AS2=!ws$F!|n%!x5:g00_[S2>!uU%f3O3S2?!xH1RO3S2!#4v$!{u&`8S2A!sX/BO2S2C!sI'hQ2BQ!|^%!wm$0!wm$2DO2S2E!t\'XQ1Y!sN,UO3S2!tx%w!|1%`US2Gg00b<S2Hf0!|r$cbS2IO3S2JO1S2K!t;$|f0O1!y0&0O1Q!tZ%L!|<'O2S2MO2pB012!v@$N!x|'62a!|L%6i271a!s1$7S2OQ!xO$eIS2P!xO'P!xO,PQ1J!w[-PO4S2Q!wo1!s:$R!wo$foS2S!wo1P!wo%TO3S2UQ!wj/!w&%2J!s+$!vk2ZQ1_O1S2VO2Q!vg%W!vd0!s?$!vd%X!um'Y!um/Z!um'82gh!ub$8i291b!s1$9S2[O2S2\O2S2]O2S2^!#9|%DQ2^!tX$rQ2]!s:&!s1%1Q21Q2\!s:%!s1&1Q2OQ2[!s:&!s1$22Q!~b'Q!y|+0O3S2_p,3ridO3O1g03Cgf1f0O2i2:2Hq!u-$:i2;1!s1%;!sn$E!sq+f0!sc,!sG%S2`Q2_O!yr&g01mnS2a!#=?$f1O2Q2a!wN$f1O2O3!~v+12;f:!sr%p,1rp,2HrO3!uh$TQ1UQ1Vp,1rO1O2S2b!zy0!s@'!{#/c!|3+Q1g!s_,d!x:,!s\,i!sI,1S2eO2S2fQ!#8z-2g!t;$mQ1nQ!#8k0!si&2eO3Q1pO3S2hO2S2iO2S2jO2S2k!#:E$2bQ2k!wS&!s1%1Q2cQ2j!s:&!s1%1Q2dQ2i!s:&!s1%1Q2gQ2h!s:&gQ2hg01@?!tk&!uE'ZQ!#<~E!s%Dg016HS2lQ!s%81[Q!sA;!sS6!#>4$2m!s,%n!s,%o!#>#&!#>/'2p!s93!s$U!wr1q!v/$!s8'!v9k!ue@!u:fS2rO2O2!#8^&S!|n,2!|n,S2sfLf3!s9'p,1rf1!|7$f0O7i2<2NE!}:$<!}l'=2r!}m%=!}s&!t-+2sQ!#>7-2!#=`'2!t_$2Q1|!|E'Q1fQ2fQ1|!sB$!#=k'!}p-=!}v%g02@aS2tQ!#K>23st'!~&&4!#I4<2u!sH$!#K412m'O3S2v!sB$8!sd>w!sH$!#K,+!sC,3S2xQ!#K&,!s@0yO2S2zO2S2{O2S2|O2Q2tQ!#IX2!u8-!#CMA1Q1P!sV&!#=J+}Q!#DY&!#DT$!#DM%2~!sx-!#DMG!s~,sO3S30!#DDC!sW,uO3S31Q!#Bi0!#Bc$!#B[$!#BU$!#BM%3!#4f$!#B#$!#B;528Q29f1Q2:!t2-2;O3S33Q!#@~GQ!#@l%!vI134Q!#>d-!tt-6!#>V%35!#>=&!#>Q52QQ2Rf1Q2S!te/TO3S36!te034Q!#=,-!t6-8!#<w%37O2S38O2S39O2fQQ2tQ2~Q39!u;&2}g03F6S3:f2f1f0!y5%2sQ1v!#Kb%!}y'3!}y-3;Q1tQ!#:t,!#Gz&!#:o/!#H$$!#:m&Q!#:j,!sU-fQ1~!#5R-!#:C:!ss%}!#:A%!#Bk&f0!to,5!to,!yg>6!#K,55O2O3S3<fUf7f6f0O3i2>1H!vu$>i2?2_!s2%?!#?:$n2001000010120!s#%pB2127!#4`$!#4Z/2tQ32Q38!|/030Q31Q1xQ3:f6f5f2!v=&!uA'6!w2/=Q3<!wR27!uaH7!ua66!ua%>!#66/7!#66'7O1O1S3?O2S3@!#Lp'!sP${Q1|!sF$!w=29!tz/A!t]>:!t]69!t]%BQ3:f9f8f6!v#%!sn@9!sn68O2O3!vC2:!vC-3B!ug0<!ug+<!ug%CO2S3DQ1|f:!#P'0:!sP+:!#9I'!s[$!u|2<!wXH=!u16<O2O3fZf@f?f>f=f5f0f:O7i2@3H2'!y\$@!z<80!z<3i2A3H1!sY%A!sY<1!zo4<i2B2H!#3L$Bi2C2H!#G'$C!s+$2i2D2q!sD%D!s+$4i2E2q!sJ%E!{G$5Q37!#6Q%33fH!#3Q'2N!#6DJ!#IA&4O3!#P<43E!#3C+!#P7'4O3S3FO2S3G!sD'hQ3F!#3w$2DO2S3H!#4?/!sB'1UO3S3IQ11Q!#OZ9!s}%J!#OZ+!#6a&!uDS5O3!#8l6K!uE65O3S3LO2S3M!uE-L!uE,!uB1L!#6W0!u?;!#Qn,!u<,!zx%!u:K6!wX8N!u966O3S3OO2S3P!u9-O!wX/Q!u<1O!wX/R!u??!s}$S!uB/!u5J7!u53uO3S3T!u567O3S3UO2S3V!u5-U!tq&jO2S3W!u51U!u5/X!sB$!~n$2GQ2Hf1O1Q2IO3S3YO1S3Z!uO&1!uO+1O1Q!t?%[!uM-!yyR9O3S3\!y|7]!uZ6!sT$^O2S3_!uZ-^!y|;^!y|I^!y|=!u7<!u&&!#5b03O2S3`O3S3a!u36:O3S3bO2S3c!u3-b!#[a-4!#7u$dO2S3e!uB1b!ws/f!ws34!ws+gO1S3h!u_&4!u_+4O1Q!tK%i!u`-,2PTQ11g03HKS3jQ2`g03J8g02G@S3k!uV'1O2S3lQ11Q!sJ'KhQ!sE2m!sE/MT!sE3n!sE/OD!sE3o!sE/Q4!sE3p!uf$X!sH+RfS3q!#Wg$0O2O2i2F2scpB112FS3r!uI%TLS3sp-0g03V6!sx/S3tg01LPS3uQ3uQ2`f1O1i2G1xi2H3offn0112G000300002012112H!yY$4!tw/W[S3vg03YAS3w!t]+S3x!#DM&!sO'ZmS3yQ!s>&!s;'\SS3z!s;&!u;%I1g!u:$IS3{Q!#Ip'2<!s2$`!|C,2O3S3|O1S3}!st+^8S3~!#m[%4!#I'7!#Hl&U!th$!s`,_^S41!s`'2!#HU6!|-1O2O2S4!#@w$!y'%!xj%!xQ%!x8%!ww$!wO$Q!wJ$Q3tQ!w4%!#?Y'1!#?Y+!w69S4!w3%!v%4!#_$'3|!#CC,45Q!un9S46!uq045Q!u]9S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?!#5=R>!#<874!#gm+!#3,+>O3S4AO2S4B!sD'hQ4A!~]$S4C!#5=4!sB&!~y%4DQ!#5@<4AO!#5@:3lQ4?!x;&4>!uUSB!uU9!#A-6BO3S4FO2S4!#A-,4!#@j$S4H!uU6!#A--4!#A->4F!uU=!uL$!zd%4=!uUSF!uU9J!uU6FO3S4KO2S4L!uU-K!#:@9!s?'!uR%M!uR?K!uR=!uI$!}2%4<!uRSJ!uR9!#AW6JO3S4OO2S4!#AW,4O!uR;O!#<lG4O!uO=!uF$!#3U$4;!uOSN!uO9Q!uO6NO3S4RO2S4S!uO-R!uO;R!uOIR!uO=!uF$!#5x$4:!uOSR!uO9!#DB6!s?$UO2S4!#DB,4U!uO;U!uOIU!uO=!uF$11Q44Q49!uOSV!uO9W!uO6VO3S4XO2S4Y!uO-X!uO;X!uOIX!uO<!uF%!#:+$48!uOSZO3S4Z!uR7[!uR6!sT$\O2S4]!uR-\!uR;\!uRI\!w{=!uI$11Q46Q47!uRS^O3S4^!uR7_!uR6!sT$`O2S4a!uR-`!uR;`!uRI`!w~=6Q47f1f`f_f^O!#]</!u9,`O!#aS-4b!#AP$Q3~f_!#Bz$!s]9a!s]1c!s],`O1!#LxTcO3S4d!vg7e!vg6!sT$fO2S4g!vg-f!vg;f!vgIf!vg<!uu+4d!uk'S4hO1S4i!un,cO1O2g03aDS4j!usPfO3S4k!us7l!us6!sT$mO2S4n!us-m!uZ$S4o!uv6m!#<V-p!uy?m!uy7f_g012PS4q!u@DeO3S4r!#P'-S4s!s\,!v+/f0!#PF%`O2O3S4tQ11Q!uI+4o!#O{%`O1O1S4u!uJ%!u4%!#Ob-`!#Ob&4vO!v'%|!s:$!uK%`!uK6i2J1o!uP$JQ2!$4C/4s!ta&_!ta%w!wD6!uX$xO2S4y!wD-x!w$&!u%$_!u%%z!wM3x!zE1!u</_!u<+{!u<+_!u<+_O1Q4x!u:/f[fZO4!wM3!w@&!yZ'S4|g03a^Q4rf1O2S4}O6O4!up$?i2K2Pa!s2$K!#j75!#bF%i2L2a!#bL$Li2M3_H!#bS$Mi2N2P9!s2$N!se'11!se3!sF$>i2O3_H6!s3$O!t:+!sS<P3_H5!s3$P!sSEQ3_H!uH%Q!sSER3_H3!s3$R!sSES3_!#e+%S!sSET3_!#eM%T!sSEU3_H!s3%U!sSC!s+$?!sL=i2V1p!we$Vi2W4REST!sY$Wi2X3Hr!xN%X!taEY2!sR&Y!sR7!#QT$i2Z1e!t:$Zi2[2H!sW%[!s+$!xK%!#Sj&36fG!#gl+Z!#uK0EQ1!$4F&!#fz1!$4>+4~!|D,!s?'1UO3S50!#4H0!t%1K!t%-!#e^0!t%+!s~-L!s~,!s{1!#e8,!#dX$!sy&!#dF0!t|,5!~B-!s?'!t|%!}e+!sf$T!s+$Y!s+$!#c'0!sY%jO2S53!sr-U!sr/4!sp&!uh0]!tm-!#aJ0!uh7^!uh@!#`D$3g!s+$!#`20!s]$3dO2S55!sv-b!tn/6!sw&,2PTQ!#Xn'!#V&14!$:4,!#U712VO2S57!u&2!s?&!t2&8!u,7!#Ti<4!z&-!#Sv1!t<%9!t<3!z&0:!t<7!#SP<!#Ro$!t<&!#R]0!t<%;!t<3K!t</<!t<7!#R:<4!zX-!#QG1!xi64!zU0=!t97!#P|<!#PC$!t9&!#P10!t97R!y|A!#Oc<!#O&$!t6&!#Np0!t67U!t6A!#NJ<!#Mi$!t6&!#MW0!t67X!t6@!#M1=!#LM$!t6&!#L;0!t67\!uFA!#Km<!#K1$!t6&!#Jw0!t67`!uFA6Q47f0!#JQ-!#J1'41!#J1-!#Ii'41!#Ii5!#I,$!tc&!#Hs0!tc7f!tcAi!t9,!$,>$!#H/-!#GK$!t9&!#G90!}/%>!t<3m!{t/?!t?1f_Q!#Ff,!#F;0!#Ez%v!t805>Q4uO2Q!so2JQ2tQ!#Dp$4{!s+$!#D^0!tP$!#DR$!tf+x!u|3!#Cm%4|Q!#CB0\2Pb!s2$\!#CB<!$#=&]3P1!#>#$]!s+$M!#C6B!s+$O!#@%GP!sLHQ!sLHR!sLHS!sLHT!sLH!#B]c!#BX$!sL$Wi2^3Hr!w\%^!#BPD_2!sR&_!#BP<!#BK&`2H!sR%`!s+$8!s+$9O4!s$%Q2tQ2uQ2|g02C!#N6$!#Iy$Q2`p,2PTfCg01=SS5@g02EZQ3k!#JA'2p,2m'!#s7$d3S5Ag02V1g02Vjg019!$A:&O1g01:S!s4/<3!s4+O4S5Bp,1mg03eXS5Cg03gH!$b6,2S5DO4S5E!t7%iCS5FQ!sY%Q1hQ5C!$Fa2!$Hy$!$HO%5GO1S5H!s2%I!s,%JO2S5Kg03jeS5L!#Pz&4S5MQ11Q!t+H2mO1S5NO!$F@-5OO2S5Pg03lVS5Q!s~-R!u1%nFS5S!t'G!s++!u:&TO1S5U!t;/O1S5VO2S5Wg03ogS5X!t=-Y!u=$!t8D2lQ!s{5ZO2S5[g041[S5\!s{-]Q5A!u2F!v21O1S5^O2S5_g043MS5`!sx-aO2S5bO2S5cO2S5dO2S5eQ!$kX7!$F`$5ffbQ5EQ5e!uW$MQ5dQ5ff0!s1&11Q5RQ5c!s:&!s1$11Q5YQ5b!s:&!s1$11Q5]Q5a!s:&!s1$4qg037fS5gg037FS5hQ5gg045ES5ig01dRS5jg01d3S5kQ!s%~!s%Vj!w-%lO1S5!zU$nO1S5oO1S5pO1S5qO1S5rO1S5s!wb3t!s71O1S5u!s95v!s95w!s95xO2S5yO2S5zQ5gQ1GQ5gf0Q5xO3i2a1npB012aS5{Q4qQ5gQ5xQ5{Q5@!s2%O2Q5zg045aS5|!sB$jO2O6S5}Q5hg021HS5~g01Y<S60Q1aO1S61O1S62g00o5S63Q5gQ62!w}%6@S64!yR$Q!$$z%g036fS65f0!#?j$i2b1i!ta$bS66Q5yO4O2g047lS67!sq&!s>'6!uC%Q5h!t/$!#38'2S68!uV$S69eQ69!uO'z!uO$}!sV&!th18KS6:g04:7!tm%!t`+1!t[';!t[&Q!tV,;!tV8Q!tV-<!tV&=eQ6=!tV'h!s+$iQ5jQ5vO2S6>O2S6?!wd0vO!#Wz$aS6@!s^'vQ6@!w_'vO2Q6?Q5|Q5v!wZ'6A!t&$~Q60Q1^O1S6BO1S6C!ua'C!ua$2`^S6Dg04;\!ua;EQ6>!ua/CQ!s9'!ua/CQ!#54+2S6F!u'$S6GeQ6G!u%&6?Q6@Q!tf%!tV1Q!tQ$=E!tQ;H!tQ5H!tQ8\!tQ-I!tQ&JeQ6Jg01>G!$_$-6!#dL$g!$^Z+2S6Lg04>lS6M!$_[&f!$_g,!$Vh'S6Ng04@^Q2eQ1UO2S6Og04A>S6!$OT$X!s?&3S6QQ1wQ6QO1S6RO2S6SQ6PQ6QQ6RQ1!#DZ$yQ!$W^%!$[H1c!}n-!$F,$!$[iH2l!$fx$6T!~[3!s$,S6!$c/-O2S6V!tW,6U!t>P!tD,!s+%]O1S6WO1S6X!tO=!tU'Y!tU0O2S6ZQ6QO2S6[f0Q6Qg01=mS6\Q!s>$g01GOS6]Q6J!w-&65Q6IO1S6^!t}$`O1S6_O3S6`g01HTS6a!|U$X!y;%O1Q6!#X&%O1!yK$gg01I9S6b!sv+f1!sL$!z?$3!}7&1f0O3g04A!#Cz%O3i2c1y!z[$c!s+$GS6cQ6IQ6^Q5@!so$^O2!}Y$_!s7'_O2S6dO<S6ef5O4S6fQ6`Q6]Q6G!uC-FO1S6gQ!u;%hQ!u6?6cQ6FQ6g!t/'g!t@+!t5%if7O4S6jQ6h!t5$=!t5-<O1S6k!xQ05TO1S6lO1S6!$d<$6nO3S6o!tRD<Q6k!tR'kO2Q5xQ6n!s7'nO2S6pO<S6qf9O4S6rQ6o!t]$9!t]-8O1S6sQ!t@%t!t@D8Q6s!t/'s!t@+!t5%uf;O4S6vQ6tg03@BS6w!ue&x!{;$U!ts$S6yQ6w!yR&z!s?'^O2S6{!s?$!t`$|!s?'sO2S6}!s?$!wg$~!s?'gO2S70!$mV$5hS71g01NWS72g01b5S73g01baS74!sI$27VS75!s1%8?!s-&`!#Dn$2S76g01cJS77Q1X!#>q'2S78O3Q!s;&jO2S79O3S7:g01e1S7;O2g016mS7<Q72O1O3g012nS7=!s5$g01OCS7>Q1Xf!ss$?g01OaS7@!vm$g01P?S7Ag01PcS7B!s;'QNS7Cg01QmS7DQ7Dg01RMS7Eg01SQS7FQ!sQ&Q7CQ!sG$Q!sB$T5S7G!v+%UjS7H!x2$\O2S7Ig029\S7Jg01T`S7K!sA$UO2S7LO4g01VMS7MO7S7Ng01X7S7OQ7DO1Q7NO8g01YZ!tA,EO2S7Pg01Z<f0f2!xx$mQ1p!#Sm%mg01Znf0f2O2Q1pO3dg01[Z!t?%f1O3O4S7Qi2d4__ffpB212di2e8__varma!#k1$ei2f5__wit!s5$fi2g4__x!#:/$gS7R!z]&1Xf0!#89$7S!s6&1!s6$!$<&,gS7Tf0Q2ef9O2i2h7__arith!t$$hi2i5cstr2!s5$ii2j!s5$1!s5$ji2k!s5$!#P6$ki2l4cstr!s4$li2m2L!s@%m!s+5!#>q%Zf0O1Q6Rg0126S7U!#6I&4BAS7V!#I<%!$s&-fOQ!#4J%!#3A$!}h%vQ6tQ6|Q6}Q6xQ6yQ6~Q70Q6zQ6{!v&$XQ71Q72Q73Q!{U$!zq'mO2S7W!s:1lO2S7XQ78O3S7YO3S7ZQ7;O2Q!{'+Q!z~,e]S7[!|;%9>S7\!xt$f1Q!{;%2O2S7]O4Q!{8&Q7A!z[94DE!s?7Q7NO6Q!z++!sc8Q!{W9Q!{R$Q!{M%!#On&2S7^g01UCS7_Q7IO4Q7MO7!t/aLQ7_Q7^!sr4!s[Ag01VmS7`!tT,O8O8O8Q7PQ7Q!{^%!{R%!{I%!{A%i2n4__x!#]v$nS7a!xK'Sg02kQ!{=%Q1ff2!#3V$b!#5a$f3O2S7c!$gU$!s3%d!$l/1!{u+!s+$nS7ef0!#B^-f9f=f]O5!{}%!{t%!{k%!{b%!{Z%!{T<5!#GI&f0O1i2o1sn200112o01021112Z1112a!sU$oQ6[!uO$1Q1fg01hSS7ff0O2Q1Tf0Q1hQ7!#A70!$x}%`!#@M/7gO2S7hO!#oy$AGf1!|H=!|B%!|<$!|T&~Q70g01KK!t7'!#VE$7i!s6$aO1S7jO2S7k!$kJ%7iO2S7l!#9q%7j!t{$Q1Ug01L3Q7i!s9$S7mO!%4<&7n!s/'o!s['!si$pQ3ug01Ll!s[%f1!vX$!#]N&[S7qQ!sJ$!s['!sx+!x#$[S7rf1Q5@g01MPS7sg01N6S7t!t/'O2Q7leO1S7uQ7n!yR$!~4%!~2'Q7?!}dD1RmS7v!|:V!#9O$!x$4!#ZQ2!xC/[Q!#F%0S7w!s,%xO1S7y!s=,z!s/'{O2S7|Q!~@1!te@IQ7`g01WTS7}!s7$|!ty&7gO2O3S7~!}Z'7S80!~A,v!#35[!tgQXY!v\,7iO2Q61O3!ta-1!#3>B!|\+Q7{!|W1{!uZ$S8!#IW$83!#j@&Uf1O2S84Q1Tf1!y|$O2S85!#30-f0f=f<O!#;a$hi2p6__sat6!s6$pi2q!s6%!#39$q!s<%!#3?R!#;3Rp-0!#5i%!#;<>nO2S86Q7ZO3!#:x%!sM2!#;X'X!s/'8Q79O3S87O3S88!s^;!t,%oO2S89!sr-9O3!sX+!#<2&O3O3S8:!},,[!sT$!s+%>Q1Xf4O2S8;f2Q!#<D%O4!#<F'3O2S8<O4S8=!}cBQ!zn/!~,;f;S8>!zF9!{I8g02:CS8?!sB7f6O6S8@Q!sw;!{V@!}4%^!#=L%1]O2S8AO3S8B!|D$!{g$6UO2!|LI!sU%YO2!#=8/O7!s_C8AQ7JQ7L!sW+!#>_`^!tM$!uH%!#9?%2S8C!t+&S8D!t,+!vRXIQ7`Q!su+!uPBB!#4+/O7S8EO8O8S8F!#3IB!#?Y$i2r4__x!#=c$ri2s4__x!#uk$si2t4__p!#HT$t!}@383!#YJ$f5!$xY'f3!{J%G!#W|'6Yf!#vv%!#H}%4!#w1%Q1ff4f!s/$yQ1T!s`%!sl&5f6O2!s^%S8H!#@`-S8I!#@i4!s+$!%Cq$s!s+$tf0Q6VQ2e!#\<4f:f9f;f<O8!#5;$!#4mT\!#@T'D3S8Jf1!#6{$1Q1hQ8JQ1Z!#Z2$8!$Xm%S8L!#\i&fQ7f!sU,!#@W$S8M!sE+g01jDS8N!sy1N!sy$^O1S8!$W?%S8P!sZ/l8S8Q!sZ1QQ!sR,RQ2=Q1EQ1E!$Iv0!$,L'|f0O1!wP%Tf3Q!$EP+2DO2S8!$s&%!xr$=!s-&;S8TO2S8UO2S8VO2S8WO2S8XQ7UQ8MQ8W!#BwR!{^$!#@ER!#5`-80!#;xF!#;T'7{!vO,!#;p&Y!#;Q1:f9!#;Q&!y<T8MeO3O3!$#D%!$=#$7g01f_S8Zp,1m!#xs$7fQ7gO4S8[eQ8[Q2t!#sU&2m'!#tJ8!s2+7!#n''S8\!#B,/8]Q5DO4Q!#w\+!st$hQ8]Q5JO2S8^!#ku,4S8_!sQ9OO2S8`!#jp,4S8aQ!#vC+!sQ-!xq$b!#h`,4S8c!sQ9ZO2S8d!#g`,4S8e!um0!sN%^O2S8fQ!#ur-8gO2S8hO2S8iO2S8jO2g04DiS8k!vq,!ut$fIg04G4S8l!w2-{Q7gQ8]Q65g04HmS8mQ5D!vP%nf0Q!#cn$6`Q6ef4O4S8o!#ag+6hQ6if6O4S8p!#`n+6oQ6qf8O4S8q!#_M+6tQ6uf:O4S8r!{X?!{U4!#>R$!{Z,!#8r?|!#<,+8]O2S8s!#8}'!{k9!{\%!sS$f0!{<Yg03:ZS8t!#7L$!vi%!#w<Q!s%Vx!{C/!s$WS8uO1S8vO2S8w!~L$Q1fQ8^!s1$S8xQ6!#S{&1fQ1Xf!#NV$G!s4%Q1Xg03;ES8yQ1f!#h^%!#;W$!#hY&8zQ8wQ8^g03;cS8{!#;k/!s%&h!t#0!s19h!sS&5@!tC%<IS8|!tQ+<lS8}Q1h!tQ&4O2i2u1m!sc$u!s+$aS8~Q8]!{h$@!y/'Q8vQ5Jg03=PS90!#ff&!s%$65Q65!t[:5!#i]'!#rz%!ub&91Q8uQ5J!sD&5JO2O<OBQ82Q82!tE'2O2S92O<Q!|Q%!|A%!|1%!{y~!#EA$8s!{|&!ti$3S93!|7$~!|+C8x!{|[O4!{v,8nO2!uv$eO9O6Q2tQ8_Q8jg04JUS94!#4T,!#7%,fE!#~:,gQ!#8n-8^g01\ZS95Q8O!wR+S9!$9m&aQ!#585^Q!sU'!|K$S97O2S98f0!wV~!wV7|Q7_Q93!#4FI^!#4F\Q!#4A+^Q98O2S99!zD&:!s?-!v3%nO2S9;O2S9<!sJ&=!~_>8zQ99Q9<Q!~5_8~Q8^!xa$!|-%^O2Q98Q9;!s|995!s|E!sJ$Q!#33&Q!#3-&Q8}Q95!#3%+!~|/Q8OQ8O!sW'OO2S9>Q97Q6nQ!~wN91!#r],OBS9?!~\+!~Q~!~Q@93g04L^S9!uP$!#;Z%!uV$A!#P@&n!~j%BO!~lJ9=!~l^9:eO9Q68f7O6!~c&aQ8iQ!~^0!#B6,fA!~^=`Q!~JA`Q!~7~!~7@!#6m2O!w%%C!~MJ`!~Mh`!~M&D!~%&E!s?-!~B$F!s?&G!~BBDQ9F!~Bd`!xE$!|n%`!~B+!|0~!|0LCQ!{bNG!{b_E!{b$<f6!{b+cQ8hg04MAS9H!{@-!#JL,f!$6Z'v!{g4b!#;<&!{k>bQ65Q5vO1S9I!{s~!{sNV!{s%J!{sJb!{shbQ9IO2S9K!{Z&L!s?,6_O2S9M!s?&N!{sBKQ9M!{sdb!xQ$!{s%bO2Q9IQ6_!#9`R!$0,+9O!|T~!|TJJ!#9E&!vl$P!|_LN!|__L!|_$Ff5!|_+eQ8gQ!|Z0!#SU,f9!|Z=d!|ZFdQ!|R~!|RPZ!|R%Q!|RJd!|Rhd!|R&R!|9&S!s?,!xd%T!s?&U!|RBRQ9T!|Rdd!xI$!|R%d!|R,!{q~!{qKQQ!{fNU!{f_S!{f$If4!{f$!#[0/!#[d,f8!{37fQ65Q8m!#\3,1O1S9V!{G~!{GN^!{G%W!{GJf!{Gh!v1$5tO1S9XO2S9Y!#X_'!sD%2VO2S9Z!{L&[!{LBYQ9Z!{Ldf!x8$!{L%fO2Q9XQ2V!#8xRtQ2V!sk&2V!#W;/!|2~!|2AW!xW&!vq%\!|=L[f!#W0cfQ9V!#W0-!$bv&!#g<%!#eC+5C!#gR65K!#gG-!sC3P!#g9-!#fc15W!#g'-!sC3[!#fu-!tU0_!#fg-!#n/$O2O2ei2v3AGC!uV$vi2w2DD!s2$wi2x2H!vF%x!s+$>i2y2L4!s2$yi2z2L3!s2$zi2{2L!#l6${i2|2L!$=A$|Q5fei2}2C!%%_$}i2~2C!%-c$~!$f~'!%kl5012>i302C4pB0130!$gR1!sR612C3!sR$1!sRE22C2!sR$2!sRE32C1!sR$3!sR=O8Q2tQ2vQ2{!xi-1mQ8JQ71g04OIS9]g04PmS9^Q6:Q1UO1O1Q7<Q9]O1O3S9_O4S9`!se0g04RQQ71Q!sb$THS9aQ6D!sb6bO4S9c!sb3Ul!sb+W\S9d!tF$d!sb3eO4S9f!u,2N!s`%Q!s[%8Q!s[1O4S9g!sU/Q!sU+g04Y@!%zt&!t60hO4S9iO2S9jO2S9kO2S9lQ2vf^Q9`Q9lQ11Q9cQ9kQ2vf0!s1&11Q9fQ9j!s:&!s1$11Q9gQ9i!s:&!s1$6KQ6LQ!$WH'6NQ6OQ!$VV-!$SA%Q!$S<&Q7RQ!$EW&1!#t/&!$DK1Q!$DF&Q!$DA8GQ7aQ!$=G31f5fM!$=G&!$<o0!$<jB!#tH<!#tB$!#t119mQ9_!#3s31Z!#ts%!$7@'9nQ!y8%o!sQ51!$WR32lQ7!#l|3S9pQ!y@%q!sj>!#v>-!$9F1!$Yo?9r!z,0!$?I5[Q!$9i+!s['sO!yx2tO4S9u!tk/9sQ!z6%vO2S9wO2S9xO2!#@n/!vc$f@Q1!$7P&9mf0O2S9y!$7S'9m!#@p%9!%@-$9z!#}C%!$@m&]!sa,1O2S9{!#~b'!sa%5nO1S9|O2S9}O2S9~O2!{+$!sN08KO2S:0O2O2S:1g04ZdS:2Q9{Q9~!sQ2!#=+,8KO1S:3O2S:!$g'$[MS:5!s\${Q5@p-0Q9{O2Q1G!s1%Q9{O3eO3!#?Y,T!#>//T!s=&8!uv$!#q@6:6f1f1!#>E$!uf$:7Q9}Q:4!#@2b9mQ9m!#?E%9mO2Q9|Q:3!#@2RnQ8K!#@w&K!#@2$O<O6f0O4S:8Q:1Q7kQ7oQ7qQ7rQ!$Bm\Q!$Bh\9mO2S:9Q!$?xQ!#A%%:9!#eU&KO2!$?v-::!$'/+!$@%J!{M'!z7';Q!$?S36f4O2S:<!#5$$i34!$?F$3pB2134i35!s6%2!s6$5!s<'63H!%F~$36Q!w=$!$4G3!$<r+!$<<D!uQ/!$61I!s+$r!s+$s!s+$!$5q3:;Q!$4Wc3f1f4f5O8S:=!v?%!uj&7UQ:1Q1yQ8Y!$3`+9!%Jm$:>!~+,r!#jd$:?!wF%@!sS-s!sS%A!sS,s!sS&B!sS%CQ8UO2S:DO2S:EO2S:F!w2%!{7Y!w'-::!yVG:;Q:1!yD23!u'%G!v'/!$0q2!#Y#/9mQ9zO4e!#Yn$9oQ9x!#7G0nQ9bf<!zn&1fQ9nf0O2S:H!#7G+n!#7G&bO1O1S:I!#7G:n!tl%J!vq,!sa$5!$z%':KO2S:LO2S:M!#7L$!sS11Z!$?0&:N!wK%OQ:2Q:JQ:M!sQ3!#4Q,!s\&1S:PO2S:QO2Q:5!s\$J!#7L%:J!#7L'!s=$!#7LB!#7+%:7Q:LQ:Q!#6zcnQ9!$hn&9nO2Q:KQ:P!#6zR!ve%!ue'!su&!vQ+O<S:R!#74-SQ:O!#74~!#74InO2S:T!#74ZT!sm&!y0-U!#7</V!#7<T!{B'!yz'W!#7<1Q!#74&!#6l$p!#6x,!#4,%!vz$!#6q`V!#6qvW!#6qIQ!#6M16\Q:1Q:FQ7UQ8YQ:E!uX%!yBY!uQ/!$?xG:WQ!$?_0Q!#573!#59?nQ:I!#59+qQ9w!#590pQ9ef8!xk&1fQ9p!#59$X!#59+p!#59&e!#3N$Y!#59:p!#59$Z!#49+!sa$5rO1S:[O2S:\O2S:]!#54%!sN0!#9T$^!z3%_Q:2Q:ZQ:]!sL2!#EU-OO1S:`O2S:a!#5&%ZQ:Z!#5&&Z!#5&+ZQ:Z!#5&M\Q:a!#5&cpQ9p!#5&&pO2Q:[Q:`!#5&RrQ8OQ9>O<S:b!#4k-cQ:_!#4k~!#4kIpO2S:d!#4kZdQ9A!#4[/e!#4[U!zd&!yN'f!#4[TcQ:_!#4[`e!#4[vf!#4[l!yD$!#4[Xe!#4[Rf!#4[`pQ:Y!#4[+uQ9v!#4[0rQ9tf4!xk&!#FS$0O2S:g!#4[+r!#4[&t!#4[$h!#4[6!#G+0!#4I$iO2S:jO2Q:@Q:2Q:>Q:j!sO3`O2S:k!#3t%>Q:>!#3t&>!#3t+>Q:>!#3tMiQ:k!#3tcrQ9r!#3t&r!#3t'!#3;0lQ:@!#3;~!#3;IrO2S:m!#3;Zm!#3;2n!#3;U!yD&!#Lf&o!#3;TlQ:@!#3;`n!#3;vo!#3;b6\!#3;%7U!{m$D!ua%!y;Y!uZ-:n!#3DGoQ:@!#3DB!#3F?rQ:h!#3F$!#3=/sQ9hf3Q!#3=+s!#3=$p!#3=+s!#3=&h!#3=$q!#3=7!#Rn/!#3=$!{6$sO2Q:CQ:2Q:AQ:s!sO3`O2S:t!#3=%AQ:A!#3=&A!#3=+AQ:A!#3=MrQ:t!#3=csQ9!%6v&9s!#3=9uQ:C!#3=~!#3=IsO2S:v!#3=Zv!#3=2w!#3=U!yD&!#XP&x!#3=TuQ:C!#3=`w!#3=vx!#3=k6\!#3=%7UQ:CQ8U!uj%!yDY!uc-:w!#3FGxQ:C!#3FD!#3H?sQ:qO4e!#|@+Q2v!t7%w!s+$!#z&&372G5pB0137i382G!#xz$8!#yND92G!#xz$9!sRE:2G!#xz$:!#xzD;2G!#xz$;!sR=Q2tQ2wQ2zQ24!&v_54!&v_?g02H!%[_&!%c0/FQ5@!'5&-g02JmO4g02LS!%c;1!&#G$g01oR!%\]3!sB$if0O!%p70!'9-%!~2$!'18&3O2Q2LO3S:y!sI$C!s+$!%y/$!s[%!&f-$!&uA&!$Xc$:z!sp,!&uD$0O!&uD/fQ8S!''[/:{!#8T$S:|O!$$A'!w7$0!%}k2E!tt54O2Q3JO3S:}!sI$G!s+$H!s+$IQ!sy5g04\3S:~!%_o8f4f3O6!&$s1!t?16O2Q3SO3S;0!sI$P!s+$Q!s+$R!t?0!s9$T!sh57O2Q3[O3S;1!sI$V!s+$W!s+$X!s+$Z!s[$!&Ev$eQ1l!sz,!s~$!u4<8f7!u4$!&a]%!tD0:O2Q3iO3S;!tg%c!s+$e!s+$f!s+$hQ!x=/4!wc$;3Q!x=24!x=31!&a>+!s=$!xI-;4!u02!td4;O2!sg&5O1!&8Y+;O3S;!&yu$;6!s\$fQ1UQ;5O2S;7!s7'hQ;5!tZ&!&8`2!s?+!&8`55!&8`&;8!&<$%!uj'5!u+%9!uj35!uj4{!u^1:!wfI<f;!yt%!uz0=!uz+7!uz/=O3!uw%;Q1!&+B,4C!&;R%8O1O1S;!&{J%!&Z>$!u]/8!u]+=!u]28!u'%>!u]38!u]/S;?!xL,8O1Q!t8%!ul/@!xJ4!&=g0?O3S;AO2S;!&-O,;A!&=g-9!u;%C!x,3A!x,=9!uN+D!uN29!te%E!uN39!zq99O1Q!tH%!uK/F!x7G@f?!x7%!ug1A!&|['fQ4HQ3!uM&!&\K$!u:/<!u:&!u72<!tQ%G!u73<!w_1HQ1fQ3D!u-1I!wQ5h!th,CO3S;J!w@/=!w@%K!w@3J!w@==!u+9=!tO%L!u+3=!w=9=O1Q!tE%!u5/M!w;EDfC!w;+!uQ-EO3S;N!uQ/?!uQ%O!wD&M!u>3@!u>9@!tX%P!u>3@!u>9!s=$!t>$@!t>%Q!uJ3R!wW0!sx'!u/+GO3S;S!w5=A!tu9A!t'%T!tu3A!tu9A!tu+A!tu%U!tu3V!w?CHfG!#4e,!u9/!}=$W!u9=D!u99D!tG%X!u93D!u99D!u9+!$~g$;Y!u93Z!w--!tM-E!tM9E!s[%[!tM3E!tM9E!tM+EO1O1!tJ3\!v[ALfK!v[%!tf-G!tf9H!sw%]!tf3H!tf9H!tf+H!tf%S;^!ti1_!v3+!t1'I!s?%`!t13I!t19I!t1+I!uq7a!uo?PfO!uo%!tJ'K!s[%!'N^2fL!tJ9L!tJ+L!xd%cO2S;d!tP1e!|k21VfM!su9M!su+M!su%fO2S;g!';j/!uB<TfS!{h11VfO!t69P!t6+P!vQ5g023I!#Hc4WfVfQp+01OfUfMO9!st$|fQO1!s{&Q!#>W-W!&4r$!&D>4!&YB+Z!&\/+!&CO4!sM,^!&Yi';hO1S;i!&Bf4!&]54bO3S;j!t/1!&B+0!t/,k!sM1!&A@0!t%5j!&^8-!&@a4!sW5n!sW3!&@&0!sW5r!sW2!&?K1!sW5v!t03!&>l0!sW5z!t036Q47g04]hS;k!sV6}!sV/!&^1+|O1O2f1f}f|f{O3!$DT%M!s+$!&Un2!#Q_2x!s+$O!#R,A!sL%P!sLHQ!sLHR!sLHS!sLHT!sLHU!sLH?!sL?212V!w]6X!x50Z!s?,YO3S;lfSfOf0O4!'A5/S!~Y+S!#3i$mO!'S18SO!&Cr$!$KV/MfUO!#C>$V!s0%|fU!s]%!#e$&!#JO&]O2S;nf!%V--;nQ1d!#;K$!#d|%g01JZS;o!&ic$fLO3S;p!t,$!&qD$S;q!s4'!#=g,_O3!so&!#[%$S;rQ;oQ1VfY!#5E%S;s!s^'!s;$O2Q!sp/1Vf[!sP&O!'Ub/S;t!#ch4!#^d2!s%%!%Tl8qO2S;u!s:1pO2S;v!s:&86Q88!#\k$!%U\>rO2S;w!sZ'9!%VY35!s+$6Q7XO3!%V[$;xO3O3S;y!%V'5S;z!#_T+!%V%-!%V/,5O2S;{f6!%V/+S;|f6Q8<!%V9$!sW46O2S;}!%V`/6Q8;O4O4S;~!#g#wH!v:$TO2S<0!#g#/S<1!#g&L<0!$5C&dO2S<!$ET-!#bE'!u+;!$`ZD!%mJ%mO2S<3!s4&6WO2S<4!$`e%!u<%GO2S<5!u6+!%ngaLQ7`Q<!u?'S<!u@m1^O2S<8Q<2!u5%<4!#k;'!u#b_Q<8!srg<0Q7J!xJ'3Q<8O3S<9!t$K!zF9!%]598O6!tZB5!xQ$!$fK$r!%\Z'S<:!tY-81!%qe$S<;!s/%!#l-Ti3<4__x!#hF$<i3=4__x6!s4$!'V{$t!#4d811!%r?$0O2S<<!#7@&f2!{r&=O!$lP'f4f6O2f2O2S<>!#GF$f5O2S<!#Yh%f7!sZ$f8!sW&Uf8O2S<@!#EU$f7Q1hf8f9O2S<AO3Q11f<Q1ff7Q!'gN&!#Z$%f7O2S<BQ1Tf7!%gQ%!#78-!#7>%<C!s;5!#ngD3<!s+$!'f[$tf0Q2q!#;B%^O1!#F+-dO3S<DQ1Vf^O1!#:a'!v1$E!#GA+f7f6f=fBfNfRfVffO>!#mj$i3>!$PL$!#r=$!s<$3!s2-!%i6&Q6]Q;i!#=^&Xg01H6S<FQ4^O1S<GQ<F!#=d%1O3S<HO1S<Ig04^CS<JQ;hQ<HQ6a!u$%!#>H$O1Q<!'eH$XO!'e\$EQ!&4_'<Ff1!sG$!&4_+1Ef1!&4_$1IV!$Xe%!#C:$!$Xe&<KQ4^Q<G!#xZ%<GO!'kq%!tk-!sB'!t|,2S<LO<O3f5O4Q<Ig01J7S<M!#?v+_O3S<N!#>x%UQ<FQ<NO1O2Q<M!s|+!sA'!s|/OQ;o!wl,aO3S<PQ1dfOO3Q!#>Y7b!#>Y1!#>V%\!#Lu'!#>S&\!#>S6^!#>}&<Q!zD1g01\9S<RQ1Vf]!sr+!x6&Q1d!#^2$<SO1S<T!s<'!sv&hQ95Q1dg01]7S<U!t6/O2Q<QO!'y:'g01]TS<V!sI/!#QP&!td$!'2',!u#%_!u#+X!sQ%<X!uu0g01^;S<!sR0!sx$!u$$2S<!#l3$!s7%!sL$`!sx+[!vM%<[!sQ$!sx/bS<\!sR/Q<!&/G%Q!uU%aO!#Q',!s]+_HS<]!sE0!s]+!tI%b!s]+!s2$!sa/nS<^g01`JS<_!sQ/S<`eQ<`Q<R!xq,iO3S<a!t0&!wS'!sD+jO3S<b!w\+Q<UQ<b!wS'1Y!s3,!tM'Q<V!s;'Q!wG2!s{+kO3S<c!t`&!w%&<d!wP0Q<YQ!sI&Q!w<2!sm+lO3S<e!sm&f!wE&f!wE0Q<\Q!sI&!w<0!sj+mO3S<g!wE3Q<]Q!s<'!w</!s]+nO3S<h!sG&h!s],^Q<_Q!s?&S<ieQ<if4Q5@Q7sQ!%~V$!vY&<WeS<jO1!v?9oO3S<k!sl&l!v?&l!sb&f;Q!s`41Vfj!xR+m!sW&m!wn+X!s%<!#Gu1!#HZ';vQ7Z!#HD;!#H9'!#Hv+9Q!#Gx$!#Gu5!#Gr=;}f4!#Gh,<nf2!#G[/8O2f9!sG/o!#H+97O2S<pf9!s5&9O2S<qO4f3Q;{O4O4!#H-v<3!#G{1r!#G{M3Q!#GpO!%x0\<8!#Gi&HO2S<s!#Em$!%ui+<t!slA!%tu%!si%UO2S<u!#Ivh<u!%11+<8Q<4O3S<v!#GTj`!#GTi!tn&4!wu$S<wQ7_Q<s!#HVg3Q7JQ!uh58EO8S<x!#Fi&!$3sX3<!#F[$i3?4__x7!s4$?i3@4__x8!s4$@i3A4__x9!s4$AQ!#3+=!#G,$4!#G,$!$uz'f4!#3w%z!#3l$!%y`&6!}m$!#G@%8Gf9!#GL%f:Q1hf7!#Fw${!#=B&!#G8'hf:!sv$!#~~$G!}}$!s<$f;O2O!%zp$Tf6f7!#88%Af6!#87+S<|!#Fd1!#FvY3?!s+$@!s+$Af0Q1|flO!#[J&l!#G-0rO3Q1V!sF$!#G'&rO2!$mK8EfDfHfJfPf\fdO?!#G1&B2H!#Fy$Bi3C3H1!$pM$C!ud&B!#\Y3fBO2O2ei3D3H1!s`%Di3E3H1!$qR$Ei3F3H1!$qO$Fi3G3H11!s3$G!t$%i3H2H9!s2$Hi3I2H8!s2$Ii3J2H7!s2$Ji3K2H6!s2$Ki3L2H!$<=$L!tw'M2H!t<%Mp!#I22!%5_%i3N3NE!uC%NQ6\Q8LQ8X!s/$!%y{$\Q8PQ8V!s/$RQ8UQ4jQ1EQ8TQ4^Q!'CWH<N!'j50RO!&5h'!%|#$!z5$Tf2Q!%{p$S<}!$2P%=fX!'?r1!'=q2^!'k85XO2!t0/XO1!%}q/1VfX!y?+!&;M$2O2O2fTQ;pQ;rQ;sQ;tQ!#<rC89Q!&4c;!#^V-7:!#<\L!&4I$!#<a&!#]K,!#<=,;|f3!s?/S<!#]+w<4!#9v0=0!#9vACQ7`Q<w!#9kh7I!#9k+7^Q<sO3S=1!#9kl!&Jz5!#9k\s!#\4'8A!#9hg4Q7JQ!ue6v!vg[!&4yJ!x2$8B!xb+2O7S=3O8S=4!#;+fQ!#:Q<1O2S=5!}[%!#:G&f!}g$f3!#97$!#9}%4O2S=6!#:$%8!#:$$6!#:$'8!#:w$9!~a,!&4y$Q1Tf6Q<{!#:$,=7!#9z^f0Q<P!#9D'aO2S=8!#3Z%[O1O1S=9Q!#kV$f4Q1|!s/$3f9f?fKfSO;!vR$!$Lw->!$Gu%!$HP/3!%B7$L!$HP/!tB'\O2S=:Q1dO4S=;eQ=;p+01If]f\f[!ut%!%=\+;n!%7+-g04^l!#{_&!t{$<!sE-!&tO&~!#VL$O1!sB'^!sa%`SS==f!%:M%Q9_!u$'!w6$X!#^@+!#p2&g04b;O2O2S=>!&}C01h!uD+_O2g04caS=?O2Q95g04eI!y+%@!sA$g2S=A!th&!'vV$g04hfS=Bf_Q1hQ=?Q=@O2S=C!#7u$O4!x;%i3O1k!wz$O!tK1;n!%:~21[Q!+L80S=D!#8&$9]g04jJQ5vg04knQ5vO1!#7u$!%:>%=E!%HC$!w<1!uS'^O2S=F!ve&!w2:]!w25Q==!s=$!w,8!vj>`O2S=GQ!vh$=@O2Q!vW2Q=Bf`Q!vG3!vB7=FQ!uy$!uU%!$'&<_f^O6f0!sc-=G!ueA_!ue9_!ueVcO2!ubAc!ubI8!ub0!tE<<E!t<Ad!t<H!u3'bO2S=H!tH,!w&=cfb!$/-$!v'@fO2S=I!tpAf!tpPeO2S=J!tp-!%FH0=I!xWAe!xW9e!xW2S=K!xZ62!&:+$!t\-hO2S=L!uV,S=M!uY7h!uY&S=NO2S=O!u_1S=P!t02=I!uW$S=Q!uZ$S=R!%Dy1=IQ=Kf5!%^b/=IQ1dQ=I!$dH%=K!#3:$Sf9Q;o!'b>$fTO3S=T!#fT8gO3S=!#\Y&!#:4&V!#fZ%!#b,&S=W!sa'!s;$!#f]4cO!#~27=!#F3$!$\D=!#B_E!$b%+!$a7Cff0f!+&J$12gf0!wx+iO2O1S=Y!#;94!%_;+!vb%5uO1S=ZO2S=[!s<&!ux%\!#Q1&!s9$ZQ6mO1S=]O2S=^Q!sD$!%_K?=[Q=^!$g2b=IQ=I!#m:%=IO2Q=ZQ=]!%$?RuQ=!&8j&=]!%_K%=\Q=\!s;'\O2S=_O<Q=TQ=VQ=WQ!x6b!#Gi$I!#wc%!tC$3S=`!#H,,I!#Y&$=a!xZNQ1hf0!st$!s0%!wn%b!xm'Q!x]7!%_C'=IQ=SO2!uc$!&7M'=PQ=R!tq$>!}/1MQ=Of!%Z>%!}51LQ1d!~}&=L!t[%95Q1ZQ5IO1S=cf!''q$=d!ys$wO1S=ef;!#q2/hO3S=fQ1dfVO3S=g!|j0!#k5%!}R,h!}R&!}$'S=i!}R,c!}R7e!}R:j!#zf/71Q72g04m]Q79!$/[,9Q7W!#PI%!#PK-S=k!#PL2]!#eD+!#P$$f3Q8<O4O4S=l!$-3wL!#P,1m!$#C:5O6S=n!#M%D!$'c-!#P%J=`Q!&3z-=cO2S=oQ8C!#9I$p!#QC&!#K~T!$#O11Q8!&Xy$7dQ1ff!$[;$hf2!z4+=c!&X|%=q!#~$3!#Jk6tf0Q1Tf4!%Zq%!%X\$6l!#EP+rO2!yW&f4!#6J'kO2S=sf3fIO6!#6N?dQ=eO2S=t!|'&!zl%u!#6F+d!vK&vQ!s<$!#6>@tQ=v!#6>cdQ=!%w1&=dO2Q=eQ=c!#6>RwQ=c!sk'c!#6>&uQ=u!s;'uO2O<Q=gQ=hQ=iQ!|w2!|G-!{}\=n!#SKF!zO&!$/R+!{gn!{a%pQ=o!#Vt$!#7`'!{Nff3!#T2$!u0$!{U&!yG$q!w7$Q<=!{EMf!#T^'w!{1,!z}=O4O9!#RH/=MQ=eO4e!s;3!#BM$!#EC4vQ=N!#ED0!sC-y!sC?z!sC4!#RJ%nI!s@%1!s@3500!s@4!#Sa$51W!s@-!%ju'!s$,1O1!uK<=O!sE&O6i3P3Hk!{c$3Pi3Q2!s2&Q!#;e0QQ=Ef0!#En6Q!sz'E!#3X$xf9!#?<k!#`,-!#?B'D!#?B$y!#DbO!#?0%DO2S=z!#>~?!#55,Q!&,;$={Q!#DJ-Q!&,8$=|!#DBF{Q=|!#5&cQQ=Q!#4$&Q!&,50!#C\$!#CQt=y!&+g'!#C8RQ=z!v@$Q!#C/KQQ=x!#C/-O4O4i3R2A!$}8$Ri3S2A!$|p$!$P%A3Mi3T2A!$|p$!$P/=i3U2!'7b$3Ui3V3AGA!s3$V!tu$B!s+$!%zk$!%#O$!%,%$>i3W3RBC!t+$Wi3X4RBAL!s4$!'}~+!%#+;Y3RB!ts%Y!sSEZ2NK!sR$Z!sRE[3Sa!tT%[!$RKA>i3\3Sa!v=%\!sSE]3Sa!u%%]!sSE^2Ca!sR$^!sRC!s+$X!sLHY!sL7!'ex-O;!sN$!+%A1weQ2tQ2xQ2yQ24!+x<54!+x<?g02N!,<E$!%&B2!#Xs$!%%u%2:g!%%uP!%%^%!'zK$!%%d$!'uf$!%4H$zQ:{O2S=}!#Y,%!$T[$B!%$v;!%$_$!+'V-4~Q11Q50Q!sj7g053JS=!#[@,!%$b-5f!%$b0!%$K$!+&]-51!s+$2!t'2!sG$T!sY$!%$<$!+&D,5!#gG$!#Yi$W!%$61Q!tY78f7!tY$!%$/$!%#p%!+%N,55!s+$6!sD$3Q!$~~0!s;$!sA%8!s+$!$~G0!'r?$!$~G5!'rX'!s[$9Q!$}D-!tt8<f;!tt$!$|h$;=Q!$|n-57!${P%1Q5!tU%>Q!${P-!s9$D!s+$!${<0!tU$!${06!tn1EQ!$yy+!tl8@f?!x=%!$md&;!$md%!tu$!+&k&59!$yu'5:!t#$GQ!$xr+!tg'UQ;J!s4,hQ;J!tu&!$xe5!tu1LQ!$wY&!ts8DfC!ts%!t3%N!t3+5;Q!$v#$1Q5<!sp$PQ!$v#&!tV-S!tV&U!tV3S!tV2TQ!$tn$!tT8HfG!tT+hQ;W!sb&iQ1gfCO1O1S>0!tZ&!xS$;XQ!$sQ$!tB0!#U?'KO3!tL2[Q;\!tJ:LfK!wm'!sm2M!sm4]Q;_!tC%;`Q;a!sv8PfO!zS%bQ;e!$lj=!$J7'U!$i02!$lt9;l!sM1!$lnB]!s~3!$lk04c!$lX=4r!$lNPi!$lNRm!$lNRq!$lNRu!$lN6Q!$lI7x!$lI541fwO1O2f0fxfwfvO!$lI&!+#%8!#;~8O!#<LGP!sLHQ!sLHR!sLHS!sLHT!sLHU!sLH!$lIVS!x00U!s?,TO3fNfJ!$lF3N!$1a'N!#3;$1O!$lF8!#Of$!$lF/g02<^S>2fPf!+/P,|!$xu$VfPO1O3f~fWfVfUO3Q2=Q6CQ6CQ!#xR7X!#y@&!#Q/-41fW!#Q-0af0!#PE-S>!#u[%GQ1Xg055@S>4g02eJS>5Q6Bf0O2Q1ZQ2nO1S>6O2S>7g055^S>8!t%$3O2i3_2w!$>J$_!#@<$!tu>Y!tu:X!tu&!t^/Q>7Q>8!sA$3!#@Y$3_!#5V7YfXO5f0!tC<[!tC:Z!tC=Z!tC%!sv1=:!sm8[!w%3!#TH2!t%+4Q!vt%1O2Q>6O2Q>8!sd$3!uM8]f\!uM$!tO-F!tO8!#}r1af3!tOC4!tO-^!tO$4j!w}42m'Q=8!t@8`!t@%S>9!v[7`!wx/f5!#wx2G!sy8!#}H1af5!u;1S>:!u>55!u>-_!u>$!#Wc/GQ>:f!$+d,=8f!$up-=8!#[2/>9!tK,6!v`21!}u%!%v35=Hf1O2S>;!$=X'=HQ65Q5sO1S><O2S>=O2S>>!yd%!sN11ZQ6WO1S>!+9}%S>@Q:2Q>;Q>>!sQ3!#Ut+>?O1S>AO2S>BO2Q8yQ>;O1!%\fG>=Q>B!#W>cHQ=H!#W>&HO2Q><Q>A!#eBRsQ>?!sk&!uu$!&;s->CQ>@Q;o!+?J$fMO3S>D!#D`%2VO2S>!&rg$!#pV$D!&Uh$!#pV&>F!$yDJ!$wG,!$v:[!$uZW>?O2S>G!$ThM!$tYD!$t+g<8Q!&Wo&!$sy4!$pG\!~i$!$<T%!s8$!$p7<!$p-/!{~'Q<>Q!$oi,!xq%Hf8O2Q!$nbrbO1O1Q=f!$cw&=L!$nI/5fEfFfNfRfZfj!$nI+`7__sat!$N6%`i3a!$nZ$!$M8$a!s<'b!sM&!$Ma$bi3c3Ha!s3%cQ!{[%6]Q4!$nl+Q<FQ4dO1S>I!$ng0>JO1S>KQ<JQ4hQ>J!$nb?<KQ4dQ>!$#F&>I!$mv6!$mc%?O4Q>KQ!$m^-dO3S>LO!#O~&<FQ>LO!$m^1!$mK$4mQ2VfPO3Q!}W/=U!}W0Q<R!s9'!u^,2V!$l<$>MO!#Mv&=fQ!$gW$2VQ<UQ=!&cB$O2!sy$!s3'!$gW-!s;&!$l'%!y;%!+~S,!#|a$!s=%O!sM%>O!th2!sI+Q1T!tb&!#OX$!s4%YQ<!+Y6$S>P!#Cd$>P!$gP4!+YY%>M!x2'UQ<c!#O>+!sP']!s<+!sP+1YQ<e!s:%<e!$g62!s?%S>QeQ>Q!$g61!v8&>Ne!$fQ1<g!s\&R!uh&R!vd+X!s%<!$e~=;yO!$fM;u!%/`286Q7YO3S>SO!$fPV<qO4f2Q!$f+5!$ez$!%/$'!$eua!$eHQ!#7^O!t#A!%,~$lO2S>TQ7J!$bKL!$fG9!$e\H>T!u5j!$c[&!#9%'!$cXg!%,|%!#9u4!$cSi!s+$?!s+$@!s+$!$c;B!$c2/!#=Q$!~Q$!}k%f9!,N/$!$c>&7f9!']2$!s6&4f5O2S>Vf:!sZ%!s;$9!}<$f:!s7&U!s0$!$b[~i!#Q_'iO1O1Q<kQ1V!s<$!#M<&o!$bQ:>f<fHfJfUfYfa!$bQ&pB213!']0$Tf<!$b>4<O2O!w[%3J!s+$K!s+$!$a2%!sd%p!#q&'!#;h$!&oe-3N!#;\%!$a'O;j!$a'I!,$D%!$a'/!$`f,\!$`f@;j!$`f5\!$`f0\!$`f4\!wJ+\!#Jo+fX!#>7%>DQ>FQ!#73C!%?=-87O3S>W!$`tF!sY%X!$`}%!#73>!$`>[!$_iH!#3;'!#6EmIQ7J!$^r+S>X!#5,fs!#5,'!$^uh!#5,%!#5y3!$]R~!$]I&!#4^/1f3O3S>YQ1fQ>Hf5O2Q<@Q!$\^c4xQ=JQ4zQ!%-t$!$\F$_O1f2f>fKfOfW!$\F/!#G:$c!$\FK=G!#T[%>:!$-B'f0!#~p$d3H!#\p%di3e1R!s1$ef!#|/@B!sL$_!#y^@3U!u%$!#~Q-!#Ij$!w=%W!s+$!#}mEf3SbA!sS$f!sSEg3Sb!#}A$g!sSEh3Sb!s3$3h!#dEBi3i2Kb!sR$i!sREj2C!sR%j!#eEG!#~;H!w5B2ZO!,qB$!+dc/Q2xe!#6~%2}Q3YQ3:f3f2f1!#6n$3;Q1t!#Hu%!#fP%f4!#j|,!#7n;f4!#7m/3`O3g02RYS>Z!#_t'3!,}J&f5f4!#z?$=Q3>g03Al!#`A0!sP,8f7g057Jf8f1O2fVf8f7!,wN&!%c9'7!#;s$!%b?07O!%7&,!#I>,g!sU-fQ3@!%b9/1!,v}97O1Q3?O!,v}0Q!#z5$11Q;?!t/08!t/';@!sx<!%wR%!sx/Q!vJ-!#c@':f9!#u7$!uc':!uc7;!uc<;!uc-!#<%$;!#<%';!#k-$[O2!u{H;O1Q>[!u%111Q;H!t?0<!us+I!sp<<O1Q3C!sp-!uq8>f=!#x&01Vf>!u_<?!u_4?O1Q!%se$!uSF!sS&!ta-!t'/@!uK+R!sh<@O1Q;Q!sh+!uI8BfA!#}G,1gfB!u+4CO1Q!#{v$!u+F!sS&!tB+11Q;Z!sT<DO1Q;Y!sT&!tn8FfE!#}a,1VfF!yC+F!#BF$!teHG!s\+G!s\$!t@%fJfIfHfAfB!#rX';^!#r@7HO!#r@3Q>2fJfHO!#r;,J!t;%J!t/%!$nM'VfLO1!#hk+;!$TB$!#h:%!#cTC!#DQ;X!%\T$>\!#DQ986Q!#Dm,!#THB!$Ti%4!%\L1]f4!%\0%!#dq~!#dq+<3O3S>]!#Djh>]Q7_Q!%Zq'!#Chc`Q<0!srK!%Wk9@Q!%Vv7!&Cuj!#e:1f3O2S>^!#QR&8Gf2O2Q=6Q11f7Q1ff4!%UR,=w!$Ul$!%UH:!#D_D!#eC0Q!#7s$_Q!%t7%!#e@+5f4f:fFfTO9!#Dc,!%TS/Q6]!#>/+N!#>/&S>`O1!#dn-fNO1!#dj1aO1S>bQ<JQ>`Q>a!#djAfN!sl'!%SI&!#}d$!#dq;GO4Q>b!#dL1<M!#}o$!#dq%fP!#3D$!#I+4!#OX?>\!#_e5>S!}wI!%FV$!#^t'!#_937!#_9~!#_96!%`~'!}/b!%,h$!%dw'!#^{Y!t1A9!%-#NB!#]X/!~'/E!#]VjQ!yQ8!#]D,>V!#OZ,7!--W$!%AR+7!#]:+>Vf8!sQ$!+;P0!#\bR!#\V$QO1Q!~-,!#\>75f4f6f8O:!~7,!#[@0!#[:OfN!#[9HfO!#[8?M!#[8?fN!#[75M!#[70M!#[7-;gO2O2f!#Zn0!}g,W!}g2!&UYM!#9+:DQ=2!{aE!#Xi,=3!zGW!z+37b!#V`%!#98$>!,B9%!#9N$Q1Tf3!zG&!ykGf0Q>1Q!$5m$f2!$5M%f1f3!$_v&!#V+K!&22$!#9\%K!#V/$S>ceQ>cfsfMfLfEfJO4Q11g02TPS>d!%#A'!&2=$;cO4!u\,!+R3&>!#Ci$1Gg02XUS>eg02Z>S>fg02[gS>g!#dy$P!%K?$g02]QS>hf!#D}%1g02_:S>i!%%R-VfP!+AS%71Q6CQ6Df2O1Q7<Q6CO1S>jO3S>k!%#c%fQ1U!%D~+1ZQ1bO1S>lO2O2S>m!w+1i3k1v!}R$k!v}$!$H]%!ua0MO1Q;f!ua7!vY%O!#=7$n!#3Q&>eQ>fQ!u^'Q!%Mw%!uY-Q!uT3Q!uT&!u:$!tq3!tl/!#IR7OfNO5f0!u'1OO1Q>n!u'=R!#e4&!u$5T!u$FT!u$L2t!tg'!z2&!#5T$!th7;!+X]$>o!tb5U!tb2S>p!te-!%+0%!&'@$!#C3$q!tiEg059[!{u0!ti%f1f5O6!tm&>oQ>pf4!#YB$!$@%$!v+/!t6/!vF7VO1f4!zv/3O1Q>j!%5+&7c!~]&l!#Dl&!uH4WO1f5!sh/4!sh0!#ED&!sh%O2f0!tR4XO1f6!sh/5!sh0!|?%!%AW'!tY&2t!tY5ZO1f8O2S>r!sr,7!sr&S>s!su%!%uG&!sn%g05;c!w&,>rQ>sf1!$ia/!t#%!zU&Z!|Z%tQ>rQ:Kf>!#Hg+!$eI3!${|,!#Bp&!#k[Z!${?;4O6!#8~-!#C4B!$jn,8CO3S>!%_f'!#9:L!#KR-1Q84!%Z<%!%G-$1f!|/$v!{;-!#8s0!$z2%9Q=9O2f!%EV'7O4!#8k$!$kG+!w#$O2S>w!xL,Q>tO2S>xO2!sK,!';>+>yQ!sA$!$k[?>wQ>y!$;Cb>rQ>!&}B&>rO2Q:K!'?[':ROBQ>xQ>x!sG'xO2O<!%&k0!yB=8<!y=]!$y+H^!#H~5!#pYD>uQ:U!#pY$!$qJ+^!#r\+!$xcif!#`l%!xL%v!xL,!yt%3!#?l/!$xd@9O2Q=9!yz/!'^S&!$xS2>rQ65!,9c%>sO2!#nX,i3l2HvpB013li3m2Bt!s2$m!#lB1!,Tl43n2Hc!sR$ni3o2Ho!s2$!s+%k!ux$JO4i3p2H!#o&$pi3q3HW!v;$3q!$Qm@3Ui3r3AGR!s3$!,#^$!$nu1012Ti3s3BCq!sx$s!#nCA!&@~2!sL??!sLCi3t2B!tF%t!u@A27O!#m6$!#mp$<!t$?!vu%u2H!v]$3!+@?$!-`D1yeO!'ok'i3v5OTHE!vD%vi3w5ATOP!s5%wi3x3RF!w5%xi3y2!$r8%y!#qdDz3RL!#qd$z!sSC!vNH>i3{2!$r|%{!vNCi3|5Hconc!u=$|i3}2WG!sa$}i3~2W!#tO$!'oB'!$[n:i402DJpB0140!sRE12WR!sR$1!sRE22RS!sR$2!uAB>i432SH!sR$3i442G!t2%4!vMD452A!sR%5!sRE62GL!sR$6!sRE72CX!sR$7!sRE82WF!sR$8!zsB>o").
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W9. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06. Import MM06. Import MM06.ASlot_W18. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM01. Import MM01. Import MM01.ASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I.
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
  0x10000 <= a < 0x94000 -> RCTX <= a < RCTX + 928 \/ 0x72f8c <= a < 0x72f90.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf. Import MM08.F_malloc_join.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. Import PM22. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RF_malloc_enf. Import PM02. Import PM02.RAllocSlot_iface.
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
              F (Z_to_bv 64 0x1a180) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).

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
  0x21000 <= a < 0x94000 -> RCTX <= a < RCTX + 928 \/ 0x72f8c <= a < 0x72f90.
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
