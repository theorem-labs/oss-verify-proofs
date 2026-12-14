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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM01.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RF_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM03 () := KReplay.lz_vm "#$i-C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW7PlainU8:RM!sG$Rep5rmrepI47Corelib4Init5Logic3and00!tZ~!tZ3;rregions_wf!tE~!tE39!uy$_ctx!tC~!tC3=!tC%globals!w'~!w'5!tG$area!tE~!tE4<!uf&roup!tF~!tF;shadow!tF~!tF38rstatics!|i,7Numbers7BinNums1N00I9!t`uSpec6!tW%6!|_%00!~?82eq!s@49Datatypes6opt!sb$C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!u^%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!v:~loc9s_!#3u%K!uyC1C56Stdlib6ZArith6BinInt1Z2ltK!xO=Z01!u;~!xO%_base!y{>Z00!u4<6modulo!u8@2!sD=8positive!sKI3!vd>e!vF~lloc5r_len!tO<3add!tP~lloc;round_up_pg!t9v3Lib8RunConst4ATOP!~7<4bool00!uf~!uf%anges_free!#8>~!#8>3ef_reservedK!uyA1C!#A,7not!#6,8or!#AEw!vO&4MM159!#Bw+lr_lo!x3=prod!#96~!tb%area!yA~!yA%4aptr!#8s'decidable;prod_!#99%!#9R2Z!#9R;>!s]$!#9U3!#9s,Z!sD-!uP~loc7s!#BG$!#<m9x00C!xO;3fst!sC=snd!xi~lloc5rkind!xj~!xj%6r_kindK!uC~!uC,3!|=~!|=$ghdr!vQ~!vQ%8s!#Gm&4!#:m%5Lists4List2InK!#3:@!#?yv!th&:!s,%Tree>!#8M,_In!#9c~loc;live_!tA%!v479in_or_ap!#E'~!ux$s!#9s'!}s,!tW%7ListDef3ma!tT~!tT$A!#FW$_!v4,!#5\&8fin_maps;map_to_list!#HP/9gmap_fol!#<+2!#;K+!#;~88eq_ind_r!#:R<list!#VP~!#VP3A!#ND&!w\6!#6Q2appK!u0A!#FdG1!skB1C8!}5uRunHit:vdso_resvZ!t3zCtx6rc_inp!t/}5rc_s!t-~5rc_mb!{C9eq!x-4!{],2!#D&~!#D&/>!#JJ,_g!#@3v6Common7RunDraw:atop!#30%<!}T~nU84PM03=!}Y&Kit_A27CANSEC1!#]1&g!#JQ~!#JQ46RMLOCK!#8h~!#8h$next_rid!#:@'9micromega;ZifyClasses7rew_iff!#Qd;4of_N!skB5mkrel!#7O77iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sW'!uK;>pow_pos!sNC3pow!#Gu74True!#X;=:pow!t'&!#:@;:comparison!sp>7!sL%eI!us5:ZM!wT,!s\$!y`$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#=U<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E3!#bvC2!skE7!#`k=N02!xz<8B!v|&!sH6!{K-CZ!sT$Checker_sound!sXA=!sX0!sR6!{_&4find!}9=div_mo!sG=3mul!sC=div!sC<=mod_pos_b!uC$!sM@neg!sM25!u:$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#54<1!#apy9LiaTuning9zify_doneK!x5@!#54/2!{ZD5Psatz06!sOK!|t=3nat!sEC1!u2N1!#7@?3!#4XE6!#DF~M13;!#Ab+B8!sW$_on!#~a~!#~a2RLIBC!#v:~!#v:2RGOT_SSP!tB~!tB3:RSSP_GUARD!#ct~loc4conc!uP~!uP4rarea_concI!#dt%9bitvector;definitions2bv!#]Rw3Lib3Mem2wa!$$v~!$$v3!um$lr_loC=!#LB~!#LB?9NEWREGION@rnr_old_disjoint!#5bJ4!#=|=3Pol!#Qi-!#wg53!#57?!#@=I!#C\F3!xL~!xL5group_!|Zz!#TE8;!yc$!#eS$!yi~!yiM8rnr!uy$!#>q73and01!tw~!twM>rnr_!$7C,!#Vb~!#Vb@>!$7S'_extP!#m#~loc4mctx!#m#~!s>$3ctx!vq~!vqEarea_rep!vq~!vq-et!#z1~!#z1$7s_metas!vu~!vuC?!#59%!vv'!~#~!~#R!$6]$_inv!#8@~!#8@3!$<r$_rep!#@3}5wr_atC4ELinuxProcessSemantics?!s<23Run<run_segment!$@$~!wk&Img5psegs!|v~!{h$cellva!$2G~!$2G$9cell_rea!$6@~lloc:get!$CO%K!vZ~!vZ/1!zh~8bytes_at!#A6~!#A6/2b8!|#K>Riscv!sE+5wviewI!scJ<MemImageType7S!|i%00!tJZ<find!}W'C!#Lp?;bv_unsignedC!t{W<seg_wri!$2z$!t~Y?!ty&_byte!#4:M!tW09seg!sg$s!#m\<to_N!#^a<sub!tHX8!tH$ase!#n:76!#~c$!#l/75False!$5%3!sC%9!sC$!sb$!}r~loc6!#3$$00!#<^~!#<^K:rnr!$Q3&!un~!$2t$!t6&!$+<%!#h3%;from_!s2%!$%s;2i!#7c~lloc7!w]&!#5C~M14<!wU/A!#:8'!v9&!zY97f_equa!#h=<6of_na!$<|<6lengthI!#cZ?!tJ4Peano2lt!#9Y}3mrd!$5e7nth_error!#y|A;!#zi%_rev!$2S8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#|&D!$88x!$&T%8PropExec7seg_ro!#|x85Nat2Z6inj_lt!sH>!#|{,!#p<;add_0_r!sl>8inj_suc!#bx~!#bx2?!#II,_ext".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RMallocKit_A2.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Export MM14.MallocKit_A2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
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
  ltac2:(KReplay.run1z (kr_t_PM03 ()) [] "#'}Qp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p,2MRg0000S10p,4RCa1p,2rcp,2stp,1mO4g001aS11g002<S12!sM4O3S13Q!sG$43S14!sn:S15!sK%5hS16!sK11mO3S17!sF%7aS18!sk<9!sK%9XS1:!sK,!sF&3S1;g00;PS1<!sC7=O2S1>O2S1?O2S1@O2S1AQ!uq33st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!vU'=H!vs8C!sD%?<S1Dg00?ZS1Eg00ABS1Fg00A\S1GQ1EO1g00B>S1HQ1DQ!sI$BRS1IQ!s\$BfS1Jg00C?S1KQ1EO4S1Lg00C]S1M!sW$JQ!s?+Nf1g00D6S1O!tT%1O6g00E_S1PQ1Ef0O2S1QO3S1R!tj%FAS1Sg00F]S1Tg00G;S1Uf1O1O2S1V!um$Fg00HaS1Wg00I?S1XQ!sH%g00I_S1Yg00J=S1ZQ!s%Cg00JbS1[O1O1S1\O1S1]O1S1^O1S1_O1S1`!sA%aO1!s$%S1bO1S1cO2Q1TO3S1d!u+%KGS1eQ!u#$KcS1f!u#%!t|$eg00MHS1g!tt,MeS1hQ!sL&1S1iO2g00OPS1j!wv$!uc%k!u`%Q5S1lg00QUS1mg00S@S1n!xL&O1!s{&Q1iO3g00U8S1oO3O2!s$%pB1000i201rpB1120i213rid!s3$1S1p!tp$DQ1E!s+'FQ!xp&Q!xk'Q1LQ1Nf3Q!x0-Q!x'%2O2O3S1q!s]>2!s]6!uT$r!t~%XS1s!se$Df5f3O3!v>$V1S1tQ1eQ!vS%5O1Q!vN%5!vN%uO2S1vg00VKS1wf3!w2%!sU'3!sU+3O!yN&xQ1w!sc$!v2+!s+/i222r2!v2$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S1y!xh%X:S1z!ui$WO2S1{g00XZS1|!v2'|!v2&{Q1|Q1Ig00Z@S1}g00[d!|;'Wg00\BS1~O4S20g00\[!|V-WQ1~g00]<O6S21Q1|O4S22Q1MQ1}Q20Q!s:+3!|z$]ZS24!w91|!|u$25!w9$_AS26!wg$E!|\%!x%:g00_[S27!uR%f3O!xp2QO3S28!{I%!{`%`8S29!sU,S2:O2S2;!sI'gQ2:Q!|I%!wd$0!x;$2<!|6&F!u`$X!sK,TO3!s?$s!{n%`US2=g00b<S2>f0!y?$cbS2?O3S2@O1S2A!t5$wf0O1!xy&0O1Q2:!{t'!{z'0120!|&,62a!|'%6i271a!s1$7S2BQ!x:$eIS2C!vC&2C!x:+2CQ1I!wF,2CO4S2D!wZ0!s:%E!wZ$foS2F!wZ02C!wZ%GO3Q!wU/!vp%2@!s+$!vY2YQ1^O1S2HO2Q!vU%!vR-!s<$1T!~Z/!u^182gh!uS$8i291b!s1$9S2IO2S2JO2S2KO2S2L!#9F%CQ2L!tL$pQ2K!s:&!s1%1Q1yQ2J!s:&!s1%1Q2BQ2I!s:%!s1&W!{>%hWS2MQ1z!s7%O2S2Ng00hnS2O!s9%f1f0O4Q!#5&,O3S2Pg00iNg00kBS2Q!vY&p,1xp,1Lf2f1p,2RFg00lmQ!sx$mKS2R!sN&g00o5Q!}M&EO2S2SQ2NQ2Sg00oQQ!zc&Ef0O3O1i2:2kr!vL$:g011B!{k+g011_!#:o0!{i-5O4S2TQ!u=+2f1O4S2Ug0126S2VQ2M!tC$UQ!tf+O3!s;-TO3g012PS2Wg012nS2XQ2NO1S2Y!v'/Q2Y!s['!t8'3f2O4f0O3i2;1l!u0$;f0!t5,g013N!#>>3f@O4O6O3O5!tS-!vx'O3eO7i2<2HI!sv$<i2=1n!s1$=!s+$9!tJ%Q2PQ!#7A&!wT'O2S2Zf2!#7%&!v#$2p,1x!#6l/!so$1129f0!{0$!#<w-b!~h%[!#<R%2\Q1YQ2[O1S2]Q2VQ1F!uv/Q2\Q2]O4S2^Q2^!vr,^g015KS2_!y#$15hS2`!s^0!tE3!#>Y@16HS2a!s4$!#>_$2bO1S2c!#>I&!s$7!t1N2aQ2a!t%+d!s,%e!t%<4S2fQ!uF\2aQ1]O1S2gO1S2h!t4<1S2iQ1cO4S2j!t<Z2aQ2g!t/=O1S2k!vERe!su?O1S2lO4S2mg016mS2n!|T&oO3S2pO3S2q!|x$7Mg0192S2r!|j+g01:SS2s!s7/<3S2t!#49/uO3S2v!sj$=SS2w!z'%O2O3O3!{s&2ZQ2\!#?j'!z^%!{i+f1Q!vt$g01=mS2x!{5'^Q2j!z|,jQ2vO3Q!sE,f!sE3_!s/$qQ!t_%yO3!|%-j!sS9p!sS&zO3Q!u/&j!u/%!u32i!u3,!xo$2S2{!u6+2Q2kQ2lQ!u10m!t=,m!u16!sE1y!sE0j!sE3z!uB0m!sE3!uB%o!uB$!u?,m!u?,!uA0k!uA,kQ2lO2S2|!uA'g01>Gp,3lenO1Q1e!s1%Q1h!s:'!sI$@?!#HT%!#<m&!#3>M!s%?!~Q%!s%5!sA>!s%0d!{h=}!sA;!s$MQ!#KC-2~!uo$!s8'!uy~!uy%2aQ!u:gS30!xU&Al!#TU'p,2m'p,2MRQ1W!#NQ&1D3S31f0O2Q1Sf0Q1gQ3!u]%\O1S3!#Az&,2AGf1Q2w!sa$!y=-!#BZ$p,1L!s=/3S33eS34Q3!ze$1Dg01EeS35!#<U&!s^%Dp,3ridQ!s>,3S36eS37Q36g01GOS38Q36!t3%g01H6S39!s[%O1Q39!s`-1S3:O3S3;g01HTS3<!#HO$!t6%!sS%!sl$O!#OO$Dg01I!s9&Q39f1!sI$f0O1O3!sZ%f1f0O3g01IV!s1$2O3i2>1ypB012>i2?1x!s1$?!u;'!tg,!vE%!s7,O2!tw,Q3:!sF':O2O<f0O4S3=Q!u/$J7S3>!sm+1eQ1T!sm0S3?Q3>!ul1@!sN':O2S3Ag01JZS3Bp,1x!#4p$3C!sH%!~[%S3D!sW&!sC%E!s4'X!sX-FO2S3G!#P&-S3Hg01KK!{h'!#=F$3I!s6$`O1S3JO2S3KQ1S!t[$IO2S3L!ti'J!yu$Q1Tg01L3Q3I!s9$S3M!#AO&S3N!s/'O!s['!si$Pg01LPS3Qg01Ll!s`%f1O3pB0000i2@2Ha!wM$@S3RQ3PQ3Q!sf'M!#BT/@S3S!{$$g01MPS3Tg01N6S3U!t:'O2Q3LeO1S3VQ3NQ1WQ2ng01NWS3WO1Q2XQ3WO1g01OCS3XQ1Wf!wW$Yg01OaS3Z!yr$g01P?S3[g01PcS3\!s;'QNS3]g01QmS3^Q3^g01RMS3_g01RmS3`Q!sQ&Q3]Q!sG$Q!sB$SQS3a!sB:T5S3b!{}%T`S3c!#@&2!#3`4!#A7%!sG-!s+&!~I$!#6T3S3!v+$f!s>5gO2S3hg01UCS3ig01UjS3j!tO$[O2S3kO4g01VMS3lO7Q!u89Q!u3$Q3kg01VmS3mg01WTS3n!s<$hQ!uG%32O2O3O4Q3lO7O7S3og01X7S3pQ3^O1Q!vX9!tAB!vI%TO2S3qQ3iQ3k!t/&S3r!t|CQ!tw$XY!so,3IO2g01Y<S3s!{q&tO3S3u!u+-vO8g01YZ!t%,_O2S3wg01Z<f0f2!~q$lQ1o!#5p%lg01Znf0!#Jm$oO3dg01[Z!u/%f1O3O4S3xi2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!|>$!#5s$1Q1eQ3g!#8N0gQ!#8F&S3y!#X#'!{U%zQ1Sf1!|k$O2S3{!|p-Df0f;f:O2S3|i2E7__arith!tJ$Ei2F6__sat3!s6$Fi2G!s6%2!s6$G!s<'H!s<%4!s6$Hi2I5cstr0!s5$Ii2J4cstr!s4$Ji2K8heq_rid!sF%Ki2L7!s8&!s7$Li2M5heq_L!s5$MQ3{eQ!#:4$37Q36Q3=Q3;Q!#6q,3?Q3@Q3AQ3CQ3Hg01\9S3}!#5p,~!#Y~$!v[$c!#d&$40O1S41!#;P'xQ1gg01\ZS42!#Fm$]7S43!sk,44O2Q3FO2O3!#5K%45g01]TS46!sL-7!#6J%!s4%8Q11Q3GQ1SQ3F!s:$O2S49!sg':g01^;S4;!sg-<!sg$!tt$2S4=!x8$!s7$3F!#DJ$3F!sB$!#7''4>g01^bS4?!sl-@Q40!uh&44!uh$!sT'Ag01_HS4!#9b,4C!sT,3Fp,1x!sU,Dg01_nS4Eg01`JS4F!s]-GeS4HQ4Gf4Q2wQ3TQ!#7>$!u]%Q48eS4IO1S4JQ4!#T0&1WQ2`Q3Wg01b5S4Kg01baS4L!#5i$cJS4M!s1%d3S4NQ!s%-g01dRS4OO1O1S4PO1S4QO1S4RO1S4SO2S4TQ!sn$Q!si$Q4QO2S4U!s4'OO2S4VO3O3g01e1S4WO2!tY%Q4K!s_1RO2S4X!s:'!sh+NQ!tK$2S4YO3O3Q!sh%nQ3WO1O3O3S4Z!#9f,e]S4[!vo$XQ1Wf!xf$\f1!s5&3O2S4]O4S4^Q!#9{%Q3[!#4r8oQ!#66'[!#9L9f;S4_!#6RU!#7]$!#8R$!#>]%2S4`!s9&!#U8&2S4aO3S4bQ3i!#6=%2kO2S4c!#6'%!t4G4c!sa'lO2O3Q3iQ4`!#6k+4d!u\B!t2BqQ3m!sw,S4e!su+!v7Xk!su0!sSA!v6&!#:,&O7O8S4fO8S4gO8Q3wQ3x!#89$!#8,$!#7|$!#7t$i2N4__x!#ct$Ni2O4__x3!s4$!#W_'WQ3y!#]L'f2!yQ%h!#P8'2|f2!|}$1SQ1T!sD%i!sV$Sf3f4!#]n'4f5O2S4jf3!#3A-k!s/'l!#8a-!s+$N!s+$Of0p,1Lp,1xf?f>fBp,2X0O6S4m!#8q&P2H!#7p$!#_C$Sf=!#F2$!tl$Zf=!#5J$nei2Q2H!#8q$Qi2R2H!#9K$Ri2S2H!#9G$Si2T2H1!s2$T!sz%i2U1H!s1$U!s+$!s2%I!s+$J!s+$K!s+$!#8{&!tQ%1!tQ01!tQ%oeO!vz%@!s+$7g01f_S4p!#M}'Q31Q32O4eQ!#N%,hSS4q!#<Y/4q!#C951_!#BL/4r!#NB0!#:^MQ3KQ3OQ3RQ3SQ!#FU,Q!#FP-Q3Y!#3?C!#BD\Y!#EF2!s%%!#E+54sO2S4t!{h0!|jG!~s&t!t@&!vM$!#D`,4u!~m,v!|TC!wt+Q4s!wo1sQ!wN'S4vQ!#A-0Q3|!sk$E!s+$F!s+$G!s2-!z#C!#?|QQ3~Q45Q47Q4:Q4<Q4>Q4@Q4AQ4CQ4DQ4HQ4GQ!#;p1!#9G+Q!#8vD!vQ-!#4#D!#3w$!#3o24vQ!~g=Q!~P'!s+$PQ4ne!s0$Q!s+$R!s+$S!s+$!}p&!s+$!}kI!}Q4Q!}L/4qQ4r!}L2jDS4w!x[1w!zv$]O1S4x!}3~!}3~!}3@!#P$2!#i~>4yO2S4z!}L[z!}L'xO2S4{!}O0|!}OYy!wr1yQ!wj'S4}!}O~!}O~!}OM|!#@iB!#@1V!#Bl/iO2S4~!#BlN~!z+'cO2S50!#Bo3!#3R+fO8S51!#3WY}!#@H%4h!#kl'2{!#@?%!#?c&!#?`IC!#?`%!y2-!#43~!#433wQ4x!#431l8S52!{?052Q!#4'~!#4'~!#4'9!#\s'3!#tw5S53O2S54!#3oY54Q!#3d055!#3dW53!wK13!#3d+56!#3d~!#3d~!#3dI!vQ-!#>5Z56!#>5~!#>5[!|Z%4eQ1}Q!$9H4!s:$22Q23f1Q!$8A-25O3!}[/mnS57!$+r$!zk$8f0O2S59!yE,8!#WX%O2g01oR!$,R44f3f]f2O7Q!$92GQ!$9,'5!$9,65:!sd'WQ!th'5O2!$7[-9!sf,S5;O2O3S5<!#`b'Q5;O2S5=!s7'gQ5;!u9$Q!$9E3!s?'!$9E&2A!#\>&T!t;&O2S5>!sZ0!tS&!s^-e!tj/!t1$!#vk,5?!|y'@!s/%O!$6},!vOS6!vO8A!vO56!vO96O3S5B!vO%C!vO-BO2S5D!vO-B!vO;B!uo-!uH5!u:%g021HQ3sQ1]!#5\$EO1S5F!zu$g021kS5G!$B]$p,1mQ!s3'O3S5Hf0!v+M8!v+8I!v+58!v+98O3S5J!v+%K!v+-JO2S5L!v+-J!v+;J!v+:!u7J9!u73rO3S5M!u759!u7+1!u7/9O3S5N!u7%O!u7-NO2S5P!u7-N!tv&i!u73N!{f1!#g,$2=Q2>!t8%?O3S5Q!$%c%!$Mw$dQ1k!u`,!ud%FQ!xM&Q5Gf7!xH/7!xH'Rf0!v1G;O!$Jj63O2S5SO3S5T!v;5<!v;+4!v;/<O3S5U!v;%V!v;-UO2S5W!v;-U!uz&hQ1ff4!zp%X!vG3U!vG=4!vG+Y!vG&!#3F&4!~`%Z!sq0!tv&!su+S5[!#3I+4O1Q!tK%!#3I-\!w63!uy3=!uy+5!uy/=O3S5]!uy%^!uy-]O2S5_!uy-]!t]&u!um3]!um=5!um+`!um25!u+%a!um35!um1b!tL$v!ua1c!yo>;!yo/;!yo'd!yo&!v+,?!v++7!v+/?O3!v%%e!v%,!sC+@O3S5fO2S5g!v6-f!y1/8!y1%h!vB3f!vB=8!vB+i!vB28!ue%j!vB38!vB1k!y1,8O1Q!tK%!vN/l!y/4!uN1AO3S5mO2S5n!uN-m!uN/9!uN%o!uN3m!uN=9!uN+p!uN29!te%q!uN39!uN1r!uN,9O1Q!tK%!uN/s!xt<?!xt/?!xt'tf0!uq3CO3!v1,g!s>,DO3S5u!ux/<!ux%v!ux3u!ux=<!ux&!uu2<!u4%w!uu3<!#>p8<O1Q!tE%!ur/x!x@5!u5-EO3S5y!u5/=!u5%z!u53y!u5==!u59=!tO%{!u53=!u59=O1Q!tE%!u5/|!x#:C!x#/C!x#'}!x#&!uX-GO3S5~!uX/!xU%!$Ua1!sU'HO3S60!ub=@!ub9@!t|$61!ub3@!ub9!s=$!t[$@!w5$62!un263!w{0!tu4IO3S64!tu=A!tu9A!t'%5!tu3A!tu9A!tu+A!tu%6!tu37!wc8G!wc/G!wc&68!#6Z'!u@/KO3S69!u@=D!u@9D!tN%:!u@3D!u@9D!u@+D!u@%;!u@3<!w5-!tM-E!tM9E!s[%=!tM3E!tM9E!tM+E!z;'!tJ/>!vb6K!vb/K!vb'?f0!tm0G!tm9H!s~%@!tm3H!tm9H!tm+H!tm7A!v7+!t-'I!s?%B!t-3I!t-9I!t-+I!t-7C!us4O!us/O!us'Df0!tQ,K!sb%E!tQ3L!tQ9L!tQ+L!tQ7FO2!so3M!so9M!so+M!so5!u=2S!u=/!s3$O3!{k/1UfO!t49P!t4+P!t45g023I!#S@4YfXfQp+01CfWfMO9!st$wfQO!$c&&Q!#@O-Y!$`N$g025@S6G!#G[+ZO3fRfNO!$LX,1wfRO!$ip/R!tn+R!tn%p!$Y|&,2AGfX!#ZUJB!t_,`O3Q1cfLO3S6HQ!$Al,!sI,a!sI$O!#|B+6IQ3BQ1UfY!ve&S6J!s^'!s;$O2!sp01Uf[!sP&!$ke0S6K!#aM:p-0!wu$!s%4!$-O8!$/k'SO1S6LO1S6MO1S6NO2S6O!sR06LO2S6P!s:%g027VS6Q!s1%8?!s-&`!$+E&6RQ4TO3!sg'XQ4VO3S6S!$QL%!$01=NQ6NO1S6TO2S6U!tP1MO2S6V!s:'T!$0V,!sh/PO2S6W!t@$O3S6X!tB0!$0c,6Y!#_3+[!s`$!s+-!$0[$5O2S6Zf7g029>S6[Q1WO1O4f2!sL07O2S6\f3Q!sG+O4f1!su66O2S6]f7!sO,f7!sA&4O2S6^O4O4S6_!#fDC!$11K]O2S6!$1+'!z1$aO3S6!#m9$!$1U&!$_W+6!sI$d!$/S&6e!$0Je6!$0J'6f!sua!uP-3dO2S6gQ!#n_&6a!t3+h!u&diQ6g!su+i!sua!w@%!t|$jg029\S6k!u@&6`Q6gO3S6l!t;+m!t;D!#l/U6j!$FT06n!#kOL6j!w%$!#kO+6o!tqYg02:CS6p!sB7f9O6!u9Bd!#u&+30O2S6q!uD+r!#tB,!#vE:e!#mT/S6sO8S6tO8!s$,!#j=Li2V4__x4!s4$Vi2W4__x5!s4$Wi2X4__x6!s4$Xi2Y4__x7!s4$Yi2Z4__p!$H=$Z!#7O;1e!$6S$6O2S6uf2O2S6v!$7&%5O2S6w!sI&7Q1cO2!#`p$eQ1Tf8O2S6x!#=G$f7Q1gf8f9O2S6yO3S6zQ11Q1ef8!sl%{Q1Sf5!sK$!#:&%|O!t:$}Q11f=!sP$!w1$O!$8O&!t,$~Q11Q6xQ1Sf8!$Il%!#:8/70!#wa1!s+;!#mc1!s+$V!s+$W!s+$X!s+$Y!s+$Zf0Q2~!#=Y%_O!#a?/gO3S71Q1Uf_O1!#XV'g!#?j-p,1xfdf>fCfOfSfWfcfh!#y%$@!xR$!#rO;i2[!$KE$5!s6$[i2\!s6%!#ya$\!#o'A!#?<H6HQ6IQ6JQ!#=k+!#rwE3}Q1Ufa!#Bn&!$K5&Q1Ufb!#Ay$42Q1cQ43!s9+!$Gb$!#?>$!s7,!$H^&Q46!s?/Q4!%$Q+!sZ&c!#@D&7!y&&72!#@&/Q4;!sM/Q!$K$-!sh%d!sh+3!zs%73Q!$K7-Q4?!sM/!$K/,!u<$e!#ET-!sX'B!s@04!#F-0f!sX+!s2$!s\,EQ4F!sG/S74eQ74Q3}!yp,o!#CF%!v{,!sA+pO3S75!w+075!w$-!s3+!v|/!s;&!vx3!s{+qO3S76!t]&7!w%&7!w%4!sI&!v}3!sm+rO3S7!~2&79!w-&9!w-4!sI&!w&0!sj+sO3S7:!w37!s<'4!#R|6tO3S7!#s^%7;!w42!s?&S7<eQ7<Q4J!u|9u!w<&S7=!uy&=!uy&f;Q4IO1S7>!zX3n!x4+?!sZ&?!sZ'B!sZ$!#|3/1!#G?K6TO1S7!#X|$7A!sG&!#G='!#E`/Y!$q$'4WO2S7B!s~&!s/+!t/,X!#F63Y!#GE$7C!#GC2!sd5!tU+!tv%7@O2S7D!t`'Q!s+$RQ6V!#HJ'6P!#G0%!tk-E!t,'!s/8!#GI+!s$/!#GR=6Zf8Q!#GC46\!s=/S7F!#G<36]f8!#F~%8O2S7GO4f3Q!#G,$!$5RC!$50\!$Q9&6!#SU$7H!$,uG!#GZ$!$Oo+7I!#?^D!sw@7HQ3iQ!#D''!srC!#GcD!#FxD!#E6D!#CeD!$SV,51!#Ax-!#AzN!#Ar$!#Aj$!#Ab$!#AZ&]4__x8!s4$]Q!}j;!$Qk'1f2O2S7Jf7!#5?$6u!$NQ%7K!#@P$1gf5f6O2S7L!#@W'6!sR&|f9O2Q6zQ6}!sx,7!zI%M!$Re-7!#7~$!sI$6y!$9f-8!#AV,9!sJ&Sf9f:O!$R|&:f;O2f9!#A_2!s+P!#AbN]f0Q1wfqO!#XA&q!#Af0yO3Q1U!sF$!#Ac&yO2!$;V'vfNfOfUfafifuf|f}!#A_$A!#A_,Si2^2H8!s2$^i2_3H1!$T&$_!uu&r!$S%/rO2O2ei2`3H1!s[%`i2a3H17!s3$ai2b3H1!#B0$bi2c3H1!#BM$c!s{%i2d3H1!$U$$di2e3H1!$U%$ei2f3H1!$U&$fi2g3H1!$V,$gi2h2H9!s2$h!tv'i2H!t@%ii2j2H!t?%ji2k2H!t>%k!s+$!$4+:!$3x$[!s+$!#D#AO!t{%!$4^%i2l3RB!{j%li2m4RBAL!s4$m!$y>$n20010!s#$12!s/&!sF$Ui2n3RB!s3%n!sSEo2NK!s2$o!sREp3Sa!tT%p!sS+1!sS;q3Sa!#K}$q!sSEr3Sa!s3%r!sSEs2C!$wU$s!sREt3Hr!sS%t!sSEu2!sR&u!sR712?000i2v1!$9i$vi2w3H!u,&wi2x2!s2&x!$9-0!|?&2O2S7NQ1cO4e!sM$!$9[$!#O\$7Q1}Q!%FZ4!s:$2DQ2Ef1Q!%F3-2GO!$9L&!$911YQ3dO1S7OO2O!#d'$:g!$99J!$8Y$!$8%$!%Ft$!$7|1!%Fl,!#v7-;!%Fo+!s[$>Q5?O2S7PO!#w?'!$7&9!$6J$!$5r$!t@&!$5m0!t@:B!t@-!t57Q!$50,!$4P$!$3x$!t2&!$3s0!t2:J!t2<!sj$M!s+$O!s+$Q!s+$!$2`0!sc%!$2`5!vJ01V!$2=1Q5Rf0Q!$1-$!$0V$5Y!s+$!$0Q0!sk$!$0E6!wP1ZQ!$/30!s;$^!s+$`!s+$!$-T0!sc%!$-T5!s|1aQ!$,N-Q5df0Q!$+T$5i!s+$!$+B0!tz%!$+65!s|1jQ!$&|-!s9$p!s+$!$&h0!st%!$&\5!st1qQ!$%J+Q!$$}$!#sX&;!#sX%!s}'TQ5!ui'!t3%u!t3&!$$o5!t31wQ!$#c+!st-y!st0y!st&!$#V5!st1{Q!#~J&Q!#}}'TQ5~!st/60!s[%62!st2!s?'!st'61Q!#|P&!sd-4!sd&6!sd34!sd25Q!#{?$Q!#zr$!sd%9!sK&hQ1f!$#x$S7Q!sp2!#>r'LO3!sz2:Q!#yy$!sV9M!sV4=Q6>O2Q!#x`$!sV4O!sV4@Q6A!t+%6BQ6CQ6Df0Q6EQ6Fg02<^S7RfMf!sH$!ss%w!#u@$UfMO1O3Q!#s$-VO3fNfJO!#s$0N!#s$0N!#Ae'N!#s$6T!#s$U\!uK$fDO3S7S!xo&!u[%!#RR3]!uv&!#s0'7T!#r>S!#o4,!#mWD!#lFD!#kqg6g!$\5&H!$w@&!#kn+7U!tRDi!#L>d!#jN9!#iyQ!u<%7O!$ma07V!tL+!#grZ!s+$!#Lv5!s+$!#gJ<6vQ!#g,,2H!#g,$S7WQ6xQ!#fh$!#f_/!#?%&S7XQ!#ex~!#ex$Z!#K80bO3Q1UfZ!#K8,bO!#eu2_f=f>fFfJfRf^fc!#euG!s+$!#H`$!#e[b7SQ!}&,!#eUH!uV+d!#4l'!%2$&2HQ1TO3S7YO!#aq3eO3S7Z!#aq%2HQ43Q7Z!~\&Q1X!s3,!#aq/!s;%!$+~%2HO2S7[!#8Z&!#3R0fO3S7\!sJ&]!sZ%7]!#3e/Q4;Q!sI&Q1S!t|&!#7q$!s4%XQ71!sh&^!#4_$7^Q!#aw3!sI%Q7Y!uY&!#aw-hO3S7_!#7{+!s]'BQ!s<'!s]+!u3/iO3S7`!sG&`!#aw2!s?%S7aeQ7a!%281!v_&7[eO1!v79j!wm&S7b!v4&b!s\+>!#aWM!#_T+O!#_I,!#`i'YO3S7c!#_U/d!#_C&d!sr=U!#b32!#`Z+P!$%~+T!#a_%e!#`_1f!t0'f!#`M2!#`EB7GO4f2Q!#`':!#`d+!#_~~!#_~-1Z!#_~'!#|r&Q!#_QdgQ6k!$#o+!srC!#:9~!#:9+!#95,!#_/0!#95i!#^}<7K!}2%f8f5O3Q!#9,'7X!#AZ%7M!#]{-!#Dl%~!#Z}%8!#^$$eQ1g!#^$$!#^D$!#9LI!#9XZ!#]n%e!#C/'e!#9\0mO!#s&'!#9\&m!#]n,jfFfGfQfUf]fifq!#9V4!#[2$^!uZ&g!#]Y/gO2O2!#V$$!s+%!%GH$g!s+$!#\O%!s+$i!s+$j!s+$!#\=L!#\7I!xC$!%nU$!#[SEy3SbA!s3$y!sSEz3Sb!#[#$z!sSE{3Sb!s3%{!#Y~D|2Kb!s2$|!sRE}2C!sR%}!sRE~3Hr!sS%~!sSD302!sR%30!#[S<!w&$v!sX$w!s+$!#[A07NQ7OO4ei312H!ss%!vO%!#hy$!zD%EQ1RQ5Q!|t$!#9y$Uf3O!tA$!#Zw%!%fw$Ef5f4!%~8$1Q!$]z$5!#=e-!$_2$!#S>$\!}a$lQ1mQ!&,u1!$^/%3Q!&,p-!sZ$a!s+$b!sx05!sx+c!sx<5O1Q1u!sx0!#Yt%!$E^&7!sl+k!t+08!s>+l!t+<!$Y|%!t+011Q5r!sp09!sp+s!sp<!$XF%!sp,Q!$dR'WQ!#xa$;O!$E@/!t/-<!t/+x!t/<!$V[%!t/-!sh/=!sh+|!sh<!$U6%!sh'!#YO$!sh+?!sh'63!sh<@O1Q62!sh,11Q67!sT<AO1Q66!sT&Q!$Zr'gQ1UfCO1Q!#U3$!$I20!so8DO1Q6;!so'7RfEf!$Kx%1WQ1w!$OC$!$Oy$3Q6GfGfFfE!#Sc1F!#Sc0F!#7Z'F!#Sc6D!%$W`!#M;5!#BD16PQ6X!$Dd:TQ6S!$Cd5!#An@5!#{50]!#As,!s?&f5!#AfI!#SMFjQ6`O3S7hQ3iQ!$B<'!#TO`!$B9$j!srK!#SM^7h!#S:,i!t9[!$>887O6Q6rO7S7j!#T;+s!#B$e!#T'7eQ1g!%L&$S7k!%_2$SQ1T!%L;$1Q1ef5!s<&f2Q7LO2O2S7lQ11f8!sC$!$;W&6w!#3W'!$}7$Sf5!$;T5!#AkW!#T9/QO!~5&QO1!#Sx1Nf=fIfMfS!#AB$;!v8$!%-:[!%-6~!~8>VQ7c!#Lt'm!#Lt&m!sN6!~i+!#MS$!sY&n!sY'n!#MOP6!~_0!s2,!#MY36!#MY~!#MY3!$K='!#L}Ah!%<B:!#3QV6!#Ms$!#3QJ!~`-!#Le&!#L_^Q!y;5!#L2%J!|i%eQ7k!$+C$!#Lc%6f4O3Q7l!%>?&j!#LZ-4!}V+t!}L$!$+[&1gf6f7O2f5!}[hX!#L<$U!#;`'U!}_'U!}U$!#K{$Rf>f?fQfZ!}Y5S!to&P!#Ko/PO!#Ko'!#KKL!$$VJ323_H1pB0132i332!$$b$33!#JPC343_H!s3$34!sSE52_H!sR$5!sRE62!$%T$36!#I{>212!$MY$!#IO61Uf2!wL+2O1O1O4ei372Hk!t$$7i382Hq!s2$!#Ib$0i391!s7%9O;Q!&YE7!&VQ$7of0Q7oQ11!&UW$Q!&Y%7!sR&!&OZ$!&X}12m'O3S7!$xb$8!sc=!#Gj$!&Xu1!sc&sQ!&Xq2!s?&tO2S7uO2S7vO2S7wO2S7x!&Dn%3Q7xQ11Q7pQ7w!s:%!s1&1Q7qQ7v!s:&!s1%1Q7rQ7u!s:&!s1%1Q7sQ7t!s:&!s1%{!#dR&D!#qV+0O3S7y!#8{%3O1g02>S!x=%!w;,39!sc$D!sf+f0!sX,!w\%S7zQ7yO!#eG&57!&Z}$f1O2!#Uh'1!#e,+pB1139g02@aS7{Q!&^+23st'O!wz8!&[z-7|!v-&!we6!sN0}!wf2!sC,3S7~!wg/!s@/80O2S81O2S82O2S83O2g02A<Q7{Q7|Q83g02CP!xC&3st'Q7zp,2PTf0Q2wg02EZg02G@!uE&1O2!t$$f>O8!si$qQ82f:!s1$}Q81!%@]I!sr&!%@^$g02Hc!tP7!&0w$!&NJ+g02JmO4g02LS!t^32f1f0f9!s-%O3O;!x@$!$/{07}e!tw$~Q80!$00I!tw,G!tw$N:!tw8!tR/5!tR+:p!#U:47~e!#U>&!&YO;1Q1O!tI-1QO3Q5Qg02PEf3f2f1!#MB%!zf%Df3!{-'S84!s9$Ef2p,2r0!%&a'sQ84O1Q1q!#:b$!sb-4!sb,5!sb&3!sb45!{y&!t}9!&MP-6Q5SO!yz%RYS86!zR5f5f4O5f0!tQ,5!tQ,!#QS$Ef4!tQ1!sM$6!sM,8!sM&5!sM&Q!t787f6O5S89!#U,%Df8!sh,:Q2W!&7S+1D!uU>0!wT2PQ1Ef9O2O!#S~$Ef:!tT@2f;O5!#36,!#4:'!t?;!tb'!tC-S8;!tF&8O2S8<!tI+9!tI'2WQ1E!s3$!yq28;!yV'!tm8!t;%f2!tq$137!tq,20!sm3P!t1'!ur'2=Q2>!s8%!$/i%7{g02TPS8=g02V1g02VjQ!&Hd,Q!&H_,Q!&HZ-4S8>!t_&!&Q0%4!#Bh&1Q!&'h%!&QG$O2S8?Q1Fg02XUS8@g02Z>S8Ag02[gS8B!uS'!xX$2S8Cf!$:V$]QS8Df!${_$8EQ11g02_:S8FQ!tH&!&RU%f3O2S8GQ2`Q5Eg02`^S8Hf2O1Q2nQ5EO1S8IO3S8JO4Q!#N?'!#No'1YQ1aO1S8K!tx%L!$&n'8M!s/%i3:1v!w,$:i3;1o!s1$;Q7{Q3!$:J&2ZQ3MO2S8N!uw&!t3%0O2S8OQ1S!%\&$!t/%P!#:m%5Fg02bJ!uC+5G!uF'1O2S8QO1S8RO3Q3p!u;&SO3O1S8T!td'<1i!tY$<S8UO2!#NLNp,2ZFf6O1!t|+!tF$!#c8'2Z!#G`&!$~$,1!#F'$PQ5EQ8HQ1TO!tv$V!#<J-27S8!#Nq$!%[kT!#W_D!$nK+8X!#K7+r!%Z7GS!wV&Q3z!#H~-!w_$x!#H8$!$J?$Ei3=2ZFpB213=!s8$G!#GW@Q7{Q8NQ8U!#]ha!wZ$9O1Q8W!#W+/!#R4'6X!#]G1!#Qd2\!#Q@+]!$yO0!%`0Y!#Yu95!$q/B!$X{%bO2S8YQ3iQ!$q/'!#]Wb!$ws$kQ4`O3S8ZQ3iQ8Y!#Q:I!yK/!t3?!s}%!&<%+!#QdV!#\711f3Q1ef2!$p&'eQ7Jf3O!#\9&!s:'k!&D_0!#PkB!#[<&!#[%,!#PR$`p,2X!%hp%!$Qv$E!{7-!#[0T1WQ8PQ2WQ5FQ8VQ5F!#4r'Q1GQ5EQ5Ff0!~z%!#5K$[!%W=$cG!#5=$dFQ8>g02eJS8\Q3t!#5C,2O2!#g_$Y!%#5$3Q1l!s[%f4!&mo$2g6g02h=!s4&i<g02iZQ!so+8G!sg$39g02j7!&o0$!s{&8Sn!#PU&20000Q8Si3>3segn10!#rb%21113>00!s8/012901Q!#6q$pB013;!ue&8V!s<$S8]g02k5S8^!v2-GQ5Ep-0f0Q3Qg02kQS8_!s}$3;!s}%!#Q~+vQ4EQ8Sf0O6Q8_g02knQ8_f!#44&P!sK$UQ1sQ8]O1e!#7+$8RO1!#3-$2Q8Q!#8@T8O1Q8!#_?-!#7L1!&7dE`!#7cX!$d2-8`!#]lA`Q3mQ4a!#395!tLWkQ3iQ8Z!#^bG8Z!$=X+3kQ4a!$=P,!~bOS8a!~\/!#AF&f2O2S8b!#GJ%ef1Q7!&QK%7J!$bw$!#uy%!~T;S8c!#?1$f9!|K$8O4!~<4!#:MAO3O6Q8Tei3?2Hi!{B$?!s+$<O4!#CI'8?Q8EQ8^g02lMS8dQ8CQ8dQ1FQ8@Q8Af0f4O2Q8Df3O1O3i3@1s!sj$@f0Q8B!#N/&!#CV%eg02n5S8f!zZ'O6!sp+Q8ef3!sq%2!~[$8^Q1GQ8d!#H3'8dQ1IQ1!&rV&8dO4Q!'-X-8dO!#M$%g030E!#LE+!sm+!t9&g031mS8gQ8dQ8dg032HS8h!sJ$g032dS8if0O5f5!t]%4!$xH$013;f0Q3p!sO$p,3FRs!u60!sv&Q!sq&Q8i!sS'O5!vD0Q8^!sZ'i!t3%@!sm%f0Q8Df5!vh%A1c!tC$A!s<$Q1T!tl$4K!sF$!tF+!s?%!tu+!s=2!s|%!sE$7!sE%1Q!#G\49!#un$5EQ8H!~x%I!{T$!%'1,!#G:$!zM'!#NT$!tM15!tM68Df6O1O3g036I!u\$W!sE$@Q1Wf!sl$Ti3B4hintn0113A!#6q%3:1013B!#5u%!st-7O1f0!us%1WQ1Tf7!#Me%!s3$8!%D_-Tf9!y[&WQ1T!}4&!ur5<O2S8j!uu,0!uu0!#I%%!uu+i3C1z!w\$C!t%1!um30!w4==!w4-!sV&IO3S8k!#K[,!$B0%SQ1T!tJ&S8lO2i3D2HcpB113D!tT$:!tH4!#H\$3Q7{!tI/8jQ!t-$8lQ7{!t1&8j!#4+&Q1gQ8jg036fS8mg037F!tm$kO2S8nO1S8oO2!#LE%pg037fS8qg038ES8rf0Q8nO2S8!#L9'38]S8t!#L<0!us'>O2S8uQ8mf!#=1&3g03:<S8v!tA%f1O3S8w!#`5/<S8x!#LEVC!#Gi1!#rt2WQ7C!#~:3!#Gq6!#Gf'!#;[Y8`!#Gg:4O6!#F,l!#<M$!#;#'!#F'O!#E}-1Q3z!#z|,!$'S&TQ4h!#Ei3!#:50Zf0Q1SfD!#RB$!s-$x!&H$&5!#:>R!{&$pQ8x!xh/g03:Z!zr'uQ8m!&Qu'1S8yO2S8z!zh$!sI,!#D}&2S8{!sA%3<!u`'eQ1Wf!#Be$?!s4%Q1Wg03;EQ1e!#hS$!#h-%>!sK&8zQ8{g03;c!sj'!s%/g!sv0!s19g!zL'w!t:%<!'0c'3<l!#>:$0O2O4O2i3E1m!~F$E!sc$=!uh$u!&kv%8uO2Q8y!uV'g03=PS8|Q8q!t_,8mQ8m!tW:8q!so'm!%|]$!s>&!vn&!s~'!&ps&!vd,}O<OBQ3MQ3M!&mQ&MO2O<!#RHZF!}]'!$&Q2!$0z2X!$1>-!}f;!$0T/2Q6^!#},-]f4!#Rk|6!#RkB!#FM$!#Q\'!#{rEj!#S&h8Y!$^|%d!#S#q!t0%8Z!&6c,!y;&~!t@%!#SB1!#~&YZi3F4__p!#rp$F!yA611f4Q!#Gv%f6Q1ef4!#Sh,1gf2f4!#}T$Q4i!~z&4j!u#,!#St<!#Sz<!#}g$ZpB113F!#T-%eQ1TfGO!$]50LfGp,1xfEfm!#T<,:!#5f3!#T<G!#I^%!#5z&8peQ8qQ8s!s+&!#QR%!#<m9@O2S90!#<m/Q!#<[%13?f1Q8rQ4O!#=g$91Q2!#5+%!sb$?O2S92!s7$!#UE/!#aM'0O1O1Q8[g03>5S93Q8>!s='2!#SY30Q!#af$013C!#VM0!#VJ28[Q!sr'Q9!ssD;Q2w!ss%!#sd%!s]$2O1!#S6&@Q9!#?178Q9!%f2&8oO2S94Q3<!#6K%8rQ8mQ1Sg03?`S95Q4OQ1T!#5p&TO2Q8nQ8o!#6N&oO2O<f3O4Q94!#5e0g03@BS96Q8!'-g$!t<'!#@J4H!#TO$8aQ!#OO'I!wM$G!#OO6i3G5cstr1!s;$!#<F/i3H3Hi0!s?$!ye%!#Ok41gQ92!u?$g03@g!vN%6!yb;92Q8m!&gY%O1O3S97!wF$e!sW&97Q!#CT&Q4OO3O3e!wa$?!za$rQ4N!#H4$n!#CZ88!sJ&4O1!&hi+!w`$gQ8m!&'H$!}m+!#3x+98!wv5Q95!sp'!{-$f0!sW,!#;4$S99!s{&O1Q!#<'$!#<-'4N!#<-%99g03AHf4!tN'!#;~'4!uz$<!#;z38}!xo'8Q96!$M/$!x[%m!$M`%!#F9AJ!#F9-!#Z;3!#;05!s<'3Y!#F--O4!#F<O!#E3D!$q6'!#:7e6aQ!#8u$mQ8~!s}3!#<R93O6!#9<I!#FO&8O!yR%f!yM8f3!#879Z!#PX$!#6J=KO!{n%N!&/7%!#6L%!{`+!s>%3O3Q8mf;O1f5f6!#ZC:3!#G13!}b7p!#ZA,f0O1n0112=0102011112=f0!#c&%!#Zf-!#MMY!z44!y]&!y[,!#a7[3q!#_iG!#rI%c!x4$KO2!#Am,!xl9Q8lf0!w#9!#^D=4!vJ$Df:f1f5O7f:f!&T:&T!y_$P!vt%!#ea+!w+'2Un2002!#W]$010101!#Zh16!#U\<8!#Yj-7!#Vs/!#?'$!%T0$f7!#Yq1!t{$A!#Yg&1f0Q2w!#UX$!t<$2!ty&U!uw$D!s+1013Di3I2Ho!s2$I!s+$!$-g$;!#X>%=Q!#}b,!';I-!#}i4!';~/O2Q!#{k&pB1!s|$113;O2e!s}1Q1U!$#[&1hQ1f!s3&O1S9:!t279:!t&%E!vd4!sp,!#am$JO4Q!#}I+!tY9!$%|<!sq%5!#:G$7!s+$8f:f0f1f8O!$&2$U!s<&9f0f7O!$>P$U!$?JBf!u`$!$0X$7O!$0X>5!&As54O2!$1A-8!sg@6!sg65O2O3Q!$/m$sQ8:!sg@9!sg08<O3g03Al!$>:0!$/C+:f9Q8ff:O1f<f:!v5&4!vK'i3J2NE!vQ$J!vC60!vC-!|o$!sD-21100!$Bg$!zx$;!w[/!sX$!{l%9Q80eO4!s$'i3K5Hconc!s[$Ki3L3S!$EF%Li3M3GR!s3%M!$DFDN3A!sS&N!sSEO3GL!sS%O!sSEP3CX!sS%P!sSC!sL$!$FC?!$G}$Q3MR!#C~$Qi3R5ATOPR!s5$Ri3S2L!#9V$Si3T3RI3!s3$Ti3U3RI2!s3$Ui3V3RI!sh%Vi3W2RI!s2$Wi3X2WG!tU$Xi3Y2WA!s2$Y!ta'1!$jO;Z2DJ!sR$Z!sRE[2WR!sR$[!sRE\2RS!sR$\!v5+1!v5;]2S!$I~$]i3^2G!t2%^!whE_2A!sR%_!sRE`2GL!sR$`!sREa2CX!sR$a!sREb2WF!sR$b!xmCo").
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
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (Hconc : forall q, (fun q => q <> rid) (fst q) -> conc st' q = conc st q) by (intros q Hq; apply rdr_conc; exact Hq).
  destruct (WR rid r Hr) as (B0 & _ & RL0 & BC & RFr). atop_facts.
  assert (OTHER : forall q rq, (s_regions st) !! q = Some rq -> q <> rid ->
            r_base rq + round_up_pg (r_len rq) <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= lr_lo rq)
    by (intros q rq Hq NE; exact (DJ q rq rid r Hq Hr NE)).
  split; [|split; [|split; [|split; [|split]]]].
  - (* [comment removed for export] *)
    split; [exact RS|]. split; [|split; [|split]].
    + intros q rq Hq. destruct (rdr_lookup_inv q rq Hq) as [_ H]. exact (WR q rq H).
    + intros q1 r1 q2 r2 H1 H2 NE. destruct (rdr_lookup_inv _ _ H1) as [_ H1']. destruct (rdr_lookup_inv _ _ H2) as [_ H2']. exact (DJ _ _ _ _ H1' H2' NE).
    + intros a ar Ha. destruct (WA a ar Ha) as (ra & Hra & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct (P9 a ar Ha) as [Pa _].
      exists ra. rewrite rdr_lookup_old by exact Pa. auto.
    + intros b gh Hb. destruct (WG b gh Hb) as (rb & Hrb & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10). destruct (P10 b gh Hb) as [Pb _].
      exists rb. rewrite rdr_lookup_old by exact Pb. auto.
  - (* [comment removed for export] *)
    eapply (rmrep_ctx_extP st st' _ PT Hconc eq_refl).
    destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r).
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x22000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x22000 \/ 0x95000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
    { destruct (Z.eq_dec (round_up_pg (r_len r)) 0); [right; lia| left; apply rreserved_disjoint2; [exact RFr| lia]]. }
    assert (AGC : agree_on m m' RLIBC 0x418).
    { intros a Ha. unfold RLIBC in Ha. apply AG; [lia| lia| right; left; unfold RLIBC; lia]. }
    unfold RLIBC, RCTX in *.
    split; [|split; [|split; [|split; [|split]]]].
    + eapply rrw_cells_agree; [exact C1|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C2|]. rewrite L1. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C3|]. rewrite L2. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C4|]. rewrite L3. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C5|]. rewrite L4. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact C6|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r).
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x22000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x22000 \/ 0x95000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
    { destruct (Z.eq_dec (round_up_pg (r_len r)) 0); [right; lia| left; apply rreserved_disjoint2; [exact RFr| lia]]. }
    unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RLIBC, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]].
    + eapply rrw_cells_agree; [exact G1|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|left; lia].
    + eapply rrw_cells_agree; [exact G2|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; left; lia].
    + eapply rrw_cells_agree; [exact G3|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; left; lia].
    + eapply rrw_cells_agree; [exact G4|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; right; left; lia].
    + eapply rrw_cells_agree; [exact G5|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; right; right; left; lia].
  - intros a ar Ha. cbn [s_areas drop_region set_shadow set_regions] in Ha.
    eapply (rarea_rep_extP st st' _ PT Hconc eq_refl); [exact Ha|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). atop_facts.
    assert (NE : fst a <> rid) by (destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _); exact (proj1 (P9 a ar Ha))).
    pose proof (OTHER _ _ Hra NE). pose proof (lr_lo_ge r). pose proof (lr_lo_ge ra).
    assert (AGA : agree_on m m' (conc st a) 4096).
    { intros a0 Ha0. apply AG; [lia| lia|]. right; right; right; right. exists (fst a), ra. split; [exact Hra|]. lia. }
    destruct (AR a ar Ha) as (A1 & A2 & A3). split; [|split].
    + eapply rrw_cells_agree; [exact A1|]. eapply agree_on_sub; [exact AGA| lia| cbn; lia].
    + intros k0 Hk0. eapply rrw_cells_agree; [apply A2; exact Hk0|]. unfold meta_cells. cbn [cells_size csize Nat.add length].
      unfold AREA_HDR, META_SIZE, NSLOTS in *. eapply agree_on_sub; [exact AGA| lia| lia].
    + eapply rrw_cells_agree; [exact A3|]. eapply agree_on_sub; [exact AGA| lia| cbn; lia].
  - intros b gh Hb. cbn [s_groups drop_region set_shadow set_regions] in Hb.
    eapply (rgroup_rep_extP st st' _ PT Hconc); [exact Hb|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
    assert (NE : fst b <> rid) by (destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10); exact (proj1 (P10 b gh Hb))).
    pose proof (OTHER _ _ Hrb NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rb Kb). atop_facts.
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. intros a0 Ha0. cbn in Ha0. apply AG; [lia| lia|].
    right; right; right; right. exists (fst b), rb. split; [exact Hrb|]. lia.
  - intros q rq Hq Hk. destruct (rdr_lookup_inv q rq Hq) as [NE H].
    eapply rshadow_rep_ext; [apply rdr_shadow; exact NE|].
    destruct (WR q rq H) as (Bq & _ & _ & BCq & _). atop_facts.
    pose proof (OTHER _ _ H NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rq Hk).
    assert (AGR : agree_on m m' (r_base rq) (round_up_pg (r_len rq))).
    { intros a0 Ha0. apply AG; [lia| lia|]. right; right; right; right. exists q, rq. split; [exact H|]. lia. }
    destruct (SH q rq H Hk) as [HWr HB]. split.
    + eapply rwr_at_agree; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply rbytes_at_agree; [exact Bt|]. cbn. eapply agree_on_sub; [exact AGR| lia| lia].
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W9. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06. Import MM06. Import MM06.ASlot_W18. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM01. Import MM01. Import MM01.ASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I.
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
  /\ (r_base r + round_up_pg (r_len r) <= 0x14000 \/ 0x22000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x22000 \/ 0x23000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x23000 \/ 0x95000 <= r_base r).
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
  0x10000 <= a < 0x95000 -> RCTX <= a < RCTX + 928 \/ 0x7425c <= a < 0x74260.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf. Import MM08.F_malloc_join.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. Import PM22. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RF_malloc_enf. Import PM02. Import PM02.RAllocSlot_iface.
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
              F (Z_to_bv 64 0x1b458) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).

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
  0x22000 <= a < 0x95000 -> RCTX <= a < RCTX + 928 \/ 0x7425c <= a < 0x74260.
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
