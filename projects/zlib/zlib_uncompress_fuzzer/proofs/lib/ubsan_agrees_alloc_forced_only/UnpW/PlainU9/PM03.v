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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM01.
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require RF_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM03 () := KReplay.lz_vm "#%CKC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW7PlainU9:RM!sG$Rep5rmrepI47Corelib4Init5Logic3and00!tY~!tY2;rregions_wf!tD~!tD29!uw$_ctx!tB~!tB2=!tB%globals!w$~!w$4!tF$area!tD~!tD3<!ud&roup!tE~!tE:shadow!tE~!tE28rstatics!|b,7Numbers7BinNums1N00I9!t_tSpec6!tV%6!|X%00!~782eq!s@49Datatypes6opt!sb$C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!u]%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!v9~oc9s_!#3m%K!uxC1C56Stdlib6ZArith6BinInt1Z2ltK!xM=Z01!u:~!xM$_base!yx>Z00!u3<6modulo!u7@2!sD=8positive!sKI3!vc>e!vE~loc5r_len!tN<3add!tO~loc;round_up_pg!t8u3Lib8RunConst4ATOP!~2<4bool00!ud~!ud$anges_free!#85~!#852ef_reservedK!uwA1C!#@v7not!#5~8or00C;!u@x!vR&4MM159!#Bl+lr_lo!x5=prod!#92~!ta$area!yB~!yB$4aptr!#8n'decidable;prod_!#94%!#9M2Z!#9M;>!s]$!#9P3!#9n,Z!sD-!uO~oc7s!#B=$!#<g9x00C!xL;3fst!sC=snd!xf~loc5rkind!xg~!xg$6r_kindK!uA~!uA+3!|7~loc4ghdr!vN~!vN$8s!#G_&=!#6P~94PM03=!#6U%Kit_A27CANSEC1:DROPREGION8rdr_conc!~|~loc4!t1y6Common7RunDraw:atop_range!#@WF1K!#937and01!wc~!wcM>rdr!#Gi%_inv!#<qy!wi&:!s,%Tree7optr_in!y&~loc@c_free_meta_hea!#CA~loc3ctx!t0~loc<c_avail!uH$!vZ~!vZ%!vU$are!vZ~!vZ+!t=0tail!t=~locB!vg/!#X'%!#:b~c6active!#9T~oc8brkstate!#9X~lloc5c_brk!#@>74Tru!tN~!tN%6m_prev!|{~loc<get!y6%rec!uF~!uF%next!w{~loc5m_mem!{M~!{M$!u?~!u?'6g!w]$K!#GU:!#Nq88eq_ind_r!#<g~!#<gWoldC<!tb~!tb@>!#iB'_extP!vs:q01!#G?~oc4mctx!#3=v3Lib4Step8rw_cellsC4ELinuxProcessSemantics?!s<23Run<run_segment!#hV~!wk%Img5psegsC8!t8s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!#[o~!#[o04RCTX!t=~!t=2?rctx_head!zh&!{tx3Arr6u64arr!#]?~!#]?37!#A9$s!tC~!tC56usage!vh~5u8!vg~!vg8:unmap_seq!vj~!vj68bounces!tD~!tD6>ctx_tail!{z%!#co;3nat!#^h=6length!sF,5Lists7ListDef3seqK!t%@1!sEA2C4!#mJ%!t#%4List:!tC%_seqI!#by%9bitvector;definitions2bv00!#pl=N02!u0<map!wW~!wW52pw!#s-<of_nat!v&?!t}~!t}9wz!#G~~oc5usage!uJ~!uJ6b8!uJ~loc9!#3i'!t6~loc7!#3Y%!#3X~!#3X4!#va,_!x$~!x$78lr_lo_ge!|Q=!#np$!#5>16Specif7sum!#w>$!#Hw8or!#47,9micromega;ZifyClasses7rew_iff!sMB5mkrel!#M`77iff_sym!u934Znat5Nat2Z7inj!t3$!sI=9is_nonneg!#w$<list02I!tx5:ZM!u',!t$$!x#$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#9:-!$%w53!t6K2!u\N1!v|B1I!sFA!vp76VarMap1!wb9!sD,!sb75Tauto8GFormula08I!ukC7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L1!x{>5PExpr!z@F3Op2!spG!xT>!ur$!sF=!$4#&2!v{<8B!uI&C!z4@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#5F;1!#7fy!#Y2,22!#Nc&_fpCr!$+h&_disjoint2!|2@3!sD@!z4G7!y>I3!sMI5!#f675False!$HJ~!$HJ25RLIBC!#;N;>pow_po!#8s&!$6Q<po!#Ef<:pow!sg&!~|<:comparison!$:`=7!sL%e!wuF5!}fE3!sIE7!t8F6!sJF3!x@~!x@26RMLOCK!$Fw~!$Fw1RGOT_SSP!tA~!tA2:RSSP_GUARD!#Dg~!#Dg$3;!s2%Kit_B8!s\$_on!#gS~!#gS@?r!#ds&!sq%!ux~!ux&4<!tV/<!uy'_sub!#Zrx5Cells:!u[%size!#GNA;!#Gu%_rev!#n68!sC%fl!soB6mkapp!#I4B3inj!sI68ZifyInst7Inj_Z_Z!#ITDapp!y_~!y_B=r!#b_$!y]&!#8&;mul!#6$D5!u>~!u>B<ru8!u=+I!zO~4cell00K!t1~!t1%2!$[a~!$[a1RNEED_LOCKS!uO~!uO&4!#qu~!#qu&:RPAGE_SIZE!uH~!uH&1!#5Xx!$OF'3CAN!#3NA9and_morph!#54Beq_iff!#{-~!#{-Barea_rep_extP!#zl~oc4met!$L>~!s>$7s_met!$e+~!$e+2:!vb%conc!tC~!tC29!x#+!#4H~!#4H1!tB%lr_lo!#=k75proj1!{Z69SatDivModCZ_mod!#KC%!#L3B4of_!|zDnot!|z&!#_<63N!#_]A3N!#_[-!#LW<div_mod!#='<div!sC<=mod_pos_bound!sMAneg!sM25!#@[$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#U~7!$9K$!#6-y9LiaTuning9zify_done!#7@~nst6SECRET!#3f~oc8a_nslot!$@h~loc6NSLOTS!uB~loc8AREA_HDR!#pE~oc9META_SIZE!#~O~!#~O4meta!$+az!#:v/aadd!#@g~!#@g$5!$d/~!$d/4zeros!#K,5!#jq:3!#=n~oc7m!$Jz$!t4~!t4%freed!w1~!w159!zg$wor!$@?~!$@?A?rgroup!#D8'!#?<~!#?<2!tH%!#Av~!#Av4:!uf,!xZ~!xZ5;!#{0%roup!#A-<landC!$/A?;bv_unsigne!$VB~loc<g_!$9Y$_id!%0h~!%0h1;r!%+^$!#Fa~!#Fa4?!tD-_ext!$LD~!$LDK:rdr!%/d&!#9\w3Mem5wr_at!#Og~oc7cellva!${F~!s>$9cell_r!$_E~!s>$:get!w_&K!vW~!vW-1!xo}8bytes_at!#an~!#anB!zC$!sn%!#;R~!#;RB!v%'!sq%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RMallocKit_A2.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Export MM14.MallocKit_A2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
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
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (RI : forall b n, In (b, n) ref_reserved -> x + L <= b \/ b + n <= x).
  { intros b n HI. apply (ranges_free_In _ _ _ _ _ RF). unfold live_ranges. apply in_or_app. left. rewrite (rstatics_reserved _ RS). exact HI. }
  pose proof (RI _ _ ltac:(left; reflexivity)) as RI1. pose proof (RI _ _ ltac:(right; right; left; reflexivity)) as RI2.
  pose proof (RI _ _ ltac:(right; right; right; left; reflexivity)) as RI3.
  pose proof (round_up_pg_ge len) as LG. fold L in LG. atop_facts.
  (* [comment removed for export] *)
  assert (MR1 : rmrep st m').
  { eapply rmrep_agree; [exact MR| | | | | | |].
    - intros a Ha. apply AG; unfold RMLOCK in *; lia.
    - intros a Ha. apply AG; unfold RLIBC in *; lia.
    - intros a Ha. apply AG; unfold RGOT_SSP in *; lia.
    - intros a Ha. apply AG; unfold RSSP_GUARD in *; lia.
    - intros a ar Ha a0 Ha0.
      destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
      pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (rnr_old_disjoint _ _ Hra).
      atop_facts. apply AG; lia.
    - intros b gh Hb a0 Ha0.
      destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
      pose proof (lr_lo_group rb Kb). pose proof (rnr_old_disjoint _ _ Hrb). atop_facts. apply AG; lia.
    - intros q r Hq Hk a0 Ha0. destruct (WR q r Hq) as (B0 & _ & _ & BC & _). atop_facts.
      pose proof (lr_lo_group r Hk). pose proof (rnr_old_disjoint _ _ Hq). apply AG; lia. }
  pose proof MR1 as (_ & CX1 & GL1 & AR1 & GR1 & SH1).
  assert (Hconc : forall q, (fun r => r <> rid) (fst q) -> conc st' q = conc st q) by (intros q Hq; apply rnr_conc; exact Hq).
  split; [exact rnr_regions_wf|]. split; [|split; [exact GL1|split; [|split]]].
  - eapply (rmrep_ctx_extP st st' _ PT Hconc eq_refl). exact CX1.
  - intros a ar Ha. eapply (rarea_rep_extP st st' _ PT Hconc eq_refl); [exact Ha|]. exact (AR1 a ar Ha).
  - intros b gh Hb. eapply (rgroup_rep_extP st st' _ PT Hconc); [exact Hb|]. exact (GR1 b gh Hb).
  - intros q r Hq Hk. destruct (rnr_lookup_inv q r Hq) as [[-> ->]|[NE H]].
    + (* [comment removed for export] *)
      cbn [r_kind r0] in Hk. unfold rshadow_rep. cbn [r_base r_len r0]. fold L.
      split.
      * split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite (ZF Hk) by lia. discriminate.
      * intros o v Ho Hc. rewrite rnr_shadow in Hc. unfold get_shadow in Hc. fold rid in Hc. rewrite FRs in Hc. cbn [default from_option id] in Hc.
        rewrite cell_read_shadow0 in Hc. inversion Hc; subst v. split; [|lia].
        split; [lia|]. split; [cbn; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia]. cbn [nth_error].
        unfold mrd. rewrite Z.add_0_r. rewrite (ZF Hk) by lia. reflexivity.
    + eapply rshadow_rep_ext; [apply rnr_shadow|]. exact (SH1 q r H Hk).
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
  ltac2:(KReplay.run1z (kr_t_PM03 ()) [] "#/Agp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4p,2MRg0000S10p,4RCa1p,2rcp,2stp,1mO4g001`S11g002;S12!sM4O3S13Q!sG$41S14!sn:S15!sK%5eS16!sK11mO3S17!sF%7]S18!sk<9!sK%9SS1:!sK,!sF&3S1;g00;JS1<!sC7=O2S1>O2S1?O2S1@O2S1AQ!uq33st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!vU'=AS1C!vv8D!sG%?4S1Eg00?RS1Fg00A9S1Gg00ASS1HQ1FO1g00B5S1IQ1EQ!sI$BIS1JQ!s\$B]S1Kg00C6S1LQ1FO4S1Mg00CTS1N!sW$KQ!s?+Of1g00CmS1P!tT%1O6g00EUS1QQ1Ff0O2S1RO3S1S!tj%F7S1Tg00FSS1Ug00G1S1Vf1O1O2S1W!up$Gg00HVS1Xg00I4S1YQ!sH%g00ITS1Zg00J2S1[Q!s%Cg00JWS1\O1O1S1]O1S1^O1S1_O1S1`O1S1a!sA%bO1!s$%S1cO1S1dO2Q1UO3S1e!u+%K<S1fQ!u#$KXS1g!u#%!t|$fg00M<S1h!tt,MYS1iQ!sL&1S1jO2g00OCS1k!wv$!uc%l!u`%PgS1mg00QGS1ng00S1S1o!xL&O1!s{&Q1jO3g00ThS1pO3O2!s$%S1qpB1000i201rpB1120i213rid!s3$1S1r!ts$EQ1F!s+'GQ!xs&Q!xn'Q1MQ1Of3Q!x3-Q!x-%!t3$sO3S1t!s`>2!s`6!uZ$uO3S1vg00UHS1w!sh$Ef5f3O3O1S1xg00UaS1yQ1fQ!v_%5O1Q!vZ%5!vZ%zO2S1{g00V;S1|f3!w>%!sU'3!sU+3!sU%}O2S1~Q1|!sf$2O2!v>%S20!s/%!vM'22r2!vA$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S21!xz%Wn!ur$XO2S22g00XNS23!v;&2!t_$IQ22Q23Q1Jg00Z3S24g00[V!|J'Xg00\4S25O4S26g00\M!|e-XQ25g00\nO6S27Q23O4S28Q1NQ24Q26Q!s:+9!}1$]LS2:!wB023!}+$2;O3S2<g00_2S2=!ws$F!|n%!x5:g00_LS2>!uU%f3O3S2?!xH1RO3S2!#4v$!{u&_iS2A!sX/BO2S2C!sI'hQ2BQ!|^%!wm$0!wm$2DO2S2E!t\'XQ1Y!sN,UO3S2!tx%w!|1%`FS2Gg00alS2Hf0!|r$cQS2IO3S2JO1S2K!t;$|f0O1!y0&0O1Q!tZ%L!|<'O2S2MO2pB012!v@$N!x|'62a!|L%6i271a!s1$7S2OQ!xO$e7S2P!xO'P!xO,PQ1J!w[-PO4S2Q!wo1!s:$R!wo$f\S2S!wo1P!wo%TO3S2UQ!wj/!w&%2J!s+$!vk2ZQ1_O1S2VO2Q!vg%W!vd0!s?$!vd%X!um'Y!um/Z!um'82gh!ub$8i291b!s1$9S2[O2S2\O2S2]O2S2^!#9|%DQ2^!tX$rQ2]!s:&!s1%1Q21Q2\!s:%!s1&1Q2OQ2[!s:&!s1$22Q!~b'Q!y|+0O3S2_p,3ridO3!xI$hCf1f0O2i2:2Hq!u-$:i2;1!s1%;!sn$E!sq+f0!sc,!sG%S2`Q2_O!yr&g00jQS2a!#=?$f1O2Q2a!wN$f1O2O3!~v+12;f:!sr%p,1rp,2HrO3!uh$TQ1UQ1Vp,1rO1O2S2b!zy0!s@'!{#/c!|3+Q1g!s_,d!x:,!s\,i!sI,1S2eO2S2fQ!#8z-2g!t;$mQ1nQ!#8k0!si&2eO3Q1pO3S2hO2S2iO2S2jO2S2k!#:E$2bQ2k!wS&!s1%1Q2cQ2j!s:&!s1%1Q2dQ2i!s:&!s1%1Q2gQ2h!s:&gQ2hg00l4!tk&!uE'ZQ!#<~E!s%Dg00m`S2lQ!s%81[Q!sA;!sS6!#>4$2m!s,%n!s,%o!#>#&!#>/'2p!s93!s$U!wr1q!v/$!s8'!v9k!ue@!u:fS2rO2O2!#8^&S!|n,2!|n,S2sfLf3!s9'p,1rf1!|7$f0O7i2<2NE!}:$<!}l'=2r!}m%=!}s&!t-+2sQ!#>7-2!#=`'2!t_$2Q1|!|E'Q1fQ2fQ1|!sB$!#=k'!}p-=!}v%g00nES2tQ!#K>23st'!~&&4!#I4<2u!sH$!#K412m'O3S2v!sB$8!sd>w!sH$!#K,+!sC,3S2xQ!#K&,!s@0yO2S2zO2S2{O2S2|O2Q2tQ!#IX2!u8-!#CMA1Q1P!sV&!#=J+}Q!#DY&!#DT$!#DM%2~!sx-!#DMG!s~,sO3S30!#DDC!sW,uO3S31Q!#Bi0!#Bc$!#B[$!#BU$!#BM%3!#4f$!#B#$!#B;528Q29f1Q2:!t2-2;O3S33Q!#@~GQ!#@l%!vI134Q!#>d-!tt-6!#>V%35!#>=&!#>Q52QQ2Rf1Q2S!te/TO3S36!te034Q!#=,-!t6-8!#<w%37O2S38O2S39O2fQQ2tQ2~Q39!u;&2}g00n`S3:f2f1f0!y5%2sQ1v!#Kb%!}y'3!}y-3;Q1tQ!#:t,!#Gz&!#:o/!#H$$!#:m&Q!#:j,!sU-fQ1~!#5R-!#:C:!ss%}!#:A%!#Bk&f0!to,5!to,!yg>6!#K,55O2O3S3<fUf7f6f0O3i2>1H!vu$>i2?2_!s2%?!#?:$n2001000010120!s#%pB2127!#4`$!#4Z/2tQ32Q38!|/030Q31Q1xQ3:f6f5f2!v=&!uA'6!w2/=Q3<!wR27!uaH7!ua66!ua%>!#66/7!#66'7O1O1S3?O2S3@!#Lp'!sP${Q1|!sF$!w=29!tz/A!t]>:!t]69!t]%BQ3:f9f8f6!v#%!sn@9!sn68O2O3!vC2:!vC-3B!ug0<!ug+<!ug%CO2S3DQ1|f:!#P'0:!sP+:!#9I'!s[$!u|2<!wXH=!u16<O2O3fZf@f?f>f=f5f0f:O7i2@3H2'!y\$@!z<80!z<3i2A3H1!sY%A!sY<1!zo4<i2B2H!#3L$Bi2C2H!#G'$C!s+$2i2D2q!sD%D!s+$4i2E2q!sJ%E!{G$5Q37!#6Q%33fH!#3Q'2N!#6DJ!#IA&4O3!#P<43E!#3C+!#P7'4O3S3FO2S3G!sD'hQ3F!#3w$2DO2S3H!#4?/!sB'1UO3S3IQ11Q!#OZ9!s}%J!#OZ+!#6a&!uDS5O3!#8l6K!uE65O3S3LO2S3M!uE-L!uE,!uB1L!#6W0!u?;!#Qn,!u<,!zx%!u:K6!wX8N!u966O3S3OO2S3P!u9-O!wX/Q!u<1O!wX/R!u??!s}$S!uB/!u5J7!u53uO3S3T!u567O3S3UO2S3V!u5-U!tq&jO2S3W!u51U!u5/X!sB$!~n$2GQ2Hf1O1Q2IO3S3YO1S3Z!uO&1!uO+1O1Q!t?%[!uM-!yyR9O3S3\!y|7]!uZ6!sT$^O2S3_!uZ-^!y|;^!y|I^!y|=!u7<!u&&!#5b03O2S3`O3S3a!u36:O3S3bO2S3c!u3-b!#[a-4!#7u$dO2S3e!uB1b!ws/f!ws34!ws+gO1S3h!u_&4!u_+4O1Q!tK%i!u`-,2PTQ11g0114S3jQ2`g012eg014TS3k!uV'1O2S3lQ11Q!sJ'66Q!sE2m!sE/7a!sE3n!sE/9P!sE3o!sE/;?!sE3p!uf$X!sH+=0S3q!#Wg$0O2O2i2F2scpB112FS3r!uI%>US3sp-0g01@>!sx/S3tg01AbS3uQ3uQ2`f1O1i2G1xi2H3offn0112G000300002012112H!yY$4!tw/B>S3vg01CcS3w!t]+S3x!#DM&!sO'ENS3yQ!s>&!s;'G3S3z!s;&!u;%I1g!u:$IS3{Q!#Ip'2<!s2$`!|C,2O3S3|O1S3}!st+HWS3~!#m[%4!#I'7!#Hl&U!th$!s`,J<S41!s`'2!#HU6!|-1O2O2S4!#@w$!y'%!xj%!xQ%!x8%!ww$!wO$Q!wJ$Q3tQ!w4%!#?Y'1!#?Y+!w69S4!w3%!v%4!#_$'3|!#CC,45Q!un9S46!uq045Q!u]9S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?!#5=R>!#<874!#gm+!#3,+>O3S4AO2S4B!sD'hQ4A!~]$S4C!#5=4!sB&!~y%4DQ!#5@<4AO!#5@:3lQ4?!x;&4>!uUSB!uU9!#A-6BO3S4FO2S4!#A-,4!#@j$S4H!uU6!#A--4!#A->4F!uU=!uL$!zd%4=!uUSF!uU9J!uU6FO3S4KO2S4L!uU-K!#:@9!s?'!uR%M!uR?K!uR=!uI$!}2%4<!uRSJ!uR9!#AW6JO3S4OO2S4!#AW,4O!uR;O!#<lG4O!uO=!uF$!#3U$4;!uOSN!uO9Q!uO6NO3S4RO2S4S!uO-R!uO;R!uOIR!uO=!uF$!#5x$4:!uOSR!uO9!#DB6!s?$UO2S4!#DB,4U!uO;U!uOIU!uO=!uF$11Q44Q49!uOSV!uO9W!uO6VO3S4XO2S4Y!uO-X!uO;X!uOIX!uO<!uF%!#:+$48!uOSZO3S4Z!uR7[!uR6!sT$\O2S4]!uR-\!uR;\!uRI\!w{=!uI$11Q46Q47!uRS^O3S4^!uR7_!uR6!sT$`O2S4a!uR-`!uR;`!uRI`!w~=6Q47f1f`f_f^O!#]</!u9,`O!#aS-4b!#AP$Q3~f_!#Bz$!s]9a!s]1c!s],`O1!#LxTcO3S4d!vg7e!vg6!sT$fO2S4g!vg-f!vg;f!vgIf!vg<!uu+4d!uk'S4hO1S4i!un,cO1O2g01KaS4j!usPfO3S4k!us7l!us6!sT$mO2S4n!us-m!uZ$S4o!uv6m!#<V-p!uy?m!uy7f_g01L;S4q!u@DeO3S4r!#P'-S4s!s\,!v+/f0!#PF%`O2O3S4tQ11Q!uI+4o!#O{%`O1O1S4u!uJ%!u4%!#Ob-`!#Ob&4vO!v'%|!s:$!uK%`!uK6i2J1o!uP$JQ2!$4C/4s!ta&_!ta%w!wD6!uX$xO2S4y!wD-x!w$&!u%$_!u%%z!wM3x!zE1!u</_!u<+{!u<+_!u<+_O1Q4x!u:/f[fZO4!wM3!w@&!yZ'S4|g01LYQ4rf1O2S4}O6O4!up$?i2K2Pa!s2$K!#j75!#bF%i2L2a!#bL$Li2M3_H!#bS$Mi2N2P9!s2$N!se'11!se3!sF$>i2O3_H6!s3$O!t:+!sS<P3_H5!s3$P!sSEQ3_H!uH%Q!sSER3_H3!s3$R!sSES3_!#e+%S!sSET3_!#eM%T!sSEU3_H!s3%U!sSC!s+$?!sL=i2V1p!we$Vi2W4REST!sY$Wi2X3Hr!xN%X!taEY2!sR&Y!sR7!#QT$i2Z1e!t:$Zi2[2H!sW%[!s+$!xK%!#Sj&36fG!#gl+Z!#uK0EQ1!$4F&!#fz1!$4>+4~!|D,!s?'1UO3S50!#4H0!t%1K!t%-!#e^0!t%+!s~-L!s~,!s{1!#e8,!#dX$!sy&!#dF0!t|,5!~B-!s?'!t|%!}e+!sf$T!s+$Y!s+$!#c'0!sY%jO2S53!sr-U!sr/4!sp&!uh0]!tm-!#aJ0!uh7^!uh@!#`D$3g!s+$!#`20!s]$3dO2S55!sv-b!tn/6!sw&,2PTQ!#Xn'!#V&14!$:4,!#U712VO2S57!u&2!s?&!t2&8!u,7!#Ti<4!z&-!#Sv1!t<%9!t<3!z&0:!t<7!#SP<!#Ro$!t<&!#R]0!t<%;!t<3K!t</<!t<7!#R:<4!zX-!#QG1!xi64!zU0=!t97!#P|<!#PC$!t9&!#P10!t97R!y|A!#Oc<!#O&$!t6&!#Np0!t67U!t6A!#NJ<!#Mi$!t6&!#MW0!t67X!t6@!#M1=!#LM$!t6&!#L;0!t67\!uFA!#Km<!#K1$!t6&!#Jw0!t67`!uFA6Q47f0!#JQ-!#J1'41!#J1-!#Ii'41!#Ii5!#I,$!tc&!#Hs0!tc7f!tcAi!t9,!$,>$!#H/-!#GK$!t9&!#G90!}/%>!t<3m!{t/?!t?1f_Q!#Ff,!#F;0!#Ez%v!t805>Q4uO2Q!so2JQ2tQ!#Dp$4{!s+$!#D^0!tP$!#DR$!tf+x!u|3!#Cm%4|Q!#CB0\2Pb!s2$\!#CB<!$#=&]3P1!#>#$]!s+$M!#C6B!s+$O!#@%GP!sLHQ!sLHR!sLHS!sLHT!sLH!#B]c!#BX$!sL$Wi2^3Hr!w\%^!#BPD_2!sR&_!#BP<!#BK&`2H!sR%`!s+$8!s+$9O4!s$%Q2tQ2uQ2|g01Nmp,2st!#Iy$Q2`p,2PTfCg01Q6S5@g01Q!#t'$!#JA%2p,2m'!#s7$S5S5Ag01TYg01URg01W!$?V&O1g01X\!s4/Z;!s4+O4S5Bp,1mg01[ZS5Cg01]I!$b6,2S5DO4S5E!t7%_CS5FQ!sY%Q1hQ5C!$Fa2!$Hy$!$HO%5GO1S5H!s2%I!s,%JO2S5Kg01`dS5L!#Pz&4S5MQ11Q!t+H2mO1S5NO!$F@-5OO2S5Pg01bYS5Q!s~-R!u1%dMS5S!t'G!s++!u:&TO1S5U!t;/O1S5VO2S5Wg01emS5X!t=-Y!u=$!t8D2lQ!s{5ZO2S5[g01geS5\!s{-]Q5A!u2F!v21O1S5^O2S5_g01i[S5`!sx-aO2S5bO2S5cO2S5dO2S5eQ!$kX7!$F`$5ffbQ5EQ5e!uW$MQ5dQ5ff0!s1&11Q5RQ5c!s:&!s1$11Q5YQ5b!s:&!s1$11Q5]Q5a!s:&!s1$4qg01kWS5gg01l6S5hQ!s1%VS5ig01m2S5jg01mQS5kQ!s%~!s%Vj!w-%lO1S5!zU$nO1S5oO1S5pO1S5qO1S5rO1S5s!wb3t!s71O1S5u!s95v!s95w!s95xO2S5yO2S5zQ5gQ1GQ5gf0Q5xO3i2a1npB012aS5{Q4qQ5gQ5xQ5{Q5@!s2%O2Q5zg01n0S5|!sB$jO2O6S5}Q5hg01nOS5~g01o2S60Q1aO1S61O1S62g01oPS63Q5gQ62!w}%olS64!yR$Q!$$z%g021\S65f0!#?j$i2b1i!ta$bS66Q5yO4O2g022<S67!sq&!s>'6!uC%Q5h!t/$!#38'2S68!uV$S69eQ69!uO'z!uO$}!sV&!th022[S6:g024K!tm%!t`+1!t[';!t[&Q!tV,;!tV8Q!tV-<!tV&=eQ6=!tV'h!s+$iQ5jQ5vO2S6>O2S6?!wd0vO!#Wz$aS6@!s^'vQ6@!w_'vO2Q6?Q5|Q5v!wZ'6A!t&$~Q60Q1^O1S6BO1S6C!ua'C!ua%5oS6Dg027_!ua;EQ6>!ua/CQ!s9'!ua/CQ!#54+2S6F!u'$S6GeQ6G!u%&6?Q6@Q!tf%!tV1Q!tQ$9G!tQ;H!tQ5H!tQ8\!tQ-I!tQ&JeQ6Jg02:m!$_$-6!#dL$g!$^Z+2S6Lg02<iS6M!$_[&f!$_g,!$Vh'S6Ng02>_Q2eQ1UO2S6Og02??S6!$OT$X!s?&3S6QQ1wQ6QO1S6RO2S6SQ6PQ6QQ6RQ1!#DZ$yQ!$W^%!$[H1c!}n-!$F,$!$[iK2l!x_$O1S6T!~`3!s$,S6!$c4-O2S6V!t\,6U!tCP!#;X2]O1S6W!t6'X!tS=O1S6Y!tU0O2S6ZQ6QO2S6[f0Q6Qg02?_S6\Q!s>$g02@9S6]Q6J!w3&65Q6IO1S6^!t}$`O1S6_O3S6`g02@`S6a!|Z$X!y@%O1Q6!#X/%O1!yP$gg02AES6b!sv+f1!sL$!zD$3!}<&1f0O3g02Ab!#CS$O3i2c1y!z`$c!s+$GS6cQ6IQ6^Q5@!so$^O2!}^$_!s7'_O2S6dO<S6ef5O4S6fQ6`Q6]Q6G!uC-FO1S6gQ!u;%hQ!u6?6cQ6FQ6g!t/'g!t@+!t5%if7O4S6jQ6h!t5$=!t5-<O1S6k!xQ05TO1S6lO1S6!$dA$6nO3S6o!tRD<Q6k!tR'kO2Q5xQ6n!s7'nO2S6pO<S6qf9O4S6rQ6o!t]$9!t]-8O1S6sQ!t@%t!t@D8Q6s!t/'s!t@+!t5%uf;O4S6vQ6tg02BES6w!ue&x!{;$U!ts$S6yQ6w!yR&z!s?'^O2S6{!s?$!t`$|!s?'sO2S6}!s?$!wg$~!s?'gO2S70Q1Xg02BjS71g02CJS72g02D6S73g02DbS74!sI%EKS75!s1%F!s9&FU!#Ds$2S76g02G3S77Q1X!#>v'2S78O3Q!s;&jO2S79O3S7:g02G\S7;O2g02HHS7<Q72O1!zg$HhS7=!s5$g02IHS7>Q1Xf!ss$?g02IfS7@!vm$g02JDS7Ag02JhS7B!s;'KSS7Cg02L2S7DQ7Dg02LRS7Eg02M2S7FQ!sQ&Q7CQ!sG$Q!sB%VS7G!uN%NAS7H!x2$\O2S7Ig02NdS7Jg02OKS7K!sA$UO2S7LO4g02OnS7MO7S7Ng02PNS7OQ7DO1Q7NO8g02Q0!tA,EO2S7Pg02QRf0f2!xx$mQ1p!#Sr%mg02RDf0f2O2Q1pO3dg02S0!t?%f1O3O4S7Qi2d4__ffpB212di2e8__varma!#k6$ei2f5__wit!s5$fi2g4__x!#:4$gS7R!z]&1Xf0!#8>$7S!s6&1!s6$!$</,gS7Tf0Q2ef9O2i2h7__arith!t$$hi2i5cstr2!s5$ii2j!s5$1!s5$ji2k!s5$!#P;$ki2l4cstr!s4$li2m2L!s@%m!s+5!#>v%Zf0O1Q6Rg02SOS7U!#6I'SiS7V!#IA%!$s/-fOQ!#4J%!#3A$!}h%vQ6tQ6|Q6}Q6xQ6yQ6~Q70Q6zQ6{!v&$XQ71Q72Q73Q!{U$!zq'mO2S7W!s:1lO2S7XQ78O3S7YO3S7ZQ7;O2Q!{'+Q!z~,UlS7[!yk%VJS7\!xt$f1Q!{;%2O2S7]O4Q!{8&Q7A!z[:Vh!s?7Q7NO6Q!z++!sc8Q!{W9Q!{R$Q!{M%!#Os&2S7^g02WLS7_Q7IO4Q7MO7!t/aLQ7_Q7^!sr4!s[Ag02X3S7`!tT,O8O8O8Q7PQ7Q!{^%!{R%!{I%!{A%i2n4__x!#]{$nS7a!xK'Sg02X!$~X%Q1ff2!#3V$b!#5a$f3O2S7c!$gZ$!s3%d!$l41!{u+!s+$nS7ef0!#Bc-f9f=f]O5!{}%!{t%!{k%!{b%!{Z%!{T<5!#GN&f0O1i2o1sn200112o01021112Z1112a!sU$oQ6[!uO$1Q1fg02Y7S7ff0O2Q1Tf0Q1hQ7!#A70!$y&%`!#@M/7gO2S7hO!#o~$AGf1!|H=!|B%!|<$!|T&~Q70g02Zg!t7'!#VJ$7i!s6$aO1S7jO2S7k!$kO%7iO2S7l!#9q%7j!t{$Q1Ug02[OQ7i!s9$S7mO!%4A&7n!s/'o!s['!si$pQ3ug02[l!s[%f1!vX$!#]S&[S7qQ!sJ$!s['!sx+!x#$[S7rf1Q5@g02\PS7sg02]6S7t!t/'O2Q7leO1S7uQ7n!yR$!~4%!~2'Q7?!}dE]WS7v!|:V!#9O$!x$5!s/-!#\p+[Q!#Ew+S7w!s,%x!xP/y!s/'zO2S7{Q!~31!tX@IQ7`g02^;S7|!s7${!tl&7gO2O3S7}!}M'7S7~!~4,v!#3$[!tgR^!vO,7iO2Q61O3!ta,80!#31B!|O+Q7z!|J1z!uZ$S8!#J{$82!#j8&Uf1O2S83Q1Tf1!yo$O2S84!~{/f0f=f<O!#;T$hi2p6__sat6!s6$pi2q!s6%!#3+$q!s<%!#32R!#:~Rp-!#>|$!s%'!#;/8nO2S85Q7ZO3!#:k%!sM2!#;K'X!s/'8Q79O3S86O3S87!s^;!t,%oO2S88!sr-9O3!sX+!#;}&O3O3S89!|x,[!sT$!s+%>Q1Xf4O2S8:f2Q!#<7%O4!#<9'3O2S8;O4S8<!}VBQ!zn/!}x;_AS8=!sd9v!sY;eS8>!sB7f6O6S8?Q!sw;!{V@!}4%^!#=?%1]O2S8@O3S8A!|D$!{g$6UO2!|LI!sU%YO2!#='/O7!s_C8@Q7JQ7L!sW+!#>R`^!tM$!uH%!#92%2S8B!t+&S8C!t,+!vRXIQ7`Q!su+!uPBA!#4+/O7S8DO8O8S8E!#3IB!#?L$i2r4__x!#=V$ri2s4__x!#uc$si2t4__p!#HG$t!}@382!#YB$f5!$xQ'f3!{J%F!#Wo'6Yf!#vn%!#Hp%4!#w%%Q1ff4f!s/$yQ1T!s`%!sl&5f6O2!s^%S8G!#@S-S8H!#@\4!s+$!%Ci$s!s+$tf0Q6VQ2e!#\44f:f9f;f<O8!#5;$!#4mT\!#@G'`IS8If1!#6{$1Q1hQ8IQ1Z!#Y}$8!$u<%S8K!#\a&fQ7f!sU,!#@J$S8L!sE+g02b:S8M!sy1M!sy$^O1S8N!sy'O!sZ/cmS8P!sZ1PQ!sR,QQ2=Q1EQ1E!$In0!$,D'|f0O1!wP%Tf3Q!$EH+2DO2S8!$V'%!xr$=!s-&;S8SO2S8TO2S8UO2S8VO2S8WQ7UQ8LQ8V!#BjR!{^$!#@8R!#5`/~!#;xF!#;T'7z!vO,!#;p&X!#;Q1:f9!#;Q&!y<T8LeO3O3!$#<%!$<w$7g02ebS8Yp,1m!#xk$7fQ7gO4S8ZeQ8ZQ2t!#sM&2m'!#uTA!#Ah%8[!s,%\O!#GC-8]Q5DO4Q!#wW+!sw$hQ8]Q5JO2S8^!#kp,4S8_!sQ9OO2S8`!#jk,4S8aQ!#v>+!sQ-!xo$b!#h[,4S8c!sQ9ZO2S8d!#g[,4S8e!up0!sN%^O2S8fQ!#um-8gO2S8hO2S8iO2S8jO2g02gZS8k!vt,!ut$fIg02idS8l!w5-zQ7gQ8]Q65g02kaS8mQ5D!vP%nf0Q!#cd$6`Q6ef4O4S8o!#a]+6hQ6if6O4S8p!#`d+6oQ6qf8O4S8q!#_C+6tQ6uf:O4S8r!{[?!{X4!#>U$!{],!#8u?{!#<0+8]O2S8s!#9$'!{n9!{_%!sS$f0!{?Yg02mHS8t!#7O$!vi%!#w7Q!s%V!#J4,!s$YS8uO1S8vO2S8w!~O$Q1fQ8^!s1$S8xQ6!#Sq&1fQ1Xf!#NL$G!s4%!#XM$n3S8yQ1f!#hT%!#;Z$!#hO&8zQ8wQ8^g02nQS8{!#;n/!s%&h!t#0!s19h!sS&5@!tC%o7S8|!tQ+oZS8}Q1h!tQ&4O2i2u1m!sc$u!s+$aS8~Q8]!{h$@!y/'Q8vQ5Jg030>S90!#f\&!s%$65Q65!t[:5!#iS'!#ru%!ub&91Q8uQ5J!sD&5JO2O<OBQ81Q81!tE'1O2S92O<Q!|Q%!|A%!|1%!{y~!#ED$8s!{|&!ti$3S93!|7$}!|+C8x!{|[O4!{v,8nO2!uv$eO9O6Q2tQ8_Q8jg030cS94!#4T,!#7%,fE!#~5,gQ!#8q-8^g032kS95Q8N!wR+S9!$9h&aQ!#585^Q!sU'!|K$S97O2S98f0!wV~!wV7{Q7_Q93!#4FI^!#4F\Q!#4A+^Q98O2S99!zD&:!s?-!v3%nO2S9;O2S9<!sJ&=!~_>8zQ99Q9<Q!~5_8~Q8^!xa$!|-%^O2Q98Q9;!s|995!s|E!sJ$Q!#33&Q!#3-&Q8}Q95!#3%+!~|/Q8NQ8N!sW'NO2S9>Q97Q6nQ!~wN91!#rS,OBS9?!~\+!~Q~!~Q@93g033HS9!uP$!#;Z%!uV$A!#PC&n!~j%BO!~lJ9=!~l^9:eO9Q68f7O6!~c&aQ8iQ!~^0!#B6,fA!~^=`Q!~JA`Q!~7~!~7@!#6m2O!w%%C!~MJ`!~Mh`!~M&D!~%&E!s?-!~B$F!s?&G!~BBDQ9F!~Bd`!xE$!|n%`!~B+!|0~!|0LCQ!{bNG!{b_E!{b$<f6!{b+cQ8hg033kS9H!{@-!#JL,f!$6U'v!{g4b!#;<&!{k>bQ65Q5vO1S9I!{s~!{sNV!{s%J!{sJb!{shbQ9IO2S9K!{Z&L!s?,6_O2S9M!s?&N!{sBKQ9M!{sdb!xQ$!{s%bO2Q9IQ6_!#9`R!$/{+9O!|T~!|TJJ!#9E&!vl$P!|_LN!|__L!|_$Ff5!|_+eQ8gQ!|Z0!#SU,f9!|Z=d!|ZFdQ!|R~!|RPZ!|R%Q!|RJd!|Rhd!|R&R!|9&S!s?,!xd%T!s?&U!|RBRQ9T!|Rdd!xI$!|R%d!|R,!{q~!{qKQQ!{fNU!{f_S!{f$If4!{f$!#[0/!#[d,f8!{37fQ65Q8m!#\3,1O1S9V!{G~!{GN^!{G%W!{GJf!{Gh!v1$5tO1S9XO2S9Y!#X_'!sD%2VO2S9Z!{L&[!{LBYQ9Z!{Ldf!x8$!{L%fO2Q9XQ2V!#8xRtQ2V!sk&2V!#W;/!|2~!|2AW!xW&!vq%\!|=L[f!#W0cfQ9V!#W0-!$bq&!#g<%!#eC+5C!#gR65K!#gG-!sC3P!#g9-!#fc15W!#g'-!sC3[!#fu-!tU0_!#fg-!#n2$O2O2ei2v3AGC!uV$vi2w2DD!s2$wi2x2H!vF%x!s+$>i2y2L4!s2$yi2z2L3!s2$zi2{2L!#l9${i2|2L!$=7$|Q5fei2}2C!%%Z$}i2~2C!%-^$~!$fy'!%kg5012>i302C4pB0130!$gM1!sR612C3!sR$1!sRE22C2!sR$2!sRE32C1!sR$3!sR=O8Q2tQ2vQ2{!xi-1mQ8IQ71g0362S9]g037US9^Q6:Q1UO1O1Q7<Q9]O1O3S9_O4S9`!se0g0398Q71Q!sb$:nS9aQ6D!sb6bO4S9c!sb3<Q!sb+>@S9d!tF$d!sb3eO4S9f!u,2M!s`%Q!s[%8P!s[1O4S9g!sU/P!sU+g03?c!%zo&!t60hO4S9iO2S9jO2S9kO2S9lQ2vf^Q9`Q9lQ11Q9cQ9kQ2vf0!s1&11Q9fQ9j!s:&!s1$11Q9gQ9i!s:&!s1$6KQ6LQ!$WC'6NQ6OQ!$VQ-!$S7%Q!$S2&Q7RQ!$EM&1!#t2&!$DA1Q!$D<&Q!$D78GQ7aQ!$==31f5fM!$==&!$<e0!$<`B!#tK<!#tB$!#t119mQ9_!#3s31Z!$7q%!$7C'9nQ!y8%o!sQ5!t02!s%%!#uH$!t:1pQ!y@%q!sj>!#v;-2!&8~0!$Ye?9r!z,0!$:=4!ss%7!#nc3S9sO!y}2tO4S9u!tp/9sQ!z;%vO2S9wO2S9xO2!#@s/!vh$f@Q1!$7X&9mf0O2S9y!$7['9m!#@u%9!%@-$9z!#}K%!$@h&]!sa,1O2S9{!#~j'!sa%5nO1S9|O2S9}O2S9~O2!{1$!sN08JO2S:0O2O2S:1g03AFS:2Q9{Q9~!sQ2!#=1,8JO1S:3O2S:4O2g03AoS:5!s\${Q5@p-0Q9{O2Q1G!s1%Q9{O3eO3!#?^,T!#>4/T!s=&8!uv$!#qE6:6f1f!#nJ%!uf$:7Q9}Q:4!#@7b9mQ9m!#?J%9mO2Q9|Q:3!#@7RnQ8!#pL&8!#pL%O<O6f0O4S:8Q:1Q7kQ7oQ7qQ7rQ!$Bh\Q!$Bc\9mO2S:9Q!$@$Q!#A-%:9!#eZ&JO2!$?~-::!$50+!$@1J!{M'!z7';Q!$?[36f4O2S:<!#5,$i34!$?N$3pB2134i35!s6%2!s6$5!s<'63H!%F~$36Q!w=$!$4O3!$<z+!$<DD!uQ/!$69I!s+$r!s+$s!s+$!$5y3:;Q!$4_c3f1f4f5O8S:=!v?%!uj&7UQ:1Q1yQ8X!$3h+9!%Jm$:>!~+,r!#ji$:?!wF%@!sS-s!sS%A!sS,s!sS&B!sS%CQ8TO2S:DO2S:EO2S:F!w2%!{7Y!w'-::!yVG:;Q:1!yD23!u'%G!v'/!$0y2!#Y+/9mQ9zO4e!#Ys$9oQ9x!#7G0nQ9bf<!zn&1fQ9nf0O2S:H!#7G+n!#7G&bO1O1S:I!#7G:n!tl%J!vq,!sa$5!$z%':KO2S:LO2S:M!#7L$!sS11Z!$?8&:N!wK%OQ:2Q:JQ:M!sQ3!#4Q,!s\&1S:PO2S:QO2Q:5!s\$J!#7L%:J!#7L'!s=$!#7LB!#7+%:7Q:LQ:Q!#6zcnQ9!$hi&9nO2Q:KQ:P!#6zR!ve%!ue'!su&!vQ+O<S:R!#74-SQ:O!#74~!#74InO2S:T!#74ZT!sm&!y0-U!#7</V!#7<T!{B'!yz'W!#7<1Q!#74&!#6l$p!#6x,!#4,%!vz$!#6q`V!#6qvW!#6qIQ!#6M16\Q:1Q:FQ7UQ8XQ:E!uX%!yBY!uQ-!$@$H:WQ!$?g0Q!#573!#59?nQ:I!#59+qQ9w!#590pQ9ef8!xk&1fQ9p!#59$X!#59+p!#59&e!#3N$Y!#59:p!#59$Z!#49+!sa$5rO1S:[O2S:\O2S:]!#54%!sN0!#9T$^!z3%_Q:2Q:ZQ:]!sL2!#EU-NO1S:`O2S:a!#5&%ZQ:Z!#5&&Z!#5&+ZQ:Z!#5&M\Q:a!#5&cpQ9p!#5&&pO2Q:[Q:`!#5&RrQ8NQ9>O<S:b!#4k-cQ:_!#4k~!#4kIpO2S:d!#4kZdQ9A!#4[/e!#4[U!zd&!yN'f!#4[TcQ:_!#4[`e!#4[vf!#4[l!yD$!#4[Xe!#4[Rf!#4[`pQ:Y!#4[+uQ9v!#4[0rQ9tf4!xk&!#FS$0O2S:g!#4[+r!#4[&t!#4[$h!#4[6!#G+0!#4I$iO2S:jO2Q:@Q:2Q:>Q:j!sO3`O2S:k!#3t%>Q:>!#3t&>!#3t+>Q:>!#3tMiQ:k!#3tcrQ9r!#3t&r!#3t'!#3;0lQ:@!#3;~!#3;IrO2S:m!#3;Zm!#3;2n!#3;U!yD&!#Lf&o!#3;TlQ:@!#3;`n!#3;vo!#3;b6\!#3;%7U!{m$D!ua%!y;Y!uZ-:n!#3DGoQ:@!#3DB!#3F?rQ:h!#3F$!#3=/sQ9hf3Q!#3=+s!#3=$p!#3=+s!#3=&h!#3=$q!#3=7!#Rn/!#3=$!{6$sO2Q:CQ:2Q:AQ:s!sO3`O2S:t!#3=%AQ:A!#3=&A!#3=+AQ:A!#3=MrQ:t!#3=csQ9!%6q&9s!#3=9uQ:C!#3=~!#3=IsO2S:v!#3=Zv!#3=2w!#3=U!yD&!#XP&x!#3=TuQ:C!#3=`w!#3=vx!#3=k6\!#3=%7UQ:CQ8T!uj%!yDY!uc-:w!#3FGxQ:C!#3FD!#3H?sQ:qO4e!#|E+Q2v!t7%w!s+$!#z/&372G5pB0137i382G!#y#$8!#ySD92G!#y#$9!sRE:2G!#y#$:!#y#D;2G!#y#$;!sR=Q2tQ2wQ2zQ24!&v_54!&v_?g03BUp,!%c04FQ5@!'5&-g03D^O4g03FC!%c;1!&#G$g03Gi!%\]3!sB$if0O!%p70!'9-%!~2$!'18&3O2Q2LO3S:y!sI$C!s+$!%y/$!s[%!&f-$!&uA&!$Xh$:z!sp,!&uD$0O!&uD/fQ8R!''[/:{!#8T$S:|O!$$F'!w7$0!%}k2E!tt54O2Q3JO3S:}!sI$G!s+$H!s+$IQ!sy5g03I^S:~!%_o8f4f3O6!&$s1!t?16O2Q3SO3S;0!sI$P!s+$Q!s+$R!t?0!s9$T!sh57O2Q3[O3S;1!sI$V!s+$W!s+$X!s+$Z!s[$!&Ev$eQ1l!sz,!s~$!u4<8f7!u4$!&a]%!tD0:O2Q3iO3S;!tg%c!s+$e!s+$f!s+$hQ!x=/4!wc$;3Q!x=24!x=31!&a>+!s=$!xI-;4!u02!td4;O2!sg&5O1!&8Y+;O3S;!&yu$;6!s\$fQ1UQ;5O2S;7!s7'hQ;5!tZ&!&8`2!s?+!&8`55!&8`&;8!&<$%!uj'5!u+%9!uj35!uj4{!u^1:!wfI<f;!yt%!uz0=!uz+7!uz/=O3!uw%;Q1!&+B,4C!&;R%8O1O1S;!&{J%!&Z>$!u]/8!u]+=!u]28!u'%>!u]38!u]/S;?!xL,8O1Q!t8%!ul/@!xJ4!&=g0?O3S;AO2S;!&-O,;A!&=g-9!u;%C!x,3A!x,=9!uN+D!uN29!te%E!uN39!zq99O1Q!tH%!uK/F!x7G@f?!x7%!ug1A!&|['fQ4HQ3!uM&!&\K$!u:/<!u:&!u72<!tQ%G!u73<!w_1HQ1fQ3D!u-1I!wQ5h!th,CO3S;J!w@/=!w@%K!w@3J!w@==!u+9=!tO%L!u+3=!w=9=O1Q!tE%!u5/M!w;EDfC!w;+!uQ-EO3S;N!uQ/?!uQ%O!wD&M!u>3@!u>9@!tX%P!u>3@!u>9!s=$!t>$@!t>%Q!uJ3R!wW0!sx'!u/+GO3S;S!w5=A!tu9A!t'%T!tu3A!tu9A!tu+A!tu%U!tu3V!w?CHfG!#4e,!u9/!}=$W!u9=D!u99D!tG%X!u93D!u99D!u9+!$~l$;Y!u93Z!w--!tM-E!tM9E!s[%[!tM3E!tM9E!tM+EO1O1!tJ3\!v[ALfK!v[%!tf-G!tf9H!sw%]!tf3H!tf9H!tf+H!tf%S;^!ti1_!v3+!t1'I!s?%`!t13I!t19I!t1+I!uq7a!uo?PfO!uo%!tJ'K!s[%!'N^2fL!tJ9L!tJ+L!xd%cO2S;d!tP1e!|k21VfM!su9M!su+M!su%fO2S;g!';j/!uB<TfS!{h11VfO!t69P!t6+P!vQ5g03KR!#Hc4WfVfQp+01OfUfMO9!st$|fQO1!s{&Q!#>W-W!&4r$!&D>4!&YB+Z!&\/+!&CO4!sM,^!&Yi';hO1S;i!&Bf4!&]54bO3S;j!t/1!&B+0!t/,k!sM1!&A@0!t%5j!&^8-!&@a4!sW5n!sW3!&@&0!sW5r!sW2!&?K1!sW5v!t03!&>l0!sW5z!t036Q47g03MHS;k!sV6}!sV/!&^1+|O1O2f1f}f|f{O3!$DY%M!s+$!&Un2!#Q_2x!s+$O!#R,A!sL%P!sLHQ!sLHR!sLHS!sLHT!sLHU!sLH?!sL?212V!w]6X!x50Z!s?,YO3S;lfSfOf0O4!'A5/S!~Y+S!#3i$mO!'S18SO!&Cr$!$K[/MfUO!#C>$V!s0%|fU!s]%!#e$&!#JO&]O2S;nf!%V6-;nQ1d!#;K$!#d|%g03McS;o!&ic$fLO3S;p!t,$!&qD$S;q!s4'!#=g,_O3!so&!#[%$S;rQ;oQ1VfY!#5E%S;s!s^'!s;$O2Q!sp/1Vf[!sP&O!'Ub/S;t!#ch4!#^d2!s%%!%Tt8qO2S;u!s:1pO2S;v!s:&85Q87!#\k$!%Ud>rO2S;w!sZ'8!%Va35!s+$6Q7XO3!%Vc$;xO3O3S;y!%V35S;z!#_T+!%V1-!%V7,5O2S;{f6!%V7+S;|f6Q8;!%VA$!sW46O2S;}!%Vh/6Q8:O4O4S;~!#g#wH!v:$TO2S<0!#g#/S<1!#g&L<0!$5C&dO2S<!$ET-!#{'+A!tmV|!ts,2mO2S<3!s4&6WO2S<4!$`j%!u<%GO2S<5!u6+!%nbaLQ7`Q<!u?'S<!u@m1^O2S<8Q<2!u5%<4!#k;'!u#b_Q<8!srg<0Q7J!xJ'3Q<8O3S<9!t$K!zF9!%]=98O6!tZB5!xQ$!$fP$r!%\b'S<:!tY-80!%q`$S<;!s/%!#l-Ti3<4__x!#hF$<i3=4__x6!s4$!'V{$t!#4d811!%r:$0O2S<<!#7@&f2!{r&=!#HZ$fQ1hf4f6O2f2O2S<>!#GF$f5O2S<!#Yh%f7!sZ$f8!sW&Uf8O2S<@!#EU$f7Q1hf8f9O2S<AO3Q11f<Q1ff7Q!'gN&!#Z$%f7O2S<BQ1Tf7!%gY%!#78-!#7>%<C!s;5!#ngD3<!s+$!'f[$tf0Q2q!#;B%^O1!#F+-dO3S<DQ1Vf^O1!#:a'!v1$E!#GA+f7f6f=fBfNfRfVffO>!#mj$i3>!$PL$!#r=$!s<$3!s2-!%i>&Q6]Q;i!#=^&Xg03NTS<FQ4^O1S<GQ<F!#=d%1O3S<HO1S<Ig03O2S<JQ;hQ<HQ6a!u$%!#>H$O1Q<!'eH$XO!'e\$EQ!&4Z'<Ff1!sG$!&4Z+1Ef1!&4Z$3O[!$Xe%!#C:$!$Xe&<KQ4^Q<G!#xZ%<GO!'kq%!tk-!sB'!t|,2S<LO<O3f5O4Q!u&$P<S<M!#?v+_O3S<N!#>x%UQ<FQ<NO1O2Q<M!s|+!sA'!s|/OQ;o!wl,aO3S<PQ1dfOO3Q!#>Y7b!#>Y1!#>V%\!#Lu'!#>S&\!#>S6^!#>}&<Q!zD1g03P_S<RQ1Vf]!sr+!x6&Q1d!#^2$<SO1S<T!s<'!sv&hQ95Q1dg03Q@S<U!t6/O2Q<QO!'y:'g03Q]S<V!sI/!#QP&!td$!'2',!u#%_!u#+X!sQ%<X!uu0g03RDS<!sR0!sx$!u$$2S<!#l3$!s7%!sL$`!sx+[!vM%<[!sQ$!sx/kS<\!sR/Q<!&/B%Q!uU%aO!#Q',!s]+SQS<]!sE0!s]+!tI%b!s]+!s2$!sa-T7S<^g03TSS<_!sQ/S<`eQ<`Q<R!xq,iO3S<a!t0&!wS'!sD+jO3S<b!w\+Q<UQ<b!wS'1Y!s3,!tM'Q<V!s;'Q!wG2!s{+kO3S<c!t`&!w%&<d!wP0Q<YQ!sI&Q!w<2!sm+lO3S<e!sm&f!wE&f!wE0Q<\Q!sI&!w<0!sj+mO3S<g!wE3Q<]Q!s<'!w</!s]+nO3S<h!sG&h!s],^Q<_Q!s?&S<ieQ<if4Q5@Q7sQ!%~Q$!vY&<WeS<jO1!v?9oO3S<k!sl&l!v?&l!sb&f;Q!s`41Vfj!xR+m!sW&m!wn+X!s%<!#Gu1!#HZ';vQ7Z!#HD;!#H9'!#Hv+8Q!#Gx$!#Gu5!#Gr=;}f4!#Gh,<nf2!#G[/8O2f9!sG/o!#H+97O2S<pf9!s5&9O2S<qO4f3Q;{O4O4!#H-v<3!#G{1r!#G{M3Q!#GpO!%x8\<8!#Gi&HO2S<s!#Em$!%uq+<t!slA!%t}%!si%UO2S<u!#Ivh<u!%16+<8Q<4O3S<v!#GTj`!#GTi!tn&4!wu$S<wQ7_Q<s!#HVg3Q7JQ!uh58DO8S<x!#Fi&!$3sX3<!#F[$i3?4__x7!s4$?i3@4__x8!s4$@i3A4__x9!s4$AQ!#3+=!#G,$4!#G,$!$uz'f4!#3w%z!#3l$!%yh&6!}m$!#G@%8!'tg$2Q1ff:Q1hf7!#Fw${!#=B&!#G8'hf:!sv$!#~~$G!}}$!s<$f;O2O3!%z3%6f7!#88%Af6!#87+S<|!#Fd1!#FvY3?!s+$@!s+$Af0Q1|flO!#[J&l!#G-0rO3Q1V!sF$!#G'&rO2!$mK8EfDfHfJfPf\fdO?!#G1&B2H!#Fy$Bi3C3H1!$pM$C!ud&B!#\Y3fBO2O2ei3D3H1!s`%Di3E3H1!$qR$Ei3F3H1!$qO$Fi3G3H11!s3$G!t$%i3H2H9!s2$Hi3I2H8!s2$Ii3J2H7!s2$Ji3K2H6!s2$Ki3L2H!$<=$L!tw'M2H!t<%Mp!#I22!%5d%i3N3NE!uC%NQ6\Q8KQ8W!s/$!%z'$\Q8OQ8U!s/$QQ8TQ4jQ1EQ8SQ4^Q!'CWH<N!'j50R!#tZ%!%|/'!z5$Tf2Q!%{x$S<}!$2P%=fX!'?r1!'=q2^!'k85XO2!t0/XO1!%}y/1VfX!y?+!&;N$2O2O2fTQ;pQ;rQ;sQ;tQ!#<rC88Q!&4k;!#^V-7:!#<\L!&4Q$!#<a&!#]K,!#<=,;|f3!s?/S<!#]+w<4!#9v0=0!#9vABQ7`Q<w!#9kh7I!#9k+7^Q<sO3S=1!#9kl!&Ju5!#9k\s!#\4'8@!#9hg4Q7JQ!ue6v!vg[!&5%J!x2$8A!xb+2O7S=3O8S=4!#;+fQ!#:Q<1O2S=5!}[%!#:G&f!}g$f3!#97$!#9}%4O2S=6!#:$%8!#:$$6!#:$'8!#:w$9!~a,!&5%$Q1Tf6Q<{!#:$,=7!#9z^f0Q<P!#9D'aO2S=8!#3Z%!&,-$=9Q!#kV$f4Q1|!s/$3f9f?fKfSO;!vR$!$Lw->!$Gu%!$HP/3!%B<$L!$HP/!tB'\O2S=:Q1dO4S=;eQ=;p+01If]f\f[!ut%!%=a+;n!%71-g03V=!#{_&!t{$<!sE-!&tO&~!#VL$O1!sB'^!sa%WcS==f!%:R%Q9_!u$'!w6$X!#^@+!#p2&g03YJO2O2S=>!&}C01h!uD+_O2g03ZoS=?O2Q95g03\V!y+%@!sA$^>S=A!th&!'vV$g03`6S=Bf_Q1hQ=?Q=@O2S=C!#7u$O!$Q2%i3O1k!wz$O!tK1;n!%;'21[Q!+L80S=D!#8&$9]g03aYQ5vg03c<Q5vO1!#7u$!%:>%=E!%HH$!w<1!uS'^O2S=F!ve&!w2:]!w25Q==!s=$!w,8!vj>`O2S=GQ!vh$=@O2Q!vW2Q=Bf`Q!vG3!vB7=FQ!uy$!uU%!$'&<_f^O6f0!sc-=G!ueA_!ue9_!ueVcO2!ubAc!ubI8!ub0!tE<<E!t<Ad!t<H!u3'bO2S=H!tH,!w&=cfb!$/-$!v'@fO2S=I!tpAf!tpPeO2S=J!tp-!%FM0=I!xWAe!xW9e!xW2S=K!xZ62!&:1$!t\-hO2S=L!uV,S=M!uY7h!uY&S=NO2S=O!u_1S=P!t02=I!uW$S=Q!uZ$S=R!%Dy1=IQ=Kf5!%^g/=IQ1dQ=I!$dH%=K!#3:$Sf9Q;o!'b>$fTO3S=T!#fT8gO3S=!#\Y&!#:4&V!#fZ%!#b,&S=W!sa'!s;$!#f]4cO!#~27=!#F3$!$\D=!#B_E!$b%+!$a7Cff0f!+&J$12gf0!wx+iO2O1S=Y!#;94!%_@+!vb%5uO1S=ZO2S=[!s<&!ux%\!#Q1&!s9$ZQ6mO1S=]O2S=^Q!sD$!%_P?=[Q=^!$g2b=IQ=I!#m:%=IO2Q=ZQ=]!%$?RuQ=!&8o&=]!%_P%=\Q=\!s;'\O2S=_O<Q=TQ=VQ=WQ!x6b!#Gi$I!#wc%!tC$3S=`!#H,,I!#Y&$=a!xZNQ1hf0!st$!s0%!wn%b!xm'Q!x]7!%_H'=IQ=SO2!uc$!&7R'=PQ=R!tq$>!}/1MQ=Of!%ZC%!}51LQ1d!~}&=L!t[%95Q1ZQ5IO1S=cf!&J}$=d!ys$wO1S=ef;!#q2/hO3S=fQ1dfVO3S=g!|j0!#k5%!}R,h!}R&!}$'S=i!}R,c!}R7e!}R:j!#zf/71Q72g03doQ79!$/[,9Q7W!#PI%!#PK-S=k!#PL2]!#eD+!#P$$f3Q8;O4O4S=l!$-3wL!#P,1m!$#C:5O6S=n!#M%D!$'c-!#P%J=`Q!&4#-=cO2S=oQ8B!#9I$p!#QC&!#K~T!$#O11Q83f3O2Q7dQ1ff!$[;$hf2!z4+=c!&Y+%=q!#~$3!#Jk6tf0Q1Tf4!%Zv%!%Xa$6l!#EP+rO2!yW&f4!#6J'kO2S=sf3fIO6!#6N?dQ=eO2S=t!|'&!zl%u!#6F+d!vK&vQ!s<$!#6>@tQ=v!#6>cdQ=!%w6&=dO2Q=eQ=c!#6>RwQ=c!sk'c!#6>&uQ=u!s;'uO2O<Q=gQ=hQ=iQ!|w2!|G-!{}\=n!#SKF!zO&!$/R+!{gn!{a%pQ=o!#Vt$!#7`'!{Nff!&nd%!u0$!{U&!yG$q!w7$Q<=!{EMf!#T^'w!{1,!z}=O4O9!#RH/=MQ=eO4e!s;3!#BM$!#EC4vQ=N!#ED0!sC-y!sC?z!sC4!#RJ%e[!s@%1!s@4gA!s@4!#Sa%hg!s@-!%jz'!s$,1O1!uK<=O!sE&O6i3P3Hk!{c$3Pi3Q2!s2&Q!#;e0QQ=Ef0!#En6Q!sz'E!#3X$xf9!#?<k!#`,-!#?B'D!#?B$y!#DbO!#?0%DO2S=z!#>~?!#55,Q!&,@$={Q!#DJ-Q!&,=$=|!#DBF{Q=|!#5&cQQ=Q!#4$&Q!&,:0!#C\$!#CQt=y!&+l'!#C8RQ=z!v@$Q!#C/KQQ=x!#C/-O4O4i3R2A!$}8$Ri3S2A!$|p$!$P%A3Mi3T2A!$|p$!$P/=i3U2!'7]$3Ui3V3AGA!s3$V!tu$B!s+$!%zp$!%#O$!%,%$>i3W3RBC!t+$Wi3X4RBAL!s4$!'}~+!%#+;Y3RB!ts%Y!sSEZ2NK!sR$Z!sRE[3Sa!tT%[!$RKA>i3\3Sa!v=%\!sSE]3Sa!u%%]!sSE^2Ca!sR$^!sRC!s+$X!sLHY!sL7!'ex-O;!sN$!+%A1weQ2tQ2xQ2yQ24!+x<54!+x<?g03j^!#Xc%!%&B0!#Xs$!%%u&lh!%%uP!%%^%!'zK$!%%d$!'uf$!%4H$zQ:{O2S=}!#Y,%!$T[$B!%$v;!%$_$!+'V-4~Q11Q50Q!sj7g03n^S=!#[@,!%$b-5f!%$b0!%$K$!+&]-51!s+$2!t'2!sG$T!sY$!%$<$!+&D,5!#gG$!#Yi$W!%$61Q!tY78f7!tY$!%$/$!%#p%!+%N,55!s+$6!sD$3Q!$~~0!s;$!sA%8!s+$!$~G0!'r?$!$~G5!'rX'!s[$9Q!$}D-!tt8<f;!tt$!$|h$;=Q!$|n-57!${P%1Q5!tU%>Q!${P-!s9$D!s+$!${<0!tU$!${06!tn1EQ!$yy+!tl8@f?!x=%!$md&;!$md%!tu$!+&k&59!$yu'5:!t#$GQ!$xr+!tg'UQ;J!s4,hQ;J!tu&!$xe5!tu1LQ!$wY&!ts8DfC!ts%!t3%N!t3+5;Q!$v#$1Q5<!sp$PQ!$v#&!tV-S!tV&U!tV3S!tV2TQ!$tn$!tT8HfG!tT+hQ;W!sb&iQ1gfCO1O1S>0!tZ&!xS$;XQ!$sQ$!tB0!#U?'KO3!tL2[Q;\!tJ:LfK!wm'!sm2M!sm4]Q;_!tC%;`Q;a!sv8PfO!zS%bQ;e!$lj=!$J7'U!$i02!$lt9;l!sM1!$lnB]!s~3!$lk04c!$lX=4r!$lNPi!$lNRm!$lNRq!$lNRu!$lN6Q!$lI7x!$lI541fwO1O2f0fxfwfvO!$lI&!+#%8!#;~8O!#<LGP!sLHQ!sLHR!sLHS!sLHT!sLHU!sLH!$lIVS!x00U!s?,TO3fNfJ!$lF3N!$1a'N!#3;$1O!$lF8!#Of$!$lF/g040SS>2fPf!+/P,|!$xu$VfPO1O3f~fWfVfUO3Q2=Q6CQ6CQ!#xR7X!#y@&!#Q/-41fW!#Q-0af0!#PE-S>!#u[%GQ1Xg042LS>4g042jS>5Q6Bf0O2Q1ZQ2nO1S>6O2S>7g043TS>8!t%$3O2i3_2w!$>J$_!#@<$!tu>Y!tu:X!tu&!t^/Q>7Q>8!sA$3!#@Y$3_!#5V7YfXO5f0!tC<[!tC:Z!tC=Z!tC%!sv1=:!sm8[!w%3!#TH2!t%+4Q!vt%1O2Q>6O2Q>8!sd$3!uM8]f\!uM$!tO-F!tO8!#}r1af3!tOC4!tO-^!tO$4j!w}42m'Q=8!t@8`!t@%S>9!v[7`!wx/f5!#wx2G!sy8!#}H1af5!u;1S>:!u>55!u>-_!u>$!#Wc/GQ>:f!$+d,=8f!$up-=8!#[2/>9!tK,6!v`21!}u%!%v35=Hf1O2S>;!$=X'=HQ65Q5sO1S><O2S>=O2S>>!yd%!sN11ZQ6WO1S>!+9}%S>@Q:2Q>;Q>>!sQ3!#Ut+>?O1S>AO2S>BO2Q8yQ>;O1!%\fG>=Q>B!#W>cHQ=H!#W>&HO2Q><Q>A!#eBRsQ>?!sk&!uu$!&;s->CQ>@Q;o!+?J$fMO3S>D!#D`%2VO2S>!&rl$!#pV$D!&Um$!#pV&>F!$yDJ!$wG,!$v:[!$uZW>?O2S>G!$ThM!$tYD!$t+g<8Q!&Wt&!$sy4!$pG\!~i$!$<T%!s8$!$p7<!$p-/!{~'Q<>Q!$oi,!xq%Hf8O2Q!$nbrbO1O1Q=f!$cw&=L!$nI/5fEfFfNfRfZfj!$nI+`7__sat!$N6%`i3a!$nZ$!$M8$a!s<'b!sM&!$Ma$bi3c3Ha!s3%cQ!{[%6]Q4!$nl+Q<FQ4dO1S>I!$ng0>JO1S>KQ<JQ4hQ>J!$nb?<KQ4dQ>!$#F&>I!$mv6!$mc%?O4Q>KQ!$m^-dO3S>LO!#O~&<FQ>LO!$m^1!$mK$4mQ2VfPO3Q!}W/=U!}W0Q<R!s9'!u^,2V!$l<$>MO!#Mv&=fQ!$gW$2VQ<UQ=!&cG$O2!sy$!s3'!$gW-!s;&!$l'%!y;%!+~S,!#|a$!s=%O!sM%>O!th2!sI+Q1T!tb&!#OX$!s4%YQ<!+Y6$S>P!#Cd$>P!$gP4!+YY%>M!x2'UQ<c!#O>+!sP']!s<+!sP+1YQ<e!s:%<e!$g62!s?%S>QeQ>Q!$g61!v8&>Ne!$fQ1<g!s\&R!uh&R!vd+X!s%<!$e~=;yO!$fM;u!%/`285Q7YO3S>SO!$fPV<qO4f2Q!$f+5!$ez$!%/$'!$eua!$eHQ!#7^O!t#A!%,~$lO2S>TQ7J!$bKL!$fG9!$e\H>T!u5j!$c[&!#9%'!$cXg!%,|%!#9u4!$cSi!s+$?!s+$@!s+$!$c;B!$c2/!#=Q$!~Q$!}k%f9!,N/$!$c>&7f9!']:$!s6&4f5O2S>Vf:!sZ%!s;$9!}<$f:!s7&U!s0$!$b[~i!#Q_'iO1O1Q<kQ1V!s<$!#M<&o!$bQ:>f<fHfJfUfYfa!$bQ&pB213M!$b>%<!$b>4<O2O!w[%3J!s+$K!s+$!$a2%!sd%p!#q&'!#;h$!&oj-3N!#;\%!$a'O;j!$a'I!,$D%!$a'/!$`f,\!$`f@;j!$`f5\!$`f0\!$`f4\!wJ+\!#Jo+fX!#>7%>DQ>FQ!#73C!%?=-86O3S>W!$`tF!sY%X!$`}%!#73>!$`>[!$_iH!#3;'!#6EmIQ7J!$^r+S>X!#5,fs!#5,'!$^uh!#5,%!#5y3!$]R~!$]I&!#4^/1f3O3S>YQ1fQ>Hf5O2Q<@Q!$\^c4xQ=JQ4zQ!%-t$!$\F$_O1f2f>fKfOfW!$\F/!#G:$c!$\FK=G!#T[%>:!$-B'f0!#~p$d3H!#\p%di3e1R!s1$ef!#|/@B!sL$_!#y^@3U!u%$!#~Q-!#Ij$!w=%W!s+$!#}mEf3SbA!sS$f!sSEg3Sb!#}A$g!sSEh3Sb!s3$3h!#dEBi3i2Kb!sR$i!sREj2C!sR%j!#eEG!#~;H!w5B2ZO!,qB$!+dc/Q2xe!#6~%2}Q3YQ3:f3f2f1!#6n$3;Q1t!#Hu%!#fP%f4!#j|,!#7n;f4!#7m/3`O3g045?S>Z!#_t'3!,}J&f5f4!#z?$=Q3>g0475!#`A0!sP,8f7g048of8f1O2fVf8f7!,wN&!%c9'7!#;s$!%b?07O!%7&,!#I>,g!sU-fQ3@!%b9/1!,v}97O1Q3?O!,v}0Q!#z5$11Q;?!t/08!t/';@!sx<!%wR%!sx/Q!vJ-!#c@':f9!#u7$!uc':!uc7;!uc<;!uc-!#<%$;!#<%';!#k-$[O2!u{H;O1Q>[!u%111Q;H!t?0<!us+I!sp<<O1Q3C!sp-!uq8>f=!#x&01Vf>!u_<?!u_4?O1Q!%se$!uSF!sS&!ta-!t'/@!uK+R!sh<@O1Q;Q!sh+!uI8BfA!#}G,1gfB!u+4CO1Q!#{v$!u+F!sS&!tB+11Q;Z!sT<DO1Q;Y!sT&!tn8FfE!#}a,1VfF!yC+F!#BF$!teHG!s\+G!s\$!t@%fJfIfHfAfB!#rX';^!#r@7HO!#r@3Q>2fJfHO!#r;,J!t;%J!t/%!$nM'VfLO1!#hk+;!$TB$!#h:%!#cTC!#DQ;X!%\T$>\!#DQ985Q!#Dm,!#THB!$Ti%4!%\L1]f4!%\0%!#dq~!#dq+<3O3S>]!#Djh>]Q7_Q!%Zq'!#Chc`Q<0!srK!%Wk9?Q!%Vv7!&Cuj!#e:1f3O2S>^!#QR&8Ff2O2Q=6Q11f7Q1ff4!%UR,=w!$Ul$!%UH:!#D_D!#eC0Q!#7s$_Q!%t7%!#e@+5f4f:fFfTO9!#Dc,!%TS/Q6]!#>/+N!#>/&S>`O1!#dn-fNO1!#dj1aO1S>bQ<JQ>`Q>a!#djAfN!sl'!%SI&!#}d$!#dq;GO4Q>b!#dL1<M!#}o$!#dq%fP!#3D$!#I+4!#OX?>\!#_e5>S!}wI!%FV$!#^t'!#_937!#_9~!#_96!%`~'!}/b!%,h$!%dw'!#^{Y!t1A9!%-#NA!#]X/!~'/D!#]VjQ!yQ8!#]D,>V!#OZ,7!--W$!%AR+7!#]:+>Vf8!sQ$!+;X0!#\bR!#\V$QO1Q!~-,!#\>75f4f6f8O:!~7,!#[@0!#[:OfN!#[9HfO!#[8?M!#[8?fN!#[75M!#[70M!#[7-;gO2O2f!#Zn0!}g,W!}g2!&UYM!#9+:CQ=2!{aE!#Xi,=3!zGW!z+37b!#V`%!#98$>!,B9%!#9N$Q1Tf3!zG&!ykGf0Q>1Q!$5m$f2!$5M%f1f3!$_v&!#V+K!&22$!#9\%K!#V/$S>ceQ>cfsfMfLfEfJO4Q11g04;?S>d!%#A'!&2=$;cO4!u\,!+R;&>!#Ci$1Gg04<_S>eg04>GS>fg04?oS>g!#dy$P!%K?$g04AXS>hf!#D}%1g04C@S>i!%%R-VfP!+A[%71Q6CQ6Df2O1Q7<Q6CO1S>jO3S>k!%#c%fQ1U!%D~+1ZQ1bO1S>lO2O2S>m!w+1i3k1v!}R$k!v}$!$H]%!ua0MO1Q;f!ua7!vY%O!#=7$n!#3Q&>eQ>fQ!u^'Q!%Mw%!uY-Q!uT3Q!uT&!u:$!tq3!tl/!#IR7OfNO5f0!u'1OO1Q>n!u'=R!#e4&!u$5T!u$FT!u$L2t!tg'!z2&!#5T$!th7;!+Xe$>o!tb5U!tb2S>p!te-!%+0%!&'@$!#C3$q!tiEg04Dc!{u0!ti%f1f5O6!tm&>oQ>pf4!#YB$!$@%$!v+/!t6/!vF7VO1f4!zv/3O1Q>j!%5+&7c!~]&l!#Dl&!uH4WO1f5!sh/4!sh0!#ED&!sh%O2f0!tR4XO1f6!sh/5!sh0!|?%!%AW'!tY&2t!tY5ZO1f8O2S>r!sr,7!sr&S>s!su%!%uG&!sn%g04Fj!w&,>rQ>sf1!$ia/!t#%!zU&Z!|Z%tQ>rQ:Kf>!#Hg+!$eI3!${|,!#Bp&!#k[Z!${?;4O6!#8~-!#C4B!$jn,8BO3S>!%_f'!#9:L!#KR-1Q83!%Z<%!%G-$1f!|/$v!{;-!#8s0!$z2%9Q=9O2f!%EV'7O4!#8k$!$kG+!w#$O2S>w!xL,Q>tO2S>xO2!sK,!';>+>yQ!sA$!$k[?>wQ>y!$;Cb>rQ>!&}B&>rO2Q:K!'?[':ROBQ>xQ>x!sG'xO2O<!%&k0!yB=8;!y=]!$y+H^!#H~5!#pYD>uQ:U!#pY$!$qJ+^!#r\+!$xcif!#`l%!xL%v!xL,!yt%3!#?l/!$xd@9O2Q=9!yz/!'^X&!$xS2>rQ65!,9c%>sO2!#nX,i3l2HvpB013li3m2Bt!s2$m!#lB1!,Tl43n2Hc!sR$ni3o2Ho!s2$!s+%k!ux$JO4i3p2H!#o&$pi3q3HW!v;$3q!$Qm@3Ui3r3AGR!s3$!,#Y$!$nu1012Ti3s3BCq!sx$s!#nCA!&@~2!sL??!sLCi3t2B!tF%t!u@A27O!#m6$!#mp$<!t$?!vu%u2H!v]$3!+@D$!-`D1yeO!'op'i3v5OTHE!vD%vi3w5ATOP!s5%wi3x3RF!w5%xi3y2!$r8%y!#qdDz3RL!#qd$z!sSC!vNH>i3{2!$r|%{!vNCi3|5Hconc!u=$|i3}2WG!sa$}i3~2W!#tO$!'oG'!$[n:i402DJpB0140!sRE12WR!sR$1!sRE22RS!sR$2!uAB>i432SH!sR$3i442G!t2%4!vMD452A!sR%5!sRE62GL!sR$6!sRE72CX!sR$7!sRE82WF!sR$8!zsB>o").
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W9. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06. Import MM06. Import MM06.ASlot_W18. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01. Import MM01. Import MM01.ASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I.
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
  0x10000 <= a < 0x95000 -> RCTX <= a < RCTX + 928 \/ 0x741ac <= a < 0x741b0.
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf. Import MM08.F_malloc_join.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocTree. Import PM22. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RF_malloc_enf. Import PM02. Import PM02.RAllocSlot_iface.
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
              F (Z_to_bv 64 0x1b39c) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).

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
  0x22000 <= a < 0x95000 -> RCTX <= a < RCTX + 928 \/ 0x741ac <= a < 0x741b0.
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
