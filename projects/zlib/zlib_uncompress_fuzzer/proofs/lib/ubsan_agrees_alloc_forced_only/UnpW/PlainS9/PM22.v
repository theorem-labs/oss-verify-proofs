(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PImgRun.  (* a worker (A1) miss kit *)
Require OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.GcF17. (* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RF_enframe.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM22 () := KReplay.lz_vm "#%WrI99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:!v2tUnpW7PlainS9:R!v;%Rep5rmrep!t`25Logic3and!tY~!tY4;rregions_wf!tD~!tD29!uw$_ctx!tB~!tB2=!tB%globals!w$~!w$4!tF$area!tD~!tD3<!ud&roup!tE~!tE:shadowI!~9=Z00C56Stdlib6ZArith6BinInt1Z2le!~s>Z01!s`>t!sB<3pow!s}@2!vD~inS9<!vD&Kit_B8rrepfoot!~c82eq00C!#7Is3Lib3Mem2waC<!ub~S94PM22=!ug/27CANSEC1@rgrp_!#3{$_addrC!#5]7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!scK3Run<run_segment!|:~!|:$4PImg5psegsC8!t8s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mbK!#=FB2!#5+~!#5+08rstatics!#5$=N00!#B3~oc6!|B%00C3!#B3$4base6lookupI!s:'gma!s'%00C!#B[%7n!ty%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!uU~oc9s!~s&s!xhD1!tX~!w/$_base!#9@;6modulo!tS~loc5r_len!#:l<add!tO~loc;round_up_pg!#:%x8RunConst4ATOP!#Hn;4bool!#;Uv!ud1anges_free!#Ad~!#Ad2ef_reservedK!uwA1!#>h8or00C;!u#x!v9&4MM159!u&+5lr_lo!wt=prod!#5a~!ta$area!y%~!y%$4aptr!#6%'decidable;prod_!#6G%!#6`2Z!#6`;>!s]$!#6c3!#7%,Z!sD-!uO~oc7s!#KS$!#EQ9x00C!xL;3fst!sC=snd!xf~loc5rkind!xg~!xg$6r_kindK!uA~!uA+3!|7~loc4ghdr!vN~!vN$8s!#Pu%!~s=list!~sw3Lib5Cells4cell!#MKz4Step8rw_cells!#>W<of_natC!u]~:!tP$_size!ua~>!ua'_bound!#P;~!#P;B!tX+!sq$'!uku6Common7RunDraw:atop_range!#b5F!#W234Znat5Nat2Z9is_nonneg!yH<>pow_po!sN'!#7874True!#X}=:pow!sf&K!#VK:1!}Q<:comparison!t2>7!sL%eK!~@A2I4!sg&9micromega:ZM!s1';!s|%!w}$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!#8L<uni!t\?4kind!u~8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z8F3Op203K!usA1!smI5!t_E3!sIE!uMF7!x:<8B!v<&!sH6!{I-CZ!sT$Checker_sound!sXA=!sX0!sR6!zw&4find!#L@~!#L@$3;!#9f,8!s\$_on!#6?73and01!#O|~!#O|04RCTX!t=~!t=2?rctx_head!#@m%!#?>w3Arr6u64arr!#Qe~!#Qe37actives!tC~!tC56usage!vh~5u8!vg~!vg8:unmap_seq!vj~!vj68bounces!tD~!tD6>ctx_tail!{z~!{z$<!{z%!#H7%!#`};mul!#S~;6length!tr};!z+$!tq&!#5x66eq_!#>@>3nat!#]=~!#]=&!#7{/>!~X&_!v=&!tL~!tL6=!~a%!tK~!tK>A!}b,!tO~!tO>?!}k'!tM'!#|I~!#|I1<!#|I&_ctx!#?N5;ZifyClasses7rew_iff!sMB9and_morph!sOB!{o$!suD5mkrel!|X88iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#U\~!#U\@>r!#5{%!so$'!vW9!#41$_r!#F{D5!u@~!u@B=r!#6I$!u?&!#Cj~!#Cj/6RMLOCKK!#_g~cell02!#=<~!#=<32wz!$7-~!$7-1RNEED_LOCKS!vg~!vg&4!vg~!vg6b8!$-v~!$-v&:RPAGE_SIZE!v`~!v`&!#Np~!#Np18RGOT_SSP!tA~!tA2:RSSP_GUARD!#}4~nst3CAN!#=V~!#=V2>!#=V'mlock!tI~!tI4;!tI+nl!tF~!tF4=!tF+pgsz!#Ac~!#Ac<got!xT~!xT>guar!$-J~loc4conc!|5~onst6SECRET!#7]~!#7]4pw!#{Q~oc6a_next!#y6~oc8a_nslots!uB~loc6NSLOTS!uB~loc8AREA_HDR!t5~loc9META_SIZE!#[J~!#[J4meta!#X`z!uV/<get_!t;$rec!~z~loc4aadd!#?t~!#?t$5!$6c~!$6c4zero!$Te~!$Te19rarea_rep!#;}~!#;}<area!#v$?!#q7D!#xg%5!sOK7!#4\~oc6m_prev!t3~!t3%!#8,~!#8,$5m_mem!t2~loc7m_avail!t4~!t4%freed!~%~!~%59meta_wo!#AZ~!xz$g_meta!#hQ;4landC!$kV?;bv_unsigne!t{~lloc<g_!#f\$_id!$g%~!$g%1:rgroup_rep!$099x!#Q,~!#Gl?ro!$Shv!$a%&5wr_at!$?S~oc7cellva!$Nj~!s>$9cell_rea!zc~lloc:get!$i@%K!vW~!vW-1!xo}8bytes_at!#_W~!#_W1r!v[%!|}%!#=+3!$1o23!}/~!}/4?r!v-'!sc%!~S~!~S>known!$2yH!$23E4!#yu<sub!uXz!{%&=!s,%Facts_A9mf!#8-%!tD~!tD4;fact!tF'!#AI~c5stri!$d>~loc;m_sizeclas!#Nk~loc4optrI!wo~oc!#AE%_fp7slot_ok!#8s~l!#7c'trid!zB~!uQ1>free_!uV$addr!{a~!{a48mf_gmeta!tC~!tC4:!|~$!tE$!$Wl~oc4meta!$cm~!$cm5!#I,$slo!#Mt~loc:m_last_idx!t7~!t7%free!$b=~!$b=$8m_maplen!#Ak~!$]q&!%+:<7testbit!#;>~!#;>3sstart_of!#7X~oc4UNIT!yE~loc:size_!#9t$!#6>~!#6>-lowbit_!x#'!#A#49SatDivModCZ_mod!$XE%!$Y\&!~~~!~~&=F_m!sL&ast;!u#&pow2!#BZ<opp!zB~!zB4=mf!~G$_clear!#RE8or!$|2~lloc2IB!$9i~!$9i%<!s2%Blocks5block!yL+5Lists4List2In!t[~!t[88blk!#94$!tG~!tG<addr!uh~!uh>iz!$u1'!%'4%;from_!s2%!$FA;2i!${E=prod!$_,-!%0I51!|p~!|p47mf_hdr0C=!tBx!$0@+M22!#SU&_fp!$9:&9FASTFACTSAr!#pu-_st2!#KY~!#KY$et!#f$$K!#JN~!#JN6!#>$<3div!sC<Dmul_le_mono!#8}&l!sT<Bdiv_lt_uppe!$L_&!#[A~c7s_!#|%$!z~~!z~3Amf!tC%_complete!#pBJ4!#W'=3Pol!}\@Z!$cB7!#[L26!wb<=add!x8+r!sM<Amul!#>V1!#;J69False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RMallocKit_A.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Export MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rmrep_wr32 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p -> snd p + 4 <= round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> snd p + 4 <= snd b \/ snd b + 9 <= snd p) ->
  0 <= v < 2^32 ->
  rmrep (wr32 p v st) (write_to_mem m (wa (r_base r + snd p)) (le4 (wz v)))
  /\ ticks_ok (wr32 p v st).
Proof.
  intros st m p v r MR TK Hr Hk H0 H4 Hg Hv.
  rewrite le4_bytes by lia.
  change (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256); b8 ((v / 256) mod 256); b8 ((v / 65536) mod 256); b8 (v / 16777216)])
    with (write_to_mem (write_to_mem (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)])
            (wa (r_base r + snd p) + 1) [b8 ((v / 256) mod 256)]) (wa (r_base r + snd p) + 1 + 1) [b8 ((v / 65536) mod 256)])
            (wa (r_base r + snd p) + 1 + 1 + 1) [b8 (v / 16777216)]).
  rewrite !wa_succ.
  unfold wr32.
  assert (E1 : forall q w stx, wr8 q w stx = wr8 q (w mod 256) stx) by (intros; apply wr8_mod).
  rewrite (E1 p v), (E1 (aadd p 1) (Z.shiftr v 8)), (E1 (aadd p 2) (Z.shiftr v 16)), (E1 (aadd p 3) (Z.shiftr v 24)).
  rewrite !Z.shiftr_div_pow2 by lia. change (2^8) with 256. change (2^16) with 65536. change (2^24) with 16777216.
  rewrite (Z.mod_small (v / 16777216) 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (B0 : 0 <= v mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (B1 : 0 <= (v / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (B2 : 0 <= (v / 65536) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (B3 : 0 <= v / 16777216 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (S1 : rmrep (wr8 p (v mod 256) st) (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) /\ ticks_ok (wr8 p (v mod 256) st)).
  { split; [|apply ticks_ok_wr8; exact TK]. apply (rmrep_wr8 st m p _ r MR TK Hr Hk); [lia| |lia].
    intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia. }
  destruct S1 as [M1 T1].
  assert (S2 : rmrep (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st)) (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) (wa (r_base r + snd p + 1)) [b8 ((v / 256) mod 256)])
               /\ ticks_ok (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st))).
  { split; [|apply ticks_ok_wr8; exact T1].
    replace (r_base r + snd p + 1) with (r_base r + snd (aadd p 1)) by (cbn; lia).
    apply (rmrep_wr8 _ _ (aadd p 1) _ r M1 T1); cbn; [exact Hr| exact Hk| lia| |lia].
    intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia. }
  destruct S2 as [M2 T2].
  assert (S3 : rmrep (wr8 (aadd p 2) ((v / 65536) mod 256) (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st)))
                    (write_to_mem (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) (wa (r_base r + snd p + 1)) [b8 ((v / 256) mod 256)]) (wa (r_base r + snd p + 1 + 1)) [b8 ((v / 65536) mod 256)])
               /\ ticks_ok (wr8 (aadd p 2) ((v / 65536) mod 256) (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st)))).
  { split; [|apply ticks_ok_wr8; exact T2].
    replace (r_base r + snd p + 1 + 1) with (r_base r + snd (aadd p 2)) by (cbn; lia).
    apply (rmrep_wr8 _ _ (aadd p 2) _ r M2 T2); cbn; [exact Hr| exact Hk| lia| |lia].
    intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia. }
  destruct S3 as [M3 T3].
  split; [|apply ticks_ok_wr8; exact T3].
  replace (r_base r + snd p + 1 + 1 + 1) with (r_base r + snd (aadd p 3)) by (cbn; lia).
  apply (rmrep_wr8 _ _ (aadd p 3) _ r M3 T3); cbn; [exact Hr| exact Hk| lia| |lia].
  intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rrdv_mem : forall st stx m (q : aptr) r (x : byte),
  rmrep st m -> get_shadow stx (fst q) = get_shadow st (fst q) -> (forall q', conc stx q' = conc st q') ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m (r_base r + snd q) [x] ->
  rdv pans_mem m stx q = bv_unsigned x.
Proof.
  intros st stx m q r x MR Hsh Hconc Hr Hk Ho Hb.
  unfold rdv. rewrite Hsh. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite Hconc, (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *.
    destruct (m (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). atop_facts.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    (* a worker (A1): a group region is writable (rshadow_rep's wr_at), so its byte is in the overlay *)
    pose proof MR as (_ & _ & _ & _ & _ & SH). destruct (SH _ _ Hr Hk) as [(_ & _ & HW) _].
    specialize (HW (snd q) ltac:(lia)).
    rewrite PImgRun.run_ref_wview_overlay in HW by (rewrite wa_unsigned by lia; lia). exact (HW EMX).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rauxv_ok_pres : forall C m m' B,
  rauxv_ok m B -> rpres_except C m m' ->
  (forall a, B <= a -> ~ C a) -> (forall a, RAUXV_CELL <= a < RAUXV_CELL + 8 -> ~ C a) ->
  rauxv_ok m' B.
Proof.
  intros C m m' B (av & vs & r & rnd & C1 & A1 & A2 & H) HP HB HC.
  exists av, vs, r, rnd. split; [|split; [|split; [|exact H]]].
  - eapply rpres_except_rw_cells; [exact HP| exact C1|]. cbn. intros a Ha. apply HC. lia.
  - eapply rpres_except_bytes_at; [exact HP| exact A1|]. intros a Ha. apply HB. lia.
  - eapply rpres_except_bytes_at; [exact HP| exact A2|]. intros a Ha. apply HB. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rpres_write : forall (C : Z -> Prop) m0 m a bs,
  rpres_except C m0 m -> 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> C x) ->
  rpres_except C m0 (write_to_mem m (wa a) bs).
Proof.
  intros C m0 m a bs HP Ha Hl HC x Hx HCx.
  destruct (HP x Hx HCx) as [E W].
  assert (NE : write_to_mem m (wa a) bs (wa x) = m (wa x)).
  { rewrite write_to_mem_spec by lia. rewrite wa_unsigned by lia.
    destruct (Z.leb_spec0 a x); destruct (Z.ltb_spec0 x (a + Z.of_nat (length bs))); cbn [andb]; try reflexivity.
    exfalso. apply HCx, HC. lia. }
  split.
  - rewrite NE. exact E.
  - intros Hw. apply wview_write_mono. apply W, Hw.
Qed.

Lemma rpres_except_munch_frame : forall C m0 m m' W,
  rpres_except C m0 m -> munch W m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' ->
  (forall x, 0 <= x < 2^64 -> ~ C x -> outside W x) -> rpres_except C m0 m'.
Proof.
  intros C m0 m m' W HP MU WM HW. eapply rpres_except_trans; [exact HP|]. eapply rpres_except_of_munch; eauto.
Qed.
End CANSEC1.
End RMallocKit_A.

Module RMallocKit_B2.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07. Import MM07. Export MM07.MallocKit_B2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rimplT_guard {R} o t (c : bool) (k bail : Malloc.M R) s Q ms :
  (c = true -> rimplT o k s Q ms) -> rimplT o (guard t c k bail) s Q ms.
Proof. intros H. unfold guard. destruct c; [apply H; reflexivity| apply rimplT_undef]. Qed.

Lemma rimplT_rd8 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q)) s Q ms -> rimplT o (rd8 st q k) s Q ms.
Proof.
  intros H. unfold rd8. unfold rdv in H.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h]; [exact H|].
  apply rimplT_peek. rewrite peek_ok_pans. exact H.
Qed.

Lemma rimplT_rd16 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q + 256 * rdv pans_mem o st (aadd q 1))) s Q ms -> rimplT o (rd16 st q k) s Q ms.
Proof. intros H. unfold rd16. apply rimplT_rd8, rimplT_rd8. exact H. Qed.

Lemma rimplT_rd32 {R} o st q (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (rdv pans_mem o st q + 256 * rdv pans_mem o st (aadd q 1)
             + 65536 * rdv pans_mem o st (aadd q 2) + 16777216 * rdv pans_mem o st (aadd q 3))) s Q ms ->
  rimplT o (rd32 st q k) s Q ms.
Proof. intros H. unfold rd32. apply rimplT_rd8, rimplT_rd8, rimplT_rd8, rimplT_rd8. exact H. Qed.

(* [comment removed for export] *)
Lemma rimplT_if {R} o (c : bool) (t1 t2 : Malloc.M R) s Q ms :
  (c = true -> rimplT o t1 s Q ms) -> (c = false -> rimplT o t2 s Q ms) -> rimplT o (if c then t1 else t2) s Q ms.
Proof. intros H1 H2. destruct c; auto. Qed.

(* [comment removed for export] *)
Lemma rrdv_range : forall o st m q r,
  rmrep st m -> (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  0 <= rdv pans_mem o st q < 256.
Proof.
  intros o st m q r MR Hr Hk Ho. unfold rdv.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - exact (proj2 (rmrep_shadow_read st m (fst q) r (snd q) v MR Hr Hk Ho E)).
  - apply pans_mem_range.
Qed.

(* [comment removed for export] *)
Lemma rrdv_cur : forall o st mX q r (x : byte),
  rmrep st mX ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  (forall h, cell_read (get_shadow st (fst q)) (snd q) = Unknown h -> o (wa (r_base r + snd q)) = mX (wa (r_base r + snd q))) ->
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) mX (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof.
  intros o st mX q r x MR Hr Hk Ho AG Hb. unfold rdv.
  destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st mX (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) mX _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite (AG h eq_refl).
    destruct (mX (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). atop_facts.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    (* a worker (A1): a group region is writable (rshadow_rep's wr_at), so its byte is in the overlay *)
    pose proof MR as (_ & _ & _ & _ & _ & SH). destruct (SH _ _ Hr Hk) as [(_ & _ & HW) _].
    specialize (HW (snd q) ltac:(lia)).
    rewrite PImgRun.run_ref_wview_overlay in HW by (rewrite wa_unsigned by lia; lia). exact (HW EMX).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rwview_ext : forall m m' a, m' a = m a -> wview (run_segments psegs rc_inp rc_sp rc_mb) m' a = wview (run_segments psegs rc_inp rc_sp rc_mb) m a.
Proof. intros m m' a E. unfold wview. rewrite E. reflexivity. Qed.

Lemma rwr_at_agree : forall m m' A n, wr_at (run_segments psegs rc_inp rc_sp rc_mb) m A n -> agree_on m m' A n -> wr_at (run_segments psegs rc_inp rc_sp rc_mb) m' A n.
Proof.
  intros m m' A n (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite (rwview_ext m m') by (apply AG; lia). apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree' : forall m m' A cs,
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree' : forall m m' A ws,
  u64arr (run_segments psegs rc_inp rc_sp rc_mb) m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr (run_segments psegs rc_inp rc_sp rc_mb) m' A ws.
Proof.
  intros m m' A ws [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree' : forall m m' A bs,
  u8arr (run_segments psegs rc_inp rc_sp rc_mb) m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr (run_segments psegs rc_inp rc_sp rc_mb) m' A bs.
Proof. intros m m' A bs [HB HW] AG. split; [eapply rbytes_at_agree; eauto| eapply rwr_at_agree; eauto]. Qed.

Lemma rstk_agree : forall m m' lo hi, stk (run_segments psegs rc_inp rc_sp rc_mb) m lo hi -> agree_on m m' lo (hi - lo) -> stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & HS) AG. split; [exact H0|]. split; [exact H1|].
  intros a Ha. rewrite (rwview_ext m m') by (apply AG; lia). unfold mrd. rewrite (AG a) by lia. apply HS. exact Ha.
Qed.



(* [comment removed for export] *)
Definition rgrp_region_addr (st : mstate) (a : Z) : Prop :=
  exists rid r, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup /\ r_base r <= a < r_base r + round_up_pg (r_len r).

Lemma rmrep_transport_agree : forall st m m',
  rmrep st m ->
  (forall a, 0 <= a < 2^64 -> rrepfoot st a -> m' (wa a) = m (wa a)) ->
  (forall a, 0 <= a < 2^64 -> rgrp_region_addr st a -> wview (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) <> None -> wview (run_segments psegs rc_inp rc_sp rc_mb) m' (wa a) <> None) ->
  rmrep st m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_PM22 ()) [] "#+GEp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001WS10g002:S11g002XS12Q!s%1g003=S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003bS1;Q10Q11Q!sP%<O1S1=O1S1>pB1000Q1:Q1>i201xpB1120g004DS1?p,4RCa1p,2rcf2f1O4g0064S1@g006OS1A!sH03O3Q!sA$8ES1B!sA1f2O4!sC%:9S1C!t$1!s^'<1S1D!s^;=gS1E!sC&!s>$3g00?^S1F!s;0O2!s$%g00AUS1G!sc%B3S1Hg00BOS1If0O2S1Jg00BmS1Kf0g00CIg00CfS1L!w,$!v}&MQ1LQ!vo%NO2S1OO2O2S1Pg00DDS1Qf6f1!t9$F9S1RQ1>f5g00FSS1Sf2O1O1f6Q!s1'O3!w4%!s+%i211a!w4$1Q1GQ!sy$H0S1Tf7!sy&J;S1UQ!s|$g00JTS1Vg00KQg00LJg00N4!un&O1g00OT!s4/Q3!s4+O4S1Wf7!tU'3g00RRS1XQ!xq%YO3O1Q!t7'Q1VQ!sT'3O1O3Q!sG%!u0/!s++!u1$!y:16f4O4!sM/f0Q!y;25!x[$Q!y626f5!xV$Q!y12!sT'D!sT:!y#+6!sQ%F!s60!xz'!t?67f6!t?86!t?8!sT,!t?+7!sQ%F!s60!t='GQ1PQ1Qf:f1O2!vy%f9!xx+f:!y':!x~/Q1Tf;!se%!wc1;!x9+Q!x+9;!x+[:f8!x+5!vU19f8!vU89!vU8:f9!vU3:!sQ%F!s60!wl-!s}1:!s}8;f:!s}3;!sQ%F!s60!wR1>!wR-=!wR,>!wRJ?!wR7?!wRC?!wR[>f<!wR5!v;1<!v;8>f=!v;3>f=!v;0!s6$!w8+!se1?f>!se3?f>!se0!s6$!vx/B!vx-A!vx,B!vxJC!vx7C!vxCC!vx[Bf@!vx5!u{1Af@!u{3BfA!u{0!s6$!v`&!sK+CfB!sK0!s6&!vF'F!vF-E!vF,F!vFJG!vF7G!vFCG!vF[FfD!vF5!ua+EfD!ua0FfE!ua/I!ua-H!ua,I!uaJJ!ua7J!uaCJ!uaKfC!#:42IO!#?i%S4S1Z!sA0J!sA'TgS1[g00UES1\!tG$;Q1\O1g00VlS1]Q1[Q1\g00W@S1^Q!sR$WTS1_g00WmS1`Q1\O4S1ag00XKS1b!sW$_Q!s?+cf1g00XdS1dfLO1O6g00ZLS1eQ1\!#@B$f!~Q&KQ1Ig00ZnS1gf1O1!zG&RQ1Gg00\SS1hQ!s@%Q!#@_%!s%28!#@n$i!wQ$!s$$S1jO2Q1!v#%Q1H!t0%]3S1k!t0-Hg00^WS1l!t,&g00_4S1mQ!sL&1S1nO2g00`^S1o!v_$!sb%Rg00bBS1pg00bbS1qg00dLS1r!w2&O1!u#+nO3g00fCS1s!#=Y+S1t!x0%i221r!x5$2i233rid!s3$!u+%[Q1\!s+'!wf+Q!wa'Q1aQ1cf3Q1dfNO1O6Q!vy%!t,$uO3!sZ>2Q1dfO!sZ-1O2S1vO3!zB'[f5f3O3!v0$fc!v^$!vB$5O1Q!v=%5!v=%w!v=$g=S1x!zj$2!sR,3!sR+!#EU%yO2Q1x!s`$2O2!uv%S1z!{7/i242r2!uy$4i254rid!s4%5i262r1!s2$6i274rid!s4%7!{5%i0!uX$GO2S1{g00iPS1|!uy'|!uy&{Q1|Q1^g00k5S1}g00lX!zu'Gg00m6S1~O4S20g00mO!{8-GQ1~g00n0O6S21Q1|O4S22Q1bQ1}Q20Q!s:+3!{\$nNS24!{\%!w$$|!{W$25O3g0104S26!wS$\!{N'!wm8g010N!uL%f3O3S27!xY-fO3S28!{C-10k!sR/9O2S2:!sF'lQ29Q!{y%!wX$0!wX$2;!|x-Q1h!sK,!|F'U!{Q$11HS2<g012nS2=f0O1g014SS2>O3S2?O1!t2$xf0O1!xj&0O1Q29!{T'!{X$2@O2pB012!xj+i282a!{c%8!#61&{g0169S2A!v5&2A!x%+2AQ1^!w5,2AO4S2B!wI0!s:%Cf1g017^S2D!wI,2A!wI%EO3Q!wD/!vb%2?!s+$!vN2LQ16O1S2FO2Q!vJ%!vG-!s<$1I!~2'S2G!uV592gh!uP$9i2:1b!s1$:!#DM&!#:>0KfIO4f0Q!#7U1LO!~i/!~/<1!~/-fO3Q!#3e&!#3`$!#3YWQ!st%!#3OER!sP%vO3Q!~+1!}~%!}v%!}p%!}h+!}B'!}V622Q23f1Q24!uH&25!wz2!t^<Q!|1%Q!|1-HQ!z75!z12Q!z+:2BQ2Cf1Q2D!tW'!yS4HQ!xe5!x_%!xZ1!x0JP!x0pR!x0LS!x0|P!x0YR!x0-I!x0hP!x0:I!x0F!}b3OfM!}b%!xBGR!xBpU!xBLV!xB|S!xBYU!xB-J!xBhS!xB:J!xBH!w>PV!w>LW!w>|T!w>YV!w>-K!w>hT!w>:K!w>D!|X3SfQ!|X/!wPGX!wPLY!wP|W!wPYY!wP-L!wPhW!wP:L!wPF!ubJX!ubYZ!ub-M!ubhX!ub:M!ubB!z23WfU!z2%!utGZ!utY\!ut+!uqh[!uq9!tTC]!tT-!vABGg019ES2Ng019eS2OO1g01;HS2PQ1Wf[f1f0O4S2QQ1G!tI$Hf3f0O2Q1Kf0Q1lf3g01<lS2Rg01=LS2!#Xg&2S2T!#6n$Qf_f1!tL01S2Ug01?3Q1Wf]f3f2f1O5!t,%Q1If3O2S2VQ1HQ2TQ!#nl$g01@]f^f]f4f3f2!t\,5!t\05Q2RQ2Sf4!tR%O2O2fIf1g01BhS2W!#Tx%!t8'!#VR7!s%Tg01DTS2XQ!s%812Q!sA;!sS6!#S8$2Y!s,%Z!s,%[!#X,+!#X3%2\!s93!s$UQ!#X#,S2]!v/$!s8'!v9k!ue@!u:fS2^!#NB$_g01E9Q2Sf6O!uR$HQ1I!xz&!s8$!yX$E^Q1MQ1NO2S2`!#\m$Q1MO2S2a!sX&1N!yc$!s1$O!zr'S2b!s/'c!sN'!s\$dg01FFS2eg01Fb!t&%f1O3pB0000i2;2Ha!}3$;S2fQ2dQ2e!sf'O!{w0;S2g!zd$GFS2hg01G`g01HF!t9'O2Q2aeO1S2iQ2b!{c$G!}r%HgS2jg01IGS2kg01J3S2lg01J_S2m!sI%KHS2n!s1%L1S2oQ!s%'g01LPS2p!vh%qO1S2rO1S2sO2S2tQ!sf$Q!sa$Q2qO2S2u!s4'pO2S2vO3S2wO3g01LoS2xO2Q2jQ2kQ2l!sb1rO2S2y!s:1oQ!tF$2S2zQ!sp%{O3Q2x!wn$M[S2|Q2kO1O3O3S2}Q2N!s5$g01N;S2~!uD%NYS30Q1Gf2O2S31f1Q!s5%3O2S32O4S33g01O7S34Q1G!sd$OUS35g01P9S36!s;'PdS37g01QCS38Q38g01QcS39g01RCS3:Q!sQ&Q37Q!sG$Q!sB%gS3;!sB:SKS3<!tt%T6S3=!wv$!#}#%2S3>g01TYS3?Q!sA&!u%$@O4g01U@S3AO7Q!t&9Q!s}$Q3@g01U`S3Bg01VGS3C!s<$>!sv&!#3Q&2S3DO3S3EO4Q3AO7O7Q1XQ38O1Q35!t,9!ud8!t[@g01VjS3F!u?$IO2S3GQ3?Q3>!tC&S3H!uCBEQ3?g01WM!s4$!so%MO2Q19O3S3I!u36!ttUQ!td&@!st&!v~CQ3BQ!tI-S3JO8O8g01X0!s^,9O2S3Kg01XRS3Lf0f2Q2hQ1pQ1sO2S3MQ1RQ1pg01YDf0f2O2Q1sO3dg01Z0!vM%f1O3S3NO4S3Oi2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x!#>'$@i2A4__x3!s4$AQ!#37&!#;z%1f0O2S3P!#;}'1!|Q%Q!#M7'HQ1I!s:%R!#^V$f2f3O2!#<{%Q1@Q3RQ1Kf!s8'!#H43?!s+$@!s+$Af0!#71%;O1O1f<f7f6f8O5i2B7__arith!uI$Bi2C6__sat3!s6$Ci2D!s6%2!s6$D!s<'E4cstr!s4$Ei2F5ATOPR!s5$Ff3!uU'SO!uu%;!s+$1g01ZOS3T!#?'$!t_&3O1O1O4eO6i2G2H0!sj$Gi2H2HP!s]$Hi2I1H!s1$Ii2J2cs!s2$Ji2K1A!s1$K!}#$NQ2OO1Q2QQ2UQ!#Ar$\!$1m$!v94J!s+$Kg01\GS3U!#qz2[O!$,06[fYO4S3V!sA$!#|/0YO3S3W!s?$D!sZ7X!sA$!#uI'[!sW%Y!#uL,!s9&ZO2S3[O2S3\O2S3]O2fUQ3UQ3VQ3]Q1@!uN&Zg01\bS3^g01^QS3_!u-'!$4R&1`KS3`!sQ$Q1lQ3^!#?52!#AM$!#@{%3a!#=b%3b!s,%cO2S!|2$alS3ef[O1!#zd$!syF2YO1S3f!#>_,3gO1S3hO2S3ig01caS3j!sy+g01eUS3k!s~E!s++!u&&lO1S3mO!#?s03nO2S3og01g5S3p!u0-!t0B2XQ!ss5qO2S3rg01hmS3s!ss&!wH&!tz?!uu/!sp%tO2S3ug01jcS3v!sp%O!$2r'!y~1\fZO4fQ!{%'Q3^Q!xO']!xO&!wO&]Q3dQ3ef^!wf1]Q3iQ3j!s=-k!s=&oQ3p!s=6rQ3s!s=&!tC%]Q3uQ3v!s:%!tv,!t/'^!tF&_!tF1^!tF&_!t/1^!tF&!s=5!tF$_!tF-^!tF&_!tF,!v<3`f^O4f0!tA&`!tX&a!tX1a!tX&b!tA1a!tX&!s=5!tX$b!tX-a!tX&b!tX/!t,'b!t,&c!sn1b!t,&!s=5!t,$c!t,-b!t,&c!t,'!u]3dfb!u]-d!t?&e!t$1e!t?&f!s=4!t?$f!t?-e!t?&f!t?,!sU'f!sl&g!sl1f!sl&g!sl-f!sl&!s:$!u'5hff!u'%!sg$h!s~&i!s~1i!s~&j!s~-i!s~&j!s~'!sS'j!sS&k!sS-j!sS&!s:%!tQ2lfj!tQ-l!se&m!se-m!se&nO1O4g01l_S3wQ1Wfn!yb&oO1f=!#Rj,Q3dO2S3x!#tL%3dg01nFS3y!~[$5O1S3zQ2Rg01ncS3{Q1:!sl&O2!#R_$!#=I&!t5%o!x:&pO1f:!t50iO2S3|!t5'iQ3yQ!t$$Q!s{&!sZ$!s{2g01oCS3}Q1Wfp!w7&qO1f7!t$0oO2S3~!t$'o!sz'=!sT&!sz%!tu+!ss$q!vY&rO1f4!ss0rO2S40!ss'r!ss-!sT$!ss0g020iS41g021ES42!uA'efs!sL$4!xZ%!vz,!uk+f0O1O2S4!#A%+i2L1npB012Lf3Q!#M[,!s%~!s%BsO1S44O1S45O1S46O1S47O1S48!#8O149!s71O1S4:!s95;!s95<!s95=g021dS4>!vc$6!v`;Q4=O1S4?O2S4@O2S4A!xP'41Q!wQ,jft!wQ/!z>-!wB-!w=+!tK$3bS4B!s]$6!sZ4!t8$C!t85!z&$u!t8/!zN0!x]%!t<4;g025_S4D!sa$6!s^5Q4;O1S4EO2S4F!tD8sfv!tD-!zw1!tD>7`S4G!sa$6!s^3!t<%H!|>+!#ED&u!#=A-wO2S4I!#:3-u!#3f%wO1O4S4J!s@0!~q$!s@&K!#5V+u!~1&!s@&L!s@0!}V$!s@&M!tR,uQ3v!s='NO2S4OO2S4PO2S4QO2fLQ3^Q4IfI!#KS'Q3^!#`P-Q3^!#Hi$!uB+xO!#b/%!~1&9_S4Rfyf1Q!#`^+2_g02;XS4SQ!#`i7!#_D%!#CU0!s>/!s;&!|\$T!{[5U!s/'V!s>1Wf2O2S4X!#Ly%lQ4W!u4$o!s%~2o!|j$!s$aS4YO1S4ZO2S4[O2S4\!#;?$!uA13cO2S4]O!u[$^g02<?S4_Q4XQ4\!sQ21Gf0!{&$0Q3cO1S4`O2S4a!wx$<hS4b!s\$XQ2hp-0Q4XO2Q1R!s1%Q4XO3eO3g02=NS4c!#Qa&K!s{/!s4$Q1Gg02>3S4dQ1K!#ON$O1i2M1y!sM$M!sS%S4ef2!#T9%!#[c$4fQ4[Q4ag02>QS4g!#Ro,!s%+l!t=0!s19l!sS&!t$$g02?7S4h!tg+?ZS4i!#SU$0O2O4O2i2N1m!sc$N!~?%S4jQ4W!y=$!s^$4WO2Q4ZQ4`g02@>S4kQ42!tc,2RQ2R!t[:4!uW&!#3P'!us'lQ4YQ3c!sD&3cO2O<OBO<O6f1O4Q4^Q!|5,I!xX'qO2S4mO2S4n!#3r%4m!#3r%oQ1!}{$p!y9&!sG-1LQ17O1S4!se$r!#4C%S4sQ4_Q4nQ4p!sU1!u4-qO1S4tO2S4u!s]$Q4b!sX$n!y9'n!y9,nQ4n!y9$Q!y4,H!v50H!s=&4dQ3PO1!x|1vQ4oQ4uQ!xf_4j!v/$m!w~'mO!$7|&!s=$O3eQ4EQ4tQ!x0OlQ4;Q4q!sz'qO2O<S4wOBS4xQ1OQ1O!sA&!v?$!t=%!s=$O3eS4y!xA$4O4S4zQ4s!xD7nO2S4{O2S4!#;l&4{!xD&}!xD&~!xD&!sG/qO2S50!x<'51!x<$|Q4~!sM1tO2S52!x+,|Q4|!x+'|!x+,|Q4|!x+C4vQ4}Q52!wjd{Q4{!vn'{!wj,{Q4{!wj-wOBS53!w%&!vg&6O4S54Q51!vg7hO2S55O2S56!uw&55!#?U$57!vg%58!vg%!sG/!#AC$!#:&-3lO1S59O1S5:O1O1S5;O2S5<O2S5=!w7+>Q4_Q56Q58!su7!uj,5;O1S5?O2S5!tY$A!wR+56Q56!wR&56!wR+!s=$!wRF57Q5A!wRc55Q55!wR&55!wR+!s=$!wR$@Q5@!t393y!t3E!sJ$Q!#73&Q!#7-&Q4iQ3y!#7%+!sT$!#6|%Q3zQ3z!#5o&zO2S5BQ4?Q5?!}mS=Q5;!uQ';!#6_$S5COBS5D!yl18O4S5EQ5>!yl04]O2S5F!|Z']!ya&!~G%S5H!ya&!sG-!y9%I!y9+J!y9$FQ5H!sM1!sn$K!xv,FQ5F!xv'F!xv,FQ5F!xvGGQ5K!}Jd]Q4]!wl']!}J,]Q4]!xv,!v\%L!v\1:O4S5MQ5JQ2`Q2cQ2fQ2gQ!#u['!#s'%!#r|&!#r]%1O2S5NQ!#rS%!#oOm!#nY%4WO2S5O!#md/S5P!#mgGC!yH$O!sp&3cO2O3S5Q!#oHK!t5X!#4/$3g!#3w$RO2O3!#o>+5SO8Q3KQ3O!#n5$!#n%$!#mx$!x5$?!si$!zx$4W!#Hy+!#DE$!s?,1!s?%1!#60%!t5$!zh$T!#m+-f0f;f8O2S5U!#l`&O!#lP$7!s6$Oi2P!s6%6!s6$P!s<'Q2B!#kc$Q!s+5i2R3Ha!sE%!#lt%!#Jz+!tf/3^!tf-Ve!#m60O4Q3UQ4JQ4Qg02@cS5Wfv!#MN-fEg02BlS5XQ42Q4=Q42Q3TfwfvQ3dQ43O4!#3l%!vN+3d!vN-AO2O2fa!#K~1!~u,4]f!tf$Y!#G}$5GO2S5Z!~h&!s;'I!u2%[!~\$YQ5Z!sA,K!~P&YQ5Y!~P'Y!~P,YQ5Y!~P3!#H02!#G^%4f!~W&5L!#Dd&S5\Q5[Q!#?O$!#;l$!#5+$!}TN!}Jy5Q!#w}T!|,%Qg02CJS5]!~9,!#8b$^!s4&5;!}U%_!|>0`!}Z,J!|IN]!xy,!x4'a!#8_'!#4b$b!zg&!#81%c!|G/Q!|?'!{w%!|'/!{};!{v05ceQ!#S=5Q!xF~!xF,!vR-!#3uH5aQ!#3>0!uudVeO3!~N1Q3T!~>'4@O4e!#aT+w!#ZQ$>!s/$6O6!~v$KQ4PQ!~q'!#Y#&fAQ!~l7i!~l9i!~l-C!~lB55!~l%d!~<&7O2S5e!~l&!s;'=!y?%f!~l$dQ5e!sA,A!~l&dQ5d!~l'd!~l,dQ5d!~lN7Q5AQ5D!~l,gQ5f!~l~!~l\!#<O2h!}x%h!#3&ZhQ!~\2i!~\X5!$?L,!w|'jQ!~@~!~@/!wr~!wr+!v6-!~@Jj!~@~!~@3i!~@1j!~@'B!~@0LQ4Og02CmS5k!s^%!#d+&f=!~E';!~E/!#ga'!~I5o!~I-F!#>7B{!~I%l!}q%4}O2S5m!~I&!s;&50!yK%n!~I$lQ5m!sA,2!~I&lQ5l!~I'l!~I,lQ5l!~IM!#T4$53!~I,oQ5n!~I~!~Iln!~I%p!~I[p!#IU&qO2S5q!~T0r!#>2X{!~T-!x/&s!~T~!~T0!w}~!w}+!v6-!~TJs!~T~!~T3oQ4E!~T'=!#o-&2Q4D!~T0MQ4NQ!~O'!#o;&f9!~O8r!~O=r!~O-H!~OCm!~O%t!~O&oO2S5u!~O&!s;'r!yF%v!~O$tQ5u!sA,u!~O&tQ5t!~O't!~O,tQ5t!~ON!#dI$x!~O,wQ5v!~O~!~Olq!~O%x!~O[xQ!~D2y!~DYm!xi-!w|&z!~D~!~D0!wr~!wr+!v6-!~DJz!~D~!~D3r!~D1s!~D'G!~D'fL!#z4+f8!}i-u!#yn0u!#yn&vfx!#u}%!$68$!w?7!#`[+!#gF$tO2S5!#=^%|Q!#un&5{Q2RQ49O1S5}O2S5~O2S60!~H&!sN1FO2S6!tA$S62!~S$|Q60!sL2!}{-2FO1S63O2S64!~n&|Q5!#kF&5!#kF+!s=$!#IbM~Q64!#fyc{!uJ$!#dN$!#kM+!s=$O3eQ5}Q63!#eJR9Q2F!#uI&F!#u'162!#4`~!#4`jtO2O3S65!#4`Y65!so&!uu$3!#ak4!#`ZN5!#@',!z6%!}kw!}i/O4!s$,i2S2B5!sP$Si2T2B4!s2$Ti2U2B!$N{$Ui2V2B!$Nw$V!sP%!sJ%!sD%!s>%!$<02ofmO4ei2W2C6!tD$Wi2X2C5!s2$X!#m+$n20010!s#$12!s/&!sF$Ii2Y2C!#=r$Y!sR+1!sR;Z2C!uV%Z!sRE[2C!#nH$[!sRE\2C!#z_$\!sR=Q3UQ3WQ3!$o0$!$Mm&2F5S66Q2jQ2Og02GfS67g02IIS68Q1IO1O1!{`$OO1O3S6!%Pd%!se,K9S6:!se+LoS6;g02NRS6<!se6=!se3PBS6>!se+R1S6?Q68Q1j!s`3@!s`3STS6A!s`%Q!s[$g02UGS6B!s`3C!$L2,6B!sX+g02W<!#7E%!sW1D!$G#+!$RT0ZO3f!$3~&\Q66Q!v,1]Q6:Q!uY1]Q6>Q!u21]Q6AQ!tc-]Q6BQ!tB/!sO'^!su5^!su5^!su2^!su/!u73^O3f0!sO&`!t,5a!t,5a!t,2a!t,1!sM'b!s`5b!s`2b!s`,!te3b!te-d!sp5e!sp2e!sp/!sK'f!sK2f!sK'!t;3f!t;-h!s[2i!s['S6E!$;,+i!xY5i!v['S6F!s<0!u2%S6G!s<0!t3%S6HQ6EO2S6IO2S6JO2f@!t%%f=!#6c+66!#?J/66!#?J%69!#?F+g02X_fm!#?H<LQ!$TP1!$9<16Kf2O2S6L!#>h'6K!t6$sO1S6MO2S6NO2S6O!w%%!sN11L!$:T$6PO2S6Q!#?f$RQ4_Q6LQ6O!sT3!#=$+6PO1S6SO2S6T!#?f$6LQ6L!#?f%6L!#?f'!s=$!#?fL6NQ6T!#?fb6K!uz$hQ1GQ6KO2Q6MQ6S!#?WQ2sQ6P!sk'P!#?W2RQ!#?,~!#?,0F!u>'S6U!#>zZU!sm'P!#xN06V!#>}'6V!#>}L6K!#>},!$fv-6K!#vq+!s?%!#xN14f1O2S6W!s~$B!#>q/!|C+!#w[-66!u&%2O2!#wX76FQ6Jf@!}{%f9!tq-:!}31:!}3'=!}30ZZ!}3A!$D&-!$Cv-4UO1S6XO1S6YO!$AS06Z!}H%[!|J,Z!$C^&!$v+$6\O2S6]O2S6^!}M&!sS01L!$q7&6_!}J%`!}J$[Q6^!sQ3!z~-!s\&1S6aO2S6b!}O&[Q6[!}O'[!}O,[Q6[!}ON]Q6b!}OdZ!v%$!|b%ZO2Q6\Q6a!}OS!ve%!ue'!$;&&!vQ'O<S6c!}a/`Q!}a~!}a8ZO2S6d!}a[d!$'>,!xs&e!}i0f!}i,f!}iNZ!}i-_!}i/Z!}i-_!}i3Q!}a?:!}a1:!wL-!}f<GQ6If@!#<M$f5!tn->!}f1>!}f'@!}f0\R!#;sO!}i%6X!}Y1O1S6g!}[%h!|[,gQ2RQ47O1S6iO2S6jO2S6k!}V&!sN03zO2S6l!}Q%m!}Q$hQ6k!sL2!zu-3zO1S6nO2S6o!}L&hQ6h!}L'h!}L,hQ6h!}LNjQ6o!}Ldg!ur$!}L%gO2Q6iQ6n!#TNR7Q3zQ5BO<S6p!}5/!%'=$!}5~!}54gO2S6q!}5[qQ5^!|}0!#i\+6r!|}Ng!|}-l!|}/g!|}-l!|}P>!|}1>!zF$!|x=HQ6Ef@!#F1$f1!ti-A!|x1A!|x'C!|x0^L!|xJ!$XX1!s8/2XQ16!}23!}>1s!}>%t!|H,sQ!}6%uO2S6v!}6&!sF0!}6%w!}6%x!}6$tQ6v!sL2!|~%y!|~&tQ6!#jM&6!#jM+!s=$!|~NuQ6y!|~dsQ6s!|~'s!|~+!|E1x!|E~!|E9sO2S6z!|E[z!|E3{!|E,{!|ENs!|E-w!|E/s!|E-w!|EPA!|E1A!|E=f@!#PD$f0!t`-B!|<1B!|<'D!|<0`E!#:6L!|9%!#Df4|!{q%}!{',|!{q&~O2S7!#g`%!sF1!{q$7!#g`$72!{q$}Q70!sL2!{q$73!{q&}Q6}!{q'}!{q,}Q6}!{qN~Q73!{qd|Q6|!{q'|!{q972!{q~!{q9|O2S74!{qZ74!{q275!{q+75!{qN|!z7,!xO%!s?,!{7+!s?%!{qLB!{q1B!{q=!#f%+]2G!#do$]i2^2G!#dO$^!#d{D_2G!sz%_!sRE`2G!#dO$`!#dODa2G!#dO$a!#dOAXQ3[Q1}!%Su5}!%Su1]!%Su'fLf2!s}$3Q!#`u+g02b@S76f^!}W$77!#c21cc!#b['O1S78!#bw-eIS79f^g02g9S7:!%~D$O1!sI'7!sh%h^S7;!%~:$O1Q69O3!s$$4!w~$!y#%J!xx$g02jE!~K%<!tm&_!|~$lQ76f`f4O2S7=g02kjS7>O2Q3yg02mQS7?f1O2S7@O2g02o9S7Af`g0311S7B!s0$2\S7Cf4!sq$>Q7@O2S7D!y4%!%9=&i2b1k!y}$b!v:'!sU$7!#>N212Q!%PF0S7E!%Ho%Og034?Q4;g035bQ4;O1O2!#f2,7F!#bp2^Q76f_f3O2S7G!vW&!w'-Q79f_Q7:f2!vy5Q7;!%Ug%!vt6!v`+`!v`,af5O2S7HQ!v[$7@O2Q7AfaQ7BfaQ7Cf5Q!v23!v,0^!sm$GQ!ud$!u@%g037US7I!%2$2f4f3O6!#fB,7H!uR9aQ7:f4!uR94!uRDc!uR,df8O2!uO1dQ7BfdQ7Cf8!uOAa!sj&bf6O2S7J!uX/!tA3d!tA,ef9O2S7K!tD1eQ7BfeQ7Cf9!tDAb!sm&cf7O2S7L!tD,Q!vo2dfbf8f7!vo$!tZ/f!tZ,gf;O2S7M!tZ1gQ7BfgQ7Cf;!tZAe!sm&ff:O2!tW-!#h&'eQ7M!x09gQ7:f:!x09:!x02S7N!x35g!u<,if=!x3/S7OQ7AfiQ7BfiQ7Cf=!u<+S7P!u?1S7Q!uB0M!u<$S7R!u?$S7SO2f<!s=$N!#TG-76fhf<O2S7Tf0O2S7U!#AC'7T!#AC%!um8hQ7:f;!um9;!zw31!#B&+39IS7Vfif1f=f<f;!#B3976fjf>O2S7!$|6$7!$yH+7WQ2RQ4:O1S7YO2S7ZO2S7[!zi%!sN11LQ5!sN$\O2S7!$zK$7^Q4_Q7XQ7[!sT3!#@O+7\O1S7_O2S7`O2Q4dQ7XO1S7a!#AtG7ZQ7`!#Atb7W!u`$h!yB$WO2S7bQ7YQ7_!#TjR:Q7\!sn'\!#ia17^!sk'!#B`12~Q1GQ31f1g03;CS7cQ1GO1O4S7d!#Bzw@!%U-07e!sVB>!#Br+3@!#Ca%!uU$3S7f!$%u4!tb:!t5X1j!#k,07g!#C~B!s+$@!wy'@Q1Hf0!#=H$h!#C6&f!z3$2S7i!#;f&1H!%SB%7j!zd'f1!tK%!s<$k!#DG-!s+$@f0f4Q76flf@O2S7lf1O3S7m!#Da,G!#Da$O!$%x$I!s+$!#VQ%7QQ7S!ve$<f>Q7OQ7PQ3S!u$+!|3$]Q!%>\$3bO1S7n!tm%oO2S7p!#M_/7p!}Z$<O1S7q!u#%Q7Vfkf1f?f>f=!$60<1lQ7l!v%$Q3yQ7nf4!ud%r!t:%s!}g,rQ7qO2S7tO2S7!$AY%!sF2n!vJ'v!~R$sQ7u!sI2!~R/nO1S7wO2S7x!~R&sO1!~OItQ7x!~OdrQ7r!}_'rO2Q7qQ7w!~LS<Q7n!sk'n!~L3v!sn-!%d}1!%ej%g03;aS7y!s1%<J!sn'S7zQ2uO3Q2vO3!%d|%!sj4!%e^&!se$Q7zQ2z!sX3!#3m$!s7%!$qP&3!$6^|7fQ!$fB-!u@%{Q3D!#<|$|!#3{/!~iM7|Q7{!$6d6!u7o!%b2$D!tkID!tk$!#mq&!#j='5!%B}'S7}O2!u#57gO8!#4lH!s+$!%`}2!|T$iQ!~a%~!#Q6/7~!}6+Q1@Q2VQ1Kf3Q!tU$!#56&2f3O2S80!sA%1lf2!#56'!#53'!#591!s+$Af0f6!#5A$nfBO2f1f5O5!#5=B!u+0!#>1$!#M\%Q7?f2O2S81O2S82f0O2S83!#4|'82Q!#4t'1Qfkf!sM$!#B]-1e!t'&!s\1!#Av-!#Am$jg03=3Q7BfjQ7Cf>!tV$>Q8!#AV%S85!#B10!s[+>XQ!sB<@=!sB4!#Q1$3Aa!s@%1!s@4CG!s@4!#RO$3Dm!s@-!#Nx&!s$-!#CS'Q!uyM7AfjQ85!%BM-!sd3O4i2c2Hk!wr$c!s+$bf<Q7RQ7F!#`A-!#Ep$7EO2S8!$0Q08!$0Q&7F!t5-!#ECE!xz&!sy$7!xw%8!#8s'87!%5+$89O2S8!&-d%!sF2!y3&S8;Q4_Q88Q8:!sI3tO2S8<!#9N$88!#9NI89Q8<!#9Nb87Q87!#8a%87O2!%4W,!#8h'8;!s}&!#D62!#Cty!#C>1EO2O3S8=!#75Y8=!$T]0!#54/!#BxR!#Bj%!xa$!#qJ08>!xX+Q!#B\6Q!#BHF!#_]$d2A!#^}$di2e2A!#^]$e!#^]Df2A!#^]$f!sR?212!sx%!#a#$8i2g2a!|g%gQ3XeQ3UQ3YQ3ZQ1}!&2H5}!&2H1]!&2H'fH!#_#'26Q1=!s%$!#Zh,G!#4I/_g03FdS8?!#Z[2;!&T:$!#[\'8@!#X'$R!#?\$HIS8Ag03HgS8BQ1<!~C%LQ2ZO1S8CO2S8Dg03IQS8E!&c4$O2i2h2w8!uY$hO2!tl6_Q7=!tl0`Q8?!&[e$O1Q!tP/Q8DQ8E!&cl$!%82%hg03K<S8!%o<'!#[%&5f0!t40aQ7J!t40bQ8?!&\L%!t485!t4%!sh,bQ7L!sh0cQ8?f6!v_3!#7C2!s|+AQ!vR%1O2Q8CO2Q8E!sd$3Q!u4,!#YF&5!$Bl,7K!tD0eQ8?f8!tD33!tDC4!tD-9O1O3g03M1S8G!wU3fQ7T!t?0hQ8?!#VN&S8H!vJ7;!wX/f5!#Z;7!#Z2&8?!#Z22;f5!u41S8I!u755!u7-:O1O3!#Y'$8I!#|R'!#Xp<8H!t:,6!vH2!#XP-MK!#:0@!#X:48O1S8JO2S8KO2S8L!#X:94TO1S8M!#:'&N!#X7%8L!#X7<8MO1S8OO2S8PO2Q!#X/I8KQ8P!#X/h7bQ8JQ8O!#LVR8Q8M!#:s&M!#LV18NQ!#:lq!#U~W!tf$!#U~,8Q!#:7'8Q!#:7R!#V$/!xR'!s?$!#Ut-!s?'!#:;Yf0!#:=$i3H!#6K%ii2j1R!s1$j!#rHB!}O&!#:7512!#:7+i2k2Hb!sR$!#:1$9!s+$:Q3Ye!&N+C1!&Dq11RQ2<Q2=!#5f$>O3fH!&C9$f0O4Q1@g03OFS8R!#:>$1gf2O!&lo&!#Ea$4!w$,!%5z'!sE$!&C+'Q1Rg03PfS8Sg03RNS8Tg03T6S8U!#jO$f!~4%U_S8Vf1O1O!&t{$3WGS8W!#i_'1gf6O1f3!#S=$1=Q6<!t[$2|!'2E$8XO3S8Y!#gE$!&/#'LQ1iO1S8Z!~0%[!#M-0i2l1v!xM$li2m1o!s1$!$~\%!uj%_!&o['y!ua8!$&c%RQ8SQ8TQ8U!#kT$f2O2Q!uD-Q!u?%!#n,$gf7!u?&!t}$!tc3!t^%!tY%g03XjS8\!#9o&af_f5f4O5f0!to&a!&qx'w!wR=!&vI$8]!t{4ff:!t{<!#m3$gf:!t{KfCf8!'3:&!&xO%!uc&!#Qf%R!tk$h!s;&Q!&wt4Q1k!sU-H!vL,!u>&7!u>%^O2Q!&w`0Q1pQ1qQ!&wQ17O1Q8^O3Q!&wL-!tj08!tj78!tj<8!tj48O1Q8]!t^J!sS&!t^/Q!xJ,ffdf:f9!#AI$!to':!to7;!to<;!to4;!v[+;!v[%_!t{J;O1Q8_!t{1!tV2<!tV<<!tV4<!tV+<!tV%`!tVJ<O1Q8`!tV-!vQ-jfhf>f=!vQ%!tg->!tg<?!tg4?!tg+?!tg%a!tgJ?O1Q8a!tg/!t7/@!t74@!t7+@!t7%b!t7J@O1Q8b!t7+!uv-nflfBfA!uv%!tH'B!tH4C!tH+C!tH%c!tHJCO1Q8c!tH,!s{/D!s{+D!s{%d!s{JDO1Q8d!s{&!uC-rfpfFfE!uC+!t4$F!t4+!#W9%!t1HG!s\+GO!#5+%sO3!#DY03U!#6@%tQ1gfI!sX+I!uD%e!#6L<K!#:x&S8f!#6L/yfM!#6L1S8gQ!#6O'x!uJ&M!#6O$S8h!#6RD!yj-!ts$!wK2IO1Q8eO!%ff%1!$/2-!t{&J!uE%!#o{%!'3S0wQ1S!so&KO1f1O!'4$-!#;h&n1i!tY$nO2!vO&uQ1gfJO1Q8iO4fC!tn,K!tn4L!vu+L!x,'!tw;M!tw%j!tw7z!tw,N!tw:!tr+!tM/MO1Q8j!tD?N!tD%k!tD7{!tD,O!tD@!v6&y!tn&Q8k!&bj$H!sd,!t=&O!u|CQ!t^%l!t^7~!t^,R!t^A3U!w[,Q!w[4QO1Q8l!tT&S8m!tW8R!{K,n!tW>S!tW%S8o!tZ:S8pO2!#Pz$8mQ8p!#Om$8nfgQ8o!$~~4p-0!},'!#KG$!&Vs644O2Q2{O3S8q!#pW8t!#p`,w!#Qb$r!#pO<!#}B$!#}H%0Q1Gf4O2S8sf2Q!#}M+8tf1Q32O4!#`^ZH!#LpG!#nm&S8u!#o}Zg03Z`S8v!sB7f6O6!tVB!$pq$!ux$wQ3?!%%M&^!#od'S8x!tiF!#cEHDO3S8yQ3?Q8w!#c=&!t$`G!vd$@!sr4!#sG\!tz+>O3S8z!#e3G8z!tU$!&Va+O8!s$%!#s/Li2o4__x!$D?$oi2p4__p!#cB$p!|43!#:A+!#kC${!~P$f5Q1Hf4!x%%!'<r%f2!{B%|f5O2!#E=$f!#=p,IQ1lf4f5O2S8}!sG%8!%z'$!#:A3!#:M0!#sc/!s+$!#Mc$pf0Q2]!&hK-mQ1kfW!#5=$~f5Q1gfWO1f4f>f@fLO9!#Sk,C!s+$!&Uo%Q8GQ1[Q1[!&p<Hf1Q1dp+01C!#RK,!'7z&1HQ!':-%!#4t$U!#=$%9!#ot$Q90!s?&0O1Q2;O2S9!#\l%O!&q#,0123fT!tf$!t]EU!t]&B!t]FTO!x6%92!t]&2Q!tN3fSQ3U!t=>T!t=&A!t=%eQ1\fSO!'bd$Q!#UK'S!#UK%S9!#GL'g!s;$8oO2S94!xn$o!#89+!x+&S!#8j'95O2S96O2fRQ3UQ93Q96fQ!s1$4Q95!#8->!#p7lHQ!#5B94O6!~a/!$5UD!~<+!}_N!}C/@Q5bf!|z%f1Q3Q!#\66!{}+1Kf5Q8~O2!{k-O4!{e<!#;q@!vl3!$+B[!vi:5O6Q!#:00!#5UD8y!vlUA!#576@f3Q!#5&$KQ3Q!&7'$3O2!v|<A!w&,HQ1If!zc$7Q!#3u/!$$|/!w00!$TL+!#^F%2O4i2q2Hi!tj$q!s+$n!#`v$r2HW!s6$ri2s2W!#7E$s!#t5Dt2W!s2%t!$Sl=!ut%8fQ8gfF!#_|/!#Jo%yQ!#Ja-!s>,z!#GR,4!#^n-3O1Q8X!$L7&!$,$&!#^[$!se5OO1f5!se/4!se0!vz%4O2S98Q1Kf4!so&O2f0!sp&|!sp&PO1f6!sp/5!sp66!xO$f6!t^'3U!sl&}!#Fs,8O2S99!so,7!so&S9:!sr/7!sr%7!sr&g03[!&dm&f~f}Q99Q9:f!$-O1!#FL$9O2S9;!$%N/9;Q6\!uQ&if1!$;u0!#7U$:O2S9<f1O2S9=!#P;%lQ9<!s_$S9>O2S9?O2S9@Q1@Q!sI1!$z%+9AO2S9BO2S9CQ4_Q9=Q9?!sT26aO2S9D!$%?$9=O1S9E!#n2@1f!$}]%!tm%FQ9>Q9D!#n<b9<Q9<!#mW%9<O2S9G!%#W%!$~_'0O4S9HQ9C!#I^D!#Ia;5O2Q8r!$;7:!sJ%6O2Q8q!$;%>!#IR$8tf1!#I]/5O2f3!#IZ+!#IR\!#FkE!&we&3!x-$IO3S9J!$d2Y9JQ!%$C/!$;D|9I!tkH9I!#L&/O7S9K!tcZ!#9v97O6Q!#K=dE!#K/s>!sr4J!#Ia&!#;<Soi2u4__x!$g6$u!#;P6!#;V%!#IB%1!#6|$L!#4[0L!%+V0Q1@Q97Q1Kf5f!#c,&f7Q1Hf5!#J8,8}!#6~%!#;v%!s\-!#IuD!#I{Bu!#J%,f?!#J'3YO!#`E%YO1f6f4f=f@fBfNO;!#=9:!s+$Rg03]@p+01Bf1fUfTf9fSfRQ4SQ9@Q!#6?19BQ!#5}F!#5s%A!#5sh!#5h$!%5`&!#5m-Q9C!t$0!'/++!$UO,!#4d&s!#4R~!#4R/@Q!#4G$M!$8VY9M!#4GP!#3+-!#~v^!#E@+7!}-+!''8$3MQ3N!#G|%!}:HQ!|x80!#P,$N!$:,/9N!|x6!#AA$!|x+Q!$H&&8|O!$G{C!|A%f0f<!|$&VO1O1f3Q1gfVO1f1f:O6!{z-RQ!#<L$!y],!#I|j!yCGDQ3@O3S9O!yC[O!yC;!#;N@g03_;g03_b!sx'D!sl,!$M`_f!$K?$9P!xU1P!xU3RQ1Gf1g03`ES9Q!$M[$!'x;,!$MA3!x-'3f<f1!#OI/R!ss&:Q9Qf1!#D{%O2O3Q41Q1Gf!$DD$!#my+p+01DfWO!tw$Q8V!$79$i2v1z!uK$vf8Q9Qf2Q!#W{$!sN$!yH%IO9!%kk4!#G1%6\O4e!s6-!&q-'9:O2O1O4eO7f0O4i2w2Hv!se$wi2x2Bt!s2$x!$-V11!$AA11i2y2H!$Jp$yi2z2Ho!s2$!u%%l!s+$m!v5&Fi2{3_H!#M_${i2|3RBC!s3$|!${-D}3_H!s3%}!sSE~2_!'1q$~!sRD303RB!s3$30!$C}A1i312HB!sR$1i323HWr!s3$2!s_=i332r!se$3!wh%ci342H!s^%!#a6$!#\\%Q3Ze!$~{,352TC!s^$5i363WG!sY%6i372WA!s2$7!tE'1!#QB:382DJ!sR$8!sRE92WR!sR$9!sRE:4Hres!sT$:!vTBIi3;2WG!sR$;i3<2A!s2%<i3=2S!wm$3=i3>2G!tL%>!z0?!tL%?2A!sR%?!sRE@2GL!sR$@!sREA2CX!sR$A!sREB2WF!sR$B!sREC2m'!sR$!{T%Ni3D2s!|n$3Do").
Qed.

(* [comment removed for export] *)
Lemma rmrep_transport_agree' : forall st m m',
  rmrep st m ->
  (forall a, 0 <= a < 2^64 -> rrepfoot st a \/ rgrp_region_addr st a -> m' (wa a) = m (wa a)) ->
  rmrep st m'.
Proof.
  intros st m m' MR AG. eapply rmrep_transport_agree; [exact MR| |].
  - intros a Ha Hf. apply AG; auto.
  - intros a Ha Hg. rewrite (rwview_ext m m'); [tauto|]. apply AG; auto.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rpres_except_of_munch_nw : forall C W m m',
  munch W m m' -> (forall a, 0 <= a < 2^64 -> ~ C a -> outside W a) -> rpres_except C m m'.
Proof.
  intros C W m m' MU HW a Ha Hc.
  assert (E : m' (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia; apply HW; assumption).
  split; [exact E|]. rewrite (rwview_ext m m' (wa a) E). tauto.
Qed.

Lemma rpres_except_agree : forall C m m' A n,
  rpres_except C m m' -> 0 <= A -> A + n <= 2^64 -> (forall a, A <= a < A + n -> ~ C a) -> agree_on m m' A n.
Proof. intros C m m' A n HP HA HB HC a Ha. apply (HP a); [lia| apply HC; exact Ha]. Qed.

Lemma ru64arr_pres : forall C m m' A ws,
  rpres_except C m m' -> u64arr (run_segments psegs rc_inp rc_sp rc_mb) m A ws -> (forall a, A <= a < A + 8 * Z.of_nat (length ws) -> ~ C a) -> u64arr (run_segments psegs rc_inp rc_sp rc_mb) m' A ws.
Proof.
  intros C m m' A ws HP H HC. pose proof (u64arr_bound (run_segments psegs rc_inp rc_sp rc_mb) m A ws H).
  eapply ru64arr_agree'; [exact H|]. eapply rpres_except_agree; eauto; lia.
Qed.

Lemma ru8arr_pres : forall C m m' A bs,
  rpres_except C m m' -> u8arr (run_segments psegs rc_inp rc_sp rc_mb) m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> ~ C a) -> u8arr (run_segments psegs rc_inp rc_sp rc_mb) m' A bs.
Proof.
  intros C m m' A bs HP H HC. pose proof (u8arr_bound (run_segments psegs rc_inp rc_sp rc_mb) m A bs H).
  eapply ru8arr_agree'; [exact H|]. eapply rpres_except_agree; eauto; lia.
Qed.

End CANSEC1.
End RMallocKit_B2.

Module RMalloc_fp.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RF_enframe. Import RMallocKit_A.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g _ ref_reserved).

(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x21000 <= b) /\ (b + n <= 0x21000 \/ 0x94000 <= b).
Proof. intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wr8_comm p q v w st : fst p = fst q -> snd p <> snd q -> wr8 p v (wr8 q w st) = wr8 q w (wr8 p v st).
Proof.
  intros Hf Hs.
  assert (E : forall (a b : aptr) x y s, fst a = fst b -> snd a <> snd b ->
     wr8 a x (wr8 b y s) = set_shadow (<[fst a := mkShadow (<[snd a := (Z.land x 255, s_tick s)]> (<[snd b := (Z.land y 255, s_tick s)]> (r_cells (get_shadow s (fst a))))) (r_hav (get_shadow s (fst a))) (r_havp (get_shadow s (fst a)))]> (s_shadow s)) s).
  { intros a b x y s Ef Ns. unfold wr8 at 1. unfold upd_shadow. rewrite Ef, get_shadow_wr8_same. cbn [r_cells r_hav r_havp].
    rewrite s_shadow_wr8, <- Ef. change (s_tick (wr8 b y s)) with (s_tick s). rewrite insert_insert_eq. reflexivity. }
  rewrite (E p q), (E q p) by (congruence || (symmetry; congruence) || auto). rewrite Hf.
  rewrite (insert_insert_ne _ (snd p) (snd q)) by exact Hs. reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)

Section ENFRAME.
Variables (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z).
Let mr := get_meta_rec st2 g.
Let stride := get_stride mr.
Let B := conc st2 b.
Let P0 := B + 16 + stride * k.

Hypothesis MR : rmrep st2 m4.
Hypothesis TK : ticks_ok st2.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st2) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis K0 : 0 <= k < 32.
Hypothesis SPAN : snd b + 16 + stride * (k + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis S31 : stride - 4 - n < 2^31.
Hypothesis NOGRP : forall b' gh, (s_groups st2) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * k - 4 \/ snd b + 16 + stride * k + stride - 4 <= snd b'.
Hypothesis OFF0 : 0 <= off.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : 16 * off + n + 4 <= stride.
Hypothesis Q16 : (stride * k + 16 * off) / 16 < 65536.

Lemma rconc_b : B = r_base r + snd b.
Proof. unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma rsk_nonneg : 0 <= stride * k.
Proof. apply Z.mul_nonneg_nonneg; lia. Qed.

(* [comment removed for export] *)
Lemma rwr8_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o < snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 256 ->
  rmrep (wr8 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) [b8 v]) /\ ticks_ok (wr8 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr8; exact TKx].
  apply (rmrep_wr8 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr16_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 2 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 65536 ->
  rmrep (wr16 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le2 (wz v))) /\ ticks_ok (wr16 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Ho2 Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr16; exact TKx].
  apply (rmrep_wr16 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr32_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 4 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 2^32 ->
  rmrep (wr32 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le4 (wz v))) /\ ticks_ok (wr32 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Ho4 Hv. pose proof rsk_nonneg.
  apply (rmrep_wr32 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

(* [comment removed for export] *)
Lemma wr16_wr8_comm p q v w st : fst p = fst q -> snd q <> snd p -> snd q <> snd p + 1 ->
  wr8 q w (wr16 p v st) = wr16 p v (wr8 q w st).
Proof.
  intros Hf H0 H1. unfold wr16.
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma wr32_wr8_comm p q v w st : fst p = fst q -> snd q + 1 = snd p ->
  wr8 q w (wr32 p v st) = wr32 p v (wr8 q w st).
Proof.
  intros Hf H1. unfold wr32.
  rewrite (wr8_comm q (aadd p 3)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 2)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma renframe_mrep :
  let res := enframe_at st2 g k n off in
  rmrep (fst res) (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
  /\ ticks_ok (fst res)
  /\ conc st2 (snd res) = P0 + 16 * off /\ fst (snd res) = fst b /\ snd (snd res) = snd b + 16 + stride * k + 16 * off.
Proof.
  pose proof rconc_b as CB. pose proof rsk_nonneg as SK.
  cbv zeta. unfold enframe_at. fold mr. fold stride. rewrite Hmem. cbn [default from_option id fst snd].
  unfold aadd. cbn [fst snd].
  (* [comment removed for export] *)
  set (stC := if negb (off =? 0) then _ else _).
  assert (PRE : rmrep (fst stC) (renframe_off_mem m4 P0 off) /\ ticks_ok (fst stC)
                /\ snd stC = (fst b, snd b + (UNIT + stride * k) + UNIT * off)
                /\ s_regions (fst stC) = s_regions st2 /\ s_groups (fst stC) = s_groups st2
                /\ (forall q, conc (fst stC) q = conc st2 q)).
  { subst stC. unfold renframe_off_mem. destruct (Z.eqb_spec off 0) as [E|NE]; cbn [negb fst snd].
    - subst off. rewrite Z.mul_0_r, Z.add_0_r.
      split; [exact MR|]. split; [exact TK|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity.
    - (* [comment removed for export] *)
      rewrite (wr16_wr8_comm (fst b, snd b + (UNIT + stride * k) + -2) (fst b, snd b + (UNIT + stride * k) + -3)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep st2 m4 (snd b + (UNIT + stride * k) + -3) 224 MR TK eq_refl eq_refl) as [M1 T1]; [unfold UNIT; lia| lia|].
      destruct (rwr16_rep _ _ (snd b + (UNIT + stride * k) + -2) off M1 T1 eq_refl eq_refl) as [M2 T2]; [unfold UNIT; lia| unfold UNIT; lia| lia|].
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + UNIT * off + -4) 0 M2 T2 eq_refl eq_refl) as [M3 T3]; [unfold UNIT; lia| lia|].
      unfold UNIT in *.
      replace (P0 - 2) with (r_base r + (snd b + (16 + stride * k) + -2)) by (unfold P0; lia).
      replace (P0 - 3) with (r_base r + (snd b + (16 + stride * k) + -3)) by (unfold P0; lia).
      replace (P0 + 16 * off - 4) with (r_base r + (snd b + (16 + stride * k) + 16 * off + -4)) by (unfold P0; lia).
      split; [exact M3|]. split; [exact T3|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  clearbody stC. destruct stC as [stc p']. cbn [fst snd] in PRE. destruct PRE as (MC & TC & -> & ERc & EGc & CONCc).
  cbn [fst snd].
  unfold renframe_tail_mem. cbv zeta.
  (* [comment removed for export] *)
  set (po := snd b + (UNIT + stride * k) + UNIT * off).
  assert (Epo : P0 + 16 * off = r_base r + po) by (unfold po, P0, UNIT; lia).
  assert (Eq : (P0 + 16 * off - B - 16) / 16 = (po - (snd b + UNIT)) / UNIT).
  { unfold po, P0, UNIT. f_equal; lia. }
  rewrite Eq.
  assert (QB : 0 <= (po - (snd b + UNIT)) / UNIT < 65536).
  { unfold po, UNIT. replace (snd b + (16 + stride * k) + 16 * off - (snd b + 16)) with (stride * k + 16 * off) by lia.
    split; [apply Z.div_pos; lia| exact Q16]. }
  (* [comment removed for export] *)
  rewrite (wr16_wr8_comm (fst b, po + -2) (fst b, po + -3)) by (cbn; lia || reflexivity).
  destruct (rwr8_rep _ _ (po + -3) k MC TC ERc EGc) as [MD TD]; [unfold po, UNIT; lia| lia|].
  destruct (rwr16_rep _ _ (po + -2) ((po - (snd b + UNIT)) / UNIT) MD TD ERc EGc) as [ME TE]; [unfold po, UNIT; lia| unfold po, UNIT; lia| lia|].
  replace (P0 + 16 * off - 2) with (r_base r + (po + -2)) by lia.
  replace (P0 + 16 * off - 3) with (r_base r + (po + -3)) by lia.
  (* [comment removed for export] *)
  unfold set_size, aadd. cbn [fst snd id].
  set (rsv := snd b + (UNIT + stride * k) + (stride - IB) - po - n).
  assert (Ersv : P0 + stride - 4 - (P0 + 16 * off) - n = rsv) by (unfold rsv, po, P0, UNIT, IB; lia).
  rewrite Ersv.
  assert (RSV : 0 <= rsv <= stride - 4 - n) by (unfold rsv, po, UNIT, IB; lia).
  set (stF := if negb (rsv =? 0) then _ else _).
  set (mF := if rsv =? 0 then _ else _).
  assert (PF : rmrep stF mF /\ ticks_ok stF /\ s_regions stF = s_regions st2 /\ s_groups stF = s_groups st2).
  { subst stF mF. destruct (Z.eqb_spec rsv 0) as [E|NE]; cbn [negb].
    - split; [exact ME|]. split; [exact TE|]. split; assumption.
    - destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + - rsv) 0 ME TE ERc EGc) as [MF TF]; [unfold rsv, po, UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - rsv) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + - rsv)) by (unfold P0, UNIT, IB; lia).
      split; [exact MF|]. split; [exact TF|]. split; assumption. }
  clearbody stF mF. destruct PF as (MF & TF & ERf & EGf).
  set (stG := if 5 <=? rsv then _ else _).
  set (mG := if 5 <=? rsv then _ else _).
  assert (PG : rmrep (fst stG) (fst mG) /\ ticks_ok (fst stG) /\ snd stG = snd mG /\ 0 <= snd mG <= 5
                /\ s_regions (fst stG) = s_regions st2 /\ s_groups (fst stG) = s_groups st2).
  { subst stG mG. destruct (Z.leb_spec 5 rsv) as [LE|GT]; cbn [fst snd].
    - (* [comment removed for export] *)
      rewrite (wr32_wr8_comm (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -4) (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -5) 0 MF TF ERf EGf) as [M1 T1]; [unfold UNIT, IB; lia| lia|].
      destruct (rwr32_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -4) rsv M1 T1 ERf EGf) as [M2 T2]; [unfold UNIT, IB; lia| unfold UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - 4) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -4)) by (unfold P0, UNIT, IB; lia).
      replace (P0 + stride - 4 - 5) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (unfold P0, UNIT, IB; lia).
      split; [exact M2|]. split; [exact T2|]. split; [reflexivity|]. split; [lia|]. split; assumption.
    - split; [exact MF|]. split; [exact TF|]. split; [reflexivity|]. split; [lia|]. split; assumption. }
  clearbody stG mG. destruct stG as [stg r1]. destruct mG as [mg r2]. cbn [fst snd] in PG |- *.
  destruct PG as (MG & TG & -> & R2 & ERg & EGg).
  assert (KV : 0 <= Z.land k 31 + Z.shiftl r2 5 < 256).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2^5) with 32.
    assert (0 <= Z.land k 31 <= k) by (split; [apply Z.land_nonneg; lia| apply land_le_l; lia]). lia. }
  destruct (rwr8_rep _ _ (po + -3) (Z.land k 31 + Z.shiftl r2 5) MG TG ERg EGg) as [MH TH]; [unfold po, UNIT; lia| exact KV|].
  split; [exact MH|]. split; [exact TH|].
  split; [|split; [reflexivity| unfold po, UNIT; lia]].
  rewrite (conc_region' st2 (fst b, po) r Hr). cbn [snd]. exact (eq_sym Epo).
Qed.
End ENFRAME.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rpres_enframe : forall (C : Z -> Prop) m0 m4 P0 stride off n k B,
  rpres_except C m0 m4 ->
  0 <= off -> 0 <= n -> 16 * off + n + 4 <= stride -> 4 <= P0 -> P0 + stride <= 2^64 ->
  (forall x, P0 - 4 <= x < P0 + stride - 4 -> C x) ->
  rpres_except C m0 (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16)).
Proof.
  intros C m0 m4 P0 stride off n k B HP OFF0 N0 FIT P4 PS HC.
  assert (L2 : forall w, length (le2 w) = 2%nat) by (intros; reflexivity).
  assert (L4 : forall w, length (le4 w) = 4%nat) by (intros; reflexivity).
  assert (HO : rpres_except C m0 (renframe_off_mem m4 P0 off)).
  { unfold renframe_off_mem. destruct (off =? 0); [exact HP|].
    apply rpres_write; [| lia | cbn; lia | cbn; intros; apply HC; lia].
    apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HP| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  unfold renframe_tail_mem. cbv zeta.
  set (mE := write_to_mem (write_to_mem (renframe_off_mem m4 P0 off) _ _) _ _).
  assert (HE : rpres_except C m0 mE).
  { subst mE. apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HO| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mE.
  set (rsv := P0 + stride - 4 - (P0 + 16 * off) - n).
  set (mF := if rsv =? 0 then _ else _).
  assert (HF : rpres_except C m0 mF).
  { subst mF. destruct (Z.eqb_spec rsv 0); [exact HE|]. apply rpres_write; [exact HE| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mF.
  set (mG := if 5 <=? rsv then _ else _).
  assert (HG : rpres_except C m0 (fst mG) /\ 0 <= snd mG <= 5).
  { subst mG. destruct (Z.leb_spec 5 rsv); cbn [fst snd].
    - split; [|lia]. apply rpres_write; [| lia | rewrite L4; lia | rewrite L4; intros; apply HC; lia].
      apply rpres_write; [exact HF| lia | cbn; lia | cbn; intros; apply HC; lia].
    - split; [exact HF| lia]. }
  clearbody mG. destruct mG as [mg r2]. cbn [fst snd] in HG |- *. destruct HG as [HG R2].
  apply rpres_write; [exact HG| lia | cbn; lia | cbn; intros; apply HC; lia].
Qed.

(* [comment removed for export] *)
Lemma rrdv_agree : forall st (m1 o : mem) (q : aptr) r (x : byte),
  rmrep st m1 -> unk_agree st o m1 ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  ~ grp_hdr_cov st (fst q) (snd q) ->
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof.
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). atop_facts.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    (* a worker (A1): a group region is writable (rshadow_rep's wr_at), so its byte is in the overlay *)
    pose proof MR as (_ & _ & _ & _ & _ & SH). destruct (SH _ _ Hr Hk) as [(_ & _ & HW) _].
    specialize (HW (snd q) ltac:(lia)).
    rewrite PImgRun.run_ref_wview_overlay in HW by (rewrite wa_unsigned by lia; lia). exact (HW EMX).
Qed.

(* [comment removed for export] *)
Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= ATOP
  /\ (G + 40 <= 0x10000 \/ 0x21000 <= G) /\ (G + 40 <= 0x21000 \/ 0x94000 <= G)
  /\ (forall rid' r', (s_regions st) !! rid' = Some r' -> r_kind r' = RKGroup ->
        G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G)
  /\ (exists rid0 r0, (s_regions st) !! rid0 = Some r0 /\ r_kind r0 <> RKGroup
        /\ lr_lo r0 <= G /\ G + 40 <= r_base r0 + round_up_pg (r_len r0)).
Proof.
  intros st m g MR MS G.
  split; [apply rmrep_meta_chunk; assumption|].
  pose proof MR as (WF & _). pose proof WF as (_ & WR & DISJ & _).
  destruct MS as (a & ara & kk & Ha & Hkk & Eg).
  destruct (rarea_conc st a ara WF Ha) as (rga & Hra & Ca & Sa0 & Sa1 & SaL & NK & RaB0 & RaAL & RaC).
  pose proof (rarea_lr_lo st a ara rga WF Ha Hra) as LRa.
  destruct (WR (fst a) rga Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint2 _ _ RFa ltac:(pose proof (round_up_pg_ge (r_len rga)); lia)) as [DA1 DA2].
  assert (HG : G = r_base rga + snd a + (AREA_HDR + META_SIZE * kk)).
  { subst G. rewrite Eg, conc_aadd by (rewrite Hra; eauto). rewrite (conc_region' st a rga Hra). reflexivity. }
  unfold AREA_HDR, META_SIZE, NSLOTS in HG, Hkk. clearbody G.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - intros rid' r' Hr' Hk'. pose proof (lr_lo_group r' Hk') as LR'.
    assert (NE : rid' <> fst a) by (intros ->; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    destruct (DISJ rid' r' (fst a) rga Hr' Hra NE); lia.
  - exists (fst a), rga. split; [exact Hra|]. split; [exact NK|]. lia.
Qed.

(* [comment removed for export] *)
Lemma rregion_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x21000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x21000 \/ 0x94000 <= r_base r).
Proof.
  intros st m rid r (WF & _) Hr. pose proof WF as (_ & WR & _).
  destruct (WR rid r Hr) as (RB0 & RBAL & RL0 & RBC & RFr).
  split; [|split; [exact RBAL| split; [exact RBC| split; intros Hn; destruct (rreserved_disjoint2 _ _ RFr Hn); assumption]]].
  clear RFr. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Section SLOT.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx n : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P0 := B + 16 + stride * idx.

Hypothesis MR : rmrep st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis IDX : 0 <= idx.
Hypothesis SPAN : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis B16 : snd b mod 16 = 0.
Hypothesis SMOD : stride mod 16 = 0.
Hypothesis NOGRP : forall b' gh, (s_groups st) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * idx - 4 \/ snd b + 16 + stride * idx + stride - 4 <= snd b'.
Hypothesis HDR0 : cell_read (get_shadow st (fst b)) (snd b + 16 + stride * idx - 4) = Known 0.

Lemma rslot_facts :
  exists x3 x2 x1 : byte,
    wr_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (P0 - 4) stride
    /\ bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (P0 - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)]
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = bv_unsigned x3
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) = bv_unsigned x2
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) = bv_unsigned x1
    /\ B = r_base r + snd b /\ 4096 <= r_base r
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= ATOP
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x21000 <= r_base r).
Proof.
  pose proof (rregion_facts st m1 (fst b) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). atop_facts.
  assert (CB : B = r_base r + snd b) by (apply conc_region'; exact Hr).
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN.
  pose proof MR as (_ & _ & _ & _ & _ & SH). destruct (SH (fst b) r Hr Hk) as [HWr HB].
  assert (WRs : wr_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (P0 - 4) stride) by (eapply wr_at_sub; [exact HWr| unfold P0; lia| unfold P0; lia]).
  destruct (HB (snd b + 16 + stride * idx - 4) 0 ltac:(lia) HDR0) as [Y4 _].
  assert (WR3 : wr_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (P0 - 3) 3) by (eapply wr_at_sub; [exact WRs|lia|lia]).
  destruct (rwr_at_bytes_exist m1 (P0 - 3) 3 WR3 ltac:(lia) ltac:(unfold P0; lia)) as (bs & Lbs & Ybs).
  destruct bs as [|x3 [|x2 [|x1 [|? ?]]]]; try discriminate. clear Lbs.
  exists x3, x2, x1.
  assert (NG : forall d, 1 <= d <= 3 -> ~ grp_hdr_cov st (fst b) (snd b + 16 + stride * idx - d)).
  { intros d Hd (b' & gh & Hb' & Hf & Hc).
    pose proof MR as (WF' & _). destruct WF' as (_ & _ & _ & _ & WG). destruct (WG b' gh Hb') as (r' & _ & _ & _ & _ & AL').
    clear - Hd Hc AL' B16 SMOD IDX S16.
    destruct (Z.mod_divide stride 16 ltac:(lia)) as [D _]. destruct (D SMOD) as [q Hq].
    assert (E : stride * idx = 16 * (q * idx)) by (rewrite Hq; ring).
    set (w := q * idx) in E. clearbody w. Z.div_mod_to_equations. lia. }
  pose proof Ybs as (_ & _ & YB).
  assert (Y3 : bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (r_base r + (snd b + 16 + stride * idx - 3)) [x3]).
  { split; [lia|]. split; [change (Z.of_nat (length [x3])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 0%nat ltac:(cbn; lia)) as YB0. cbn [nth_error Z.of_nat] in YB0 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 3) + 0) with (P0 - 3 + 0) by (unfold P0; lia). exact YB0. }
  assert (Y2 : bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (r_base r + (snd b + 16 + stride * idx - 2)) [x2]).
  { split; [lia|]. split; [change (Z.of_nat (length [x2])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 1%nat ltac:(cbn; lia)) as YB1. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB1 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 2) + 0) with (P0 - 3 + 1) by (unfold P0; lia). exact YB1. }
  assert (Y1 : bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m1 (r_base r + (snd b + 16 + stride * idx - 1)) [x1]).
  { split; [lia|]. split; [change (Z.of_nat (length [x1])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 2%nat ltac:(cbn; lia)) as YB2. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB2 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 1) + 0) with (P0 - 3 + 2) by (unfold P0; lia). exact YB2. }
  split; [exact WRs|].
  split.
  { rewrite !b8_of_byte. change [b8 0; x3; x2; x1] with ([b8 0] ++ ([x3] ++ ([x2] ++ [x1]))).
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y4); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y3); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y2); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat Pos.to_nat].
    eapply (bytes_at_at _ _ _ _ _ Y1); unfold P0; lia. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x3 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -3) with (snd b + 16 + stride * idx - 3) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y3| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x2 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2) with (snd b + 16 + stride * idx - 2) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y2| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x1 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2 + 1) with (snd b + 16 + stride * idx - 1) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y1| lia]. }
  split; [exact CB|]. split; [exact R4|]. split; [unfold P0; lia|]. split; [exact RC| apply RI1; unfold P0 in *; lia].
Qed.
End SLOT.

(* [comment removed for export] *)
Definition rmalloc_fp (st st' : mstate) (lo sp : Z) (a : Z) : Prop :=
  ralloc_fp (fun k => k <> RKGroup) st' lo sp a \/ new_reg_addr st st' a \/ free_slot_addr st a \/ grp_hdr_addr st a
  \/ fresh_addr st a.

Lemma rmalloc_fp_mono st sta stb lo sp a :
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof.
  intros HR [H|[H|H]]; [| right; left | right; right; exact H].
  - destruct H as [H|[H|[H|(rid & r & Hr & Hk & Ha)]]]; [left; left; exact H| left; right; left; exact H| left; right; right; left; exact H|].
    destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    left. right. right. right. exists rid, r'. split; [exact Hr'|]. split; [congruence|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
  - destruct H as (rid & r & Hr & Hn & Ha). destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    exists rid, r'. split; [exact Hr'|]. split; [exact Hn|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FASTFACTS.
Variables (st : mstate) (LB : list block) (sc n : Z) (g : aptr) (k : Z) (t : N).
Let st1 := set_tick t st.
Let mr := get_meta_rec st g.
Let st2 := upd_meta g (m_set_avail (m_avail mr - 2 ^ k)) st1.
Hypothesis MF : RMFACTS st LB.
Hypothesis ACT : active st sc = Some g.
Hypothesis AV : 0 < m_avail mr.
Hypothesis K0 : 0 <= k.
Hypothesis LBK : lowbit (m_avail mr) = 2 ^ k.
Hypothesis N0 : 0 <= n.
Hypothesis NFIT : n + 4 <= 16 * size_class sc.

Lemma rget_meta_rec_st2 : get_meta_rec st2 g = m_set_avail (m_avail mr - 2 ^ k) mr.
Proof. unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma rfast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof.
  ltac2:(KReplay.run1z (kr_t_PM22 ()) [] "#+dGp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g03`bp,2rcg00dLS10p,4RCa1O1p,2stp,2LBp,2MFO5g03bXg03dPS1!sD%O1O1f0p,2scp,1gp,3ACTO3g0064S12Q12g00B3S13g00BOS14!sR$O2S15g00BmS16!s8$g00CfS17g002XS18Q!s%'g01DTS19g003=S1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%F9S1?g00AUS1@g03f4S1Ag0311S1B!uJ&1gO2S1C!uZ%cO3S1Dg00J;S1EQ1?g03g^S1Fg03@=S1GQ1CO1S1Hg00RRS1Ig00k5S1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg0104S1MQ1J!s%$Mg00UES1NQ1N!ts$3iAS1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$!wi$ES1Qg00^WS1RQ!s%$g00ZnS1Sf1O1g010kS1Tg00TgS1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g01nFS1Zg03k3S1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2O2g03l\!w=$f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g00ZLS1dQ1J!t%%eO3!x+$03bS1fQ1N!sJ$VlS1gQ1UQ1Ng00W@S1hQ1Ug00WTS1ig00WmS1jQ1NO4S1kg00XKS1l!sW$iQ!s?+mg010NS1n!s?$@f1!{L$XdS1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q1Fg01GFS1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g03nSp,2rcQ!#4@@40HQ!#4;11gf3f!t&$Cg042?S1u!}'$43dS1v!~`0w!u_$2Q13Q14g03AaS1xf0!{#%6Q!s2%g00CIS1y!zY'!|R&zQ!zY%{!#4+$|!sq2CGS1}!sq-!s2$Q!sT'~!sT145[S20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#4&%?Q1@g047DS25!sg+:O1O3!#5q$fcS26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq/8mS29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yS%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg0169S2AO1Q1gQ1JQ2AQ1hQ1Jg00lX!~<'@g00m6S2BO4S2Cg00mO!~W-@Q2Bg00n0O6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g017^S2G!~k02Ag04:TS2H!{Z%!z5&2I!{c$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$L!#54$bBS2Mg04<9S2NQ1xf3O1f1O!xO$CS2OO3S2PQ13f2f3O2S2Q!#6p$!#6v&51i!}S$5!#4G$62ai!~&$6!we&!~s/?Q!#6F%Q!#6A&Q1kQ1mQ!#5^'5O3Q!#5Y/pO3S2R!sd%g011HS2Sg012nS2T!|\%14SS2UO3S2V!zG-T!sw,S2WO2S2X!{:-0\SS2YQ2WQ1YO2!y'$S2ZQ13g04<ZS2[f1Q1R!vO&!{]+2S2\!v6$_4S2]g00]3S2^!y[$1S2_!#5%&!#5'+!t^%g04>PS2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g04@3S2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#>%$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#>-'S2h!#60$!#83'!#5@$2i!sX1}!#>`,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#D+$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BwO!#A{%7O2!#C#Bf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$@,$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$EJ$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g04A\!$0-+!$NG$2K0p,3LBKO4Q!$0R4!$M-$!$0T$3]fZ!sZ+f0!x~$p,1kfcO2g04CSS3^!yP+p+01K!yS$!#ez$!|O%YO2S3_!s4&!y~-p+01LO3S3`!sJ$!zQ'g01E^S3aQ!$E[&3b!$3I%1zO2S3c!s~'bO2!s?'{!sc'S3d!s/'e!sN'!s\$fg01FFS3gg01FbS3h!t,%f1O3pB0000i282Ha!v\$8S3iQ3fQ3g!si'!t-+pB1!sF$jQ3^!$0$,!uZ%k!sU'!$P8,!uo0!sV0O!#HO/S3lQ!uj$!$QK%3mQ!u`'!s8'n!ud'y!sM-oO2S3p!sj'q!s/'r!u6&!u^$!wv$!u_+!uY's!uY03o!uY3tf1Q1sg01G`g01HF!vj'O2Q3ceS3uO1S3vQ3qf5Q!s3%wQ3dp-0p-!#Uk$!s%&g01HgS3xg01IGS3yg01J3S3zg01J_S3{!sI%KHS3|!s1%L1S3}Q!s%'g01LPS3~O1O1S40O1S4!s0$2O2S43Q!sf$Q!sa$Q40O2S44!s:03}Q!sb$2S45!s9'~O2S46O3O3O3g01LoS47O2g01M[S48Q3yO1!s?$9ES49!s5$g01N;S4:!t4$:!tu$3;CS4;Q1@O1f4Q!sA01NYS4<Q1@f4O2S4=f2Q!sP&O4S4>f4!s5,O4f1!sc/Q!sy-!sh$3O2S4?O4!s[/S4@O4g01O7S4A!s:$g01OUS4Bg01P9S4C!s;'PdS4Dg01QCS4EQ4Eg01QcS4Fg01RgS4GQ!sQ&Q4DQ!sG$Q!sB$SKS4H!uA%T6S4I!x7$:O2S4Jg01TYS4KQ!s<&9Q1;!v}%L!tb$U@S4MO7S4NQ1IQ4EO1Q4B!t57Q!tL9Q!tG'VjS4O!t1$YO2S4PQ!tB,8Q2!tB$O4Q!t:%Q!t:Bg01RCS4R!sB93Z`S4S!sB7f6O6S4T!ty@Q4L!ti,2dO2S4U!tg&O7!uzD!ta8Q!t\:7O6S4V!t\BU!t\$!vX$2!z=$W!t\6!sh@Jg01U`S4X!sm&1b!w1-YO8!s$%g01X0!sm,FO2S4Zg01XRf0f2Q1sQ2MQ2OO!#G8$Mg01YDf0f2!#9O%dg01Z!#3-$4f1O3O4S4[i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;G$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q13!u-%S4\Q13Q1Y!~5%]Q12f6Q13f4!#^S$S4^Q12f8!#^F%!$W`%6f!#:I$!#Yd1!#Yp0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$J?$14fmO!$CI,fm!#['+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat53!s7$Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&1!s7$Fi2G!s7&2!s7$G!sv'H!s=&4!s7$HQ1cg01\GS4_Q3pQ13Q3o!$Mo/4`!#;<+Q3^Q3`Q1YfIO3S4aQ!#>s:MO3S4b!#<3/S4cQ3bQ3eQ3iQ3jQ3kQ3lQ3mQ3rQ3sQ3tQ3vQ3qQ3wQ3dQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$dQ!|4,zO2S4e!|7&Q4ZQ4[!{-%!zz%!zq%Q3cf!w2%B!vQ%!w#%!w3/!w$%!vu/!vj&4aQ!u\P1@!u_5<Q1@f!w?$f!ud,!#7FTQ4dQ4KQ4J!~v+g!#3c+gO8!uu;!}`%S4hQ!#bl$3J!{k/S4i!$m@&2K0O!yq%BS4j!vISO4g04DD!#FP-2AVO!#rF02L!#H#&@g03HI!sT,g04FA!ze-!vN$k!#BV$f0O2S4l!#F\$4l!{3/!~b%mi2I1k!u_$IS4n!tC+4nQ4`!#p=$4mQ12Q3J!tN+Q!t++!t9$o!t+&!|90O2!sf&!~d$3O2S4p!sg6!zU$q!sg&q!sg2!sU55O2S4r!sU&r!sU/!t<&!sU17!#Y?$3!s5&8O2!sY/g020iS4s!sY'@!se%f0!sU&:O2S4tO3i2J1z!v@$Jf1Q3o!#KQ%6!t<&3o!sV&9O2O3g02BlS4u!s{$tQ!#76%!tE/!sp-f0O6i2K2E'!xw$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$pQ4`O2Q3^Q4bQ1YfJO3!#5M;N!#TE%!#5J&!~iM!#:p23xQ3yQ3z!#Gd0!z:$v!s:&44Q46O3S4wO3Q47O2!#3R&O3!#3T+!#F6-!s+%?!#E~-!#G>0Q4=!#FC0x!s51y!#G2$<Q1@!#<\$zO4!#4RCQ!#E<^Q4Jg03_;S4{!#E1&WO2S4|!#7k&!#CDY!#D_B|!#9+,=O2S4}!#6E'~!tDF!#7>E!#Hj'!$]4$50!t/'51!#D3J!tr$!tg+52!#C~&!#8%@!#B[$!#BS$!#BK$!#BC$!#B24Q1Yf3O2S53!#3+%1f3O3!#B2%6f4!v9%54O2Q3LQ54!#AvXf0Q15!#Af+p!%'S%k!$^U+fJp+01[p+01_!#9n$!uM%!#=6T2of:f0O1Q30Q26Q2sQ2v!#Z~YR!#Z~EsQ!$ee$2pQ2r!t6ZT!t6ES55f0!t3%g04F^!$zVBp,1gp+01Up,1k!t2$!vt$g04HXS56Q3]!#\`,}Q1B!${$+!$sH%57!#\q/f;O3O;Q57Q1uQ1QQ2[!#>c$O2g04I2S58O!%+}$QQ1RQ2[f!sc'!$mV$O2Q!sH+2g00i0S59!#6S$O2S5:Q2A!v4$!$%>+!s:%!$%>$1Q2G!$|q-!$%C&f0O2S5;O3S5<!se$U!#nB+2O3S5=!s6+!yu$O3S5>O3S5?Q26!{d$R!#eF+3O3S5@Q17!#R6%S5Af5O2!#Jf$5@!#[q2i2R2gh!{F$Ri2S2b'!s2$Sg04JSS5Bg04LIQ5Bf0!w\$O3S5C!tr2g04L`!v<$3S5D!ty0ZO3S5EO3!y_1!#q0Cp+01\O3S5FQ1o!vP/S5G!#uk&!up'g04NYS5Hf3O1g04PRf3!um%I!v5$Sf0O1f5!#@@$3!s9-4O2Q!s\%!zi3!v;/T3blk!v0$TO2i2U2hi!}W$Ui2V2lo!s2$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5A!z=%Q57!#_d%5J!yr$S5K!ty&!zA$5JQ1[Q57!z:+S5L!x5&S5M!#4j3R!x+%Q5BQ!wn+!wZ2X!tT$!wWI5EQ!w83!vv/Q5K!vw4Q5L!vx0S5N!v{9!vt%!#3rYY!#5&E0!wU,5?Q!vKM5>!zoX]O3S5O!vN-!uoB4s!uH$G!#fE'FQ!#3GF!#z,+!#38$P!z&9^!z&4!%:m%T!}k+RKS5QQ5:Q5:g04RfQ5:O1S5Rg04SBS5S!sO+SbQ14O4S5Tf4O5O3!$sY%\O2S5U!zS$!zp0U!#i&/58O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5O!uU@Q!uP'Q5RQ5T!s{,^O2!u93V!u95V!u9Sg04T@!#:lJ[!#:l&ZQ!#oV1[!#oV$X!#I/=\!#I/Ea!%&5'5W!#lh'!s7$!$|-&!%&L'S5X!s/'Y!#lU-Q24!#lT35Z!#lT/!sk,!uz$8S5[!tI'=O2S5\!tI-=!tI,>!tI,]!s/'^!tI1=!tI5_!tI1>!tI3`!#Ku4f4!#ma$5aQ5]f7!s3&bQ5Xf;!s3&c!#L>D43Q4wO3S5d!#L$1S5e!#L'8!#k;%2Q!#KL&@!#KBE!#iXDQ!#J`zL!#j+/!#I\&f!#fh'S5g!tID!sH-!tT:g!#JBDKg01VGS5h!}w$f!#LD&!%%N'5iO3S5j!tg+!#Jdp4\Q4]Q4^Q!#XY$!$Dq&1Rf5!tR/k!~e6!~q1!#J^?3Q14p!#}v&!#Jh'+01D!#eS1Of^f{!#Jb/i2X!#d?%7!s7$X!#JI$!#J[,!#JyGi2Y!sm&5!s7$Yi2Z!s7&6!s7$Z!t+%i2[!s=&8!s7$[O:!%Np$PfS5lg03RNS5mg03T6S5np,2stQ5>O2!#@f%1C!#@f&o!#6^%g03U_S5pQ14!#UP$!#;G41?Q5lQ5mQ!sw+O!sw%!#8+?f0!#7y'S5q!%,=$!%PX$5r!tS'sO2S5t!#88&!tS+!#9l%0!#8o+\O2S5u!#73$6!t_6F!t_FQ5u!#9[+5s!#99%!tF/!us83Q1RQ5qQ34O2!$/J%g!#ah$!tu&U!tu,]O2S5v!u#%!#Iz'!t_>v!t_,!t,-f!t,%g03M1S5w!#BhV`!#BhBp+01^Q5w!sz-!%T>,p+01_!%TA-!sG$!$Tt$3!w/-RQ!%T/$!#;R/`O3S5xO2!$3#%!x%$yQ!%S965y!%S97Q!%S'&!}W$0!u[<_O2S5zQ5zO3S5{!#D?I_O!$>=/S5|Q1pO3!vD1fgg04V4!sy$uQ1B!v8,O2S5}g04XG!u:$!%>,'3oO2!s2%2S5~O3Q4_!vp6h!vpIiO1Q!v`260!v`860!v`8S61!vc2S62!vf,!vK15|!vq$NfhO2O3S63O2S64O2S65O2fGfA!#kv'fEO4!t}$ZQ1YQ!%8y2!|L$!%>4-!#[K%!sS$2b!%Dy&[!#fT2!%^~%+01e!|C&!sX&!s>$!s[3fHfCO1Q35g04Z1!w#1bfk!w#'Q4uQ1uQ5~!x/$!yN%G!%Mg$!yU'cO2S66O3i2\1m!tZ$\p+01a!sU+Q5~!sV/bO2S67O3eQ5}f3O6fg!z1JbO3S68!z4$3st2!$EL,kO2S69O3efcQ!$B4'k!$HQ&6:e!#Ea2!sq$;Q1Yf_O3S6<!#Eg;cO3S6=!#v?06>!#Em<fO2S6?!#DJ,fO!#DJ'!%GO'S6@!s/'A!#DJ0f!#DJ36B!#DJ0g!#DJ16CQ5WQ5YQ5ZQ5[Q5\Q5^Q5_Q!#Db6Q5aQ5]Q!#DT$:!#DT$6DQ6@f>!s3&EQ3dQ4hQ4if0!u~/24O3S6FfqO!#sq%i2]!#<-%!#=V$]!#<K,!#=KS!#=@$!#=5-!#=&$!t$%i2^!t9%6!#x]$^!v%&6;O2eQ6<Q!wV86?Q6AQ6BQ!v?[Q!v8$Q!v1%1!#xo5!#xeD!#hd\P!#jv3gO8!#l/aQ4{Q4d!#hu&6G!su+6G!#E>DQ1@Q3_!#y|'!}h$@f!%K=&!s3$!$FC$!#D_4f0Q2YQ6!$u6$fAfmO!$&2$!#g]$!yO~!s+$^!tl%!tQ$!%Ca,e!#5/02Q3n!$BM%!%[w%!#:c'\!yy~!yy-!#I#2!#N>:y!$;%/6H!#NA%S6I!#NDe!yW@!$8f-X!$4V+6J!s}C!#Mx~!#Mx/Q!#O>'S6K!#MX~!#MX+f5O2S6L!#MKfNO!#MK1N!#MK1Yfhp+01F!#q24!|S~!|S%S6M!|33Q5~O1S6NO2O2!#=a&!|c16!%eR'b!|Z~!|Z=!#7XU!$>cO!ug$!zSE!$>U7Y!zUH!zC+2f1!%Z9%!$;2'1!$;20!y{'@!$:`$!yP,+01a!#6p~!#6p66Q6N!tm$!y/9!#O6&!#B7%S6O!%bc%!yC$R!%nu-:O!$]f&!#O:$l!#PA,\!#>;~!#>;0!~d,!yj3!#7<$>f1Q4?!#^HE!yE?!#[a%h!yQ'PO3g02CJS6P!s?$f!sH'0Q5i!$Mj$!#79,VO2S6Q!#5V'R!#=u+R!#5YT!uj0!wv'f0!#<-%Zf1Q1Rf2!wh1f3O!#p;'Rf1!sR+2Q1Rf3!#\T,6S!sU$4!z|6!#5y/f0!xc&}O1O!%#U,!$U4,6FfFO!#[0$!{C~!{C1!z|+!#?5$S6T!#Z3%!#5g$U!sB$N!z|8kO1O1S6V!|#>!%m/&!{J~!{J:!#6,U!#>nE!$@F'6W!zP,W!#EEF!v+$f0O2S6X!s3&!yT$Y!#E31!$Hq+h!#Kd&!ww-!xy~!xy$YQ6U!x=;!$fm'!#50%!#ES&!xH%fR!#Eq,U!#Eq-!#<;81Q!s%$!sr&^O2p,1nO2!#nh%!#F$~!#F$@!#mi0g03;aS6Z!xq$3Q4vO3!$[l242O1S6[O2S6\!sB&!sV$g03<J!s{$YO2!s`%4w!#5>&!$;^E?!#GA0]!$[6+!$[0+xO4!#7La!#73$4J!#7O&!$8O&2c!#53$^!#7C%Q4Xg01WMS6_!sN$eg002:S6`Q2eO1O3S6a!$;CI!|H-!#@FQ!#PxD6^!tS'4T!$;Wg!#HQ,b!suf!#:p,c!su,!s^>g03_bS6d!wq$!#5-$J!#pz&^O2S6eO3Q5f!wf$Q!wa'Q6`!&+k$3!#C1&8!$<sq6Q1Zf0Q6SO2Q2gO2Q6YQ12Q3Mf6!$<e$13Q14f6O2S6f!~L+f5!#c4$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6U!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$g!#<<~!#<<?!s%+!#Tw3!#4G8=!#4GjP!$dO&1O2S6hO3S6i!}O0!#U\e!sri!#Fh'6eO3S6j!~N$i!#5kJ!~mIQ!s}%!#~/+!~5Z!xA01!#jz%f3O2S6kf1!#Fw%Yf2O2S6l!zE%f!#m^$!sQ&!$<S$3M!sB&4!~7%5!#V7Tf0!#lA+p,1k!$HA-1nfCfhp,4NFI!$D;$O!#z}$!#AH~!#AH16g!#AH<!$7iH!#lK'5;O3S6mQ!$7j7f!$7jAp+01gO3S6n!#KP&!&5#%!#{{$O2S6o!#rG%!wZ$!#rf$o!&5L'!x'%!$5/@!#CO%7!u;&!ty;e!tyFfO3S6p!ty+6U!#}r%6qO2S6r!tx5r!w,$!ttG!#Es:!#~:+3st2!u$0cO3S6sO!#~K&!#TO-!v],t!tc'!$#W0\f5!t+668!st,TQ!uL%u!sg4!ty9!&3G$!#~D'Z!#J%%!#8m%!#88$vQ1[f2!x#%6g04[cS6w!sU'[f3!$LW'!se%!u7$!#xi+!&QU1!s%8aO1!s$9S6y!wC1i2_3off!wD$_!#9o%!u;+!tx$!#x;+!#tG1e!$;&$b!$;&1!y0&!t5'!#:_~!#:_D4z!#:_33Q4=O4S6z!#XQm!#:n'50O3S6{Q6hO3Q6e!#XD%!#Pg+|!#Gge!#E`Eh!t?+}!t?Db!#:;H!u_0J!#Em$6{O3S6~Q4X!s?-jO3S70!#:br!#Wm$x!#ZW$!$%L&6YQ3MQ3LQ16!|M%!#i[%71!|I&6!#47$Zf4Q!$8>Xf0p,1nfD!#:\0fBfk!#EP,!#:V~!#:V5!ub%\Q!~r%!&<9-1Rp!&[V&!#]U$72O2S73O2g04\@S74Q72Q2z!sY-3^!}g%fcO3S75!~$1n!$#3076!#Zz~!#Zz\!|B/!$smD77!{/$X!$sm278!#Z?/l!#Z?~!#Z?575Q!v~~!v~&!#w`=!#w;f!#v^r!#H`G5i!#6d$!$D~+!#vJ|!#G6&!|o,9Q5kO!#vPeRO!#vP1R!#vP1]flp+01J!#vP~!#vP9O5Q13Q73Q34!#3P$n!#40%!#6c$!#rE%YQ6yQ3^!#3<$fdO3S7:!$3r;h!$R[1S7;!#3b~E!%'fd!%'[$!$-k'!%'P:!%B'%YO2!%'X/!#3F~!#3F%:Q!vb~!vb'!#=,/!$y%93}Q6[O1S7<O2S7=!#de&\Q5d!#dNK!#C8/5!$xN%5O2S7>O4!#dj-f1Q!#CPc70Q4K!#d[9<O2!#dS%S7?!#UFJ|!#CJ_7?Q4XQ!#eIm!#D3l!#Cr/P!#c2%6yO2!#bl5!#7#Ti2`4__x5!s4$`Q!z&213!#bv$!#wW$!#t`+!s<%79!#Q&'!#DY$kf4!#DY&!#N#$!#x-'6!sd02gO2Q53Q3OQ!#cT%RQ1Zf6f7O2S7@!#5:%!$b6%Z!#5=$!#DxA!#8MH`f0!#81/nfF!#E<3DfGfm!#E@,;!v_$!#8E~!#8E/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$CB$c!s+$_Q!#PH-!#UI$6Q!#R9$6qQ!#Qz+!#Q;2!#Q4$!#tG;fQ59Q1JQ1@O2S7AO1S7B!#Z,%7!&na%!&mr%7AO4S7C!&n-/!s:%DQ!$i~&Q6sQ6tO4g04]ZS7E!$H007A!sO$JQ1@!'&}$1kO4O2S7F!#V1&g04_!$gHKbp!$gH%aQ6MO:Q1?Q!u2/7CQ!th08Q5JO4Q7E!$v&/7GO6Q7F!$Y`;!sx>!#Xw-dO!$W>&1\O2O4Q!s~+!uO$Wf0Q66!u'$!$X~$!tw?sQ1!$WM?66!$kc0!t</f0i2d2S!zH%d!s+%!v7E6u!v7$!wt-7F!#Y{+p+01[Q1v!$S|-!#k51|!x,%!#yo~!#yo/!$h]A6\Q!%5\D!$A&$!$0{F!#H=9!%1OJdQ4X!#hH-!#:_C!$hqX5f!#X^/!#:{EJ!tX[!%R0BJ!#vS21aO1O3S7H!#Y2&7I!tnE!w#/!#zw\!#xJ&5fO3S7!v<'!#>dA!u7$!t|+!#xVeB!%Q`;Q14f2O2S7K!#F^$f!#`l+12f5!&+&$1O2S7L!#<r%Y!%-%$2f8Q16f3!&tZ%Q6f!$]T&4Q1Qf5f6O2S7M!#8w$7M!sM&!#<C]!%R9,hQ3p!#n//k!%P5/f5fW!#y;$i!#<J~!#<J9!u}-x!$6K$7N!u|&N!u|&!#;U8~!#4t~!#4t2Q1!$E0ngQ7IO7S7O!|A+7O!$5sG!%Ml$6f0!y]'!%LV%6f1!yH3!$5}%}!#SO,e!#Zg~!#Zg5!xH,}!xH&P!xH&P!xH@!s]'!'3N$!sY%!'3Z&zO!$TQ~!$TQ5Q!#:U9g04a>S7Q!s1&g!s-%bH!#X^'RQ44O3Q46!#OOO!$5'&3!#O?,!s2-S7S!sA01Q!%I=F!#92E!#8pB{Q5!#}{J!#8XE!$U-EXQ!%[3'!#7x&!#7tL!w{,6l!$]L+!':-'!$T{$4p!#78%z!#6i;!#6]1!#dE-!$Ro$!'+_&!#6>$]!#6>$!$yj$!|t~!|t925!|t&T!|t&T!uQ&!|t;!'<798Q2eO1S7UO1S7VO2S7W!}'AaQ1zQ7VO2!$ix+!s4$!#[H$7W!#]q+!%0g%!$iu/7V!$iu2!$ir/!se,!wJ$8!~Bu7XfAQ3uO1!#86u!#BXQ2<!$:,-7!|Vi!t//7U!t/0!#9kQ!'3r$!#9k-!y1'!#9k/!'3Q'fR!#9h&i2e!$l=%!%iX$e!{%-!|'~!s+$ei2f!tK&!t\%!#BY,29!|B&Y!|B&Y!uI&!|B826Q28Q2@O2!#MX~!#MX?!$W19zf!#fD'!#M9E!yd<52O7S7Z!#K0Y6b!$^s:4O6!{4,g04bf!sg87Z!sg;5O6S7[!#8W$!#8UK!#I?7!#Ay,=!{4'7Kf3O!'=;&7KQ16f2!sE&!$7S5!#8c0!#H6,v!$BJ/!%XQ,Pp+01a!#8f~!#8f5!&^1%!#B_$A!{M&\!{M&\!ut-!$QF$7\Q!'Lq06N!$rF%!#7l$YO!%'k%!|$'OMi2g3S2!#^T$gi2h1U!s1$!%ud$hQ4_Q62Q65!ss$1Q!%0Z/!%0c1!&`m1FQ1GQ!'^n%f3O2S7]!%#2&!#N<$^!tw,!%Nd9=!&E=/3UO3S7_Q12Q!&H%$!%n[$26Q!&6\,Q7]O1f0!%Xe%!s@-}!s@1!vT&!vz%Sf1!%SS$Q16f5Q1!%1K'3XO2S7`!w'+!%,~'!sE%2[Q7]!'NH%7aQ58!z%%!sl&!sP$7aQ1[!tI$!%6+'!s$1!{E$5O!%3c1O2i2i1g!s3$ip,1gQ!%4t5!w75HQ!vt'!vFD1CO1S7b!vI9!sC%c!vL-S7d!vO4!%HF$f4Q!v@@1Cf0O2S7eO2S7f!%UB$7g!sc,!vF&fQ5r!vA&S7h!vDI!#bh$!%7%+!v/766!y}C6s!y}4!vZ3!us6!yX$6f3!us17g!s?-!u<Bfj!u1$!u$57!u$D8!u$069!sW%6:!u$<kO1f!tt$6f2!we&kO1Q6V!tg%S7i!x+3kO1Q!wz%j!{?%!se,!ww%j!ww,!u^9p,1kQ4_!uO,!%2f'aO2S7k!u\C!#fk-!&\W3dQ1NfjO2O3S7l!sn&!%2[$j!%2[&7!%y8$!'Ny'!{F'7bp!&BZ,7n!s@-c!s@0oO2S7p!vf0j!'Lk%!#T[$R!s9&!$gJ%j!$oH$!vo%q!vo3jO1Q5!sy$r!vo%!sn,!vo%r!vo3S7sO2S7tO2S7uO2S7v!%V8$`Q4_Q7lQ7vff!s1$mQ7ufbQ4_Q3nQ7tp,2K0!s?$pQ7sQ56Q7nQ7ofGO3Q4uQ1FQ7k!wY$2Q!xf95!tA$w!xf9w!tu3!x\$W!{/'!{2$7!$C{%f3!u\%R!#_7$!#Jb+!'MU$Rf!%<}%R!%xb$O2Q13f3!#8m$y!#K,%7y!sR&4!tY%R!sG%!sr'g04cJf2!sg$3f1!%yH/!s-%0i2j1p!tt$j!s+$\i2k1n!s1$k!u,,7xpB1!sI$112\!s+$kf0!$+F&!$8p'!&fn,S7!$91-74!#P\$!$oR6!#E89!#E+X5cQ3dQ77Q!$7I1!#[`0X!#?L,!#?|eS7{!u=w!$7$~!$7$t6K!$6K|6L!#Wc7!#gHC!$64-KO!$641K!$641V!&:V$C!$644!yErO5O!&:<$!$Y+%!|U$!$MR,1RQ!|K/O2O2g04d1!#Z91!z3yQ!&5C%!ujs!%IP$4Q1\!$P+$6=Q1Yf`!%c{=dO!%c{C!u^_!z&/!s%+!$4S:3}Q7<O1S7|!$R<$!sD$7=!$r#%!#d+$!sb87|!sU+!$rt'4vQ!&Oc&!#df1!#dh:=f2!$5-%6O2!&Np,7>f3!$5W17!sO&7O2O4!$eSc!#tc%!$1{$!$eV$cO2S7}!$5J&;O2S7~O3S80!#dkI!$C0E80Q7}!$C0%!$PY,!tD+22O2S81O3!sM$!tFK!#wZU!#wT$!$Tl-!$f[+QO3Q4PO3Q80O3S82!$Tq'!$gl+!#{fCX!t0082!um%6e!#^`7!x,WPQ4KQ7}!wam!wV&Q!uq$S83!wa,!u:&1!%1;/5!y+K!$in-!zf\7~!t<4R!xzO6K!wyG!$Jl+0!wn/!yvc!$?4'8!yi%O3S84!ykf4!yk6!$<j0!#=HY`i2l4__x6!s4$li2m4__x7!s4$mQ!#6]7!#86$7!$mo&RQ1Z!#~W$!#Up$!s6&7!s6%O!#S;1R!#G:$!sP$YO2Q7@O2S8!$yA%!#Pg'!sS%8!s|$!$e^%!t<&Y!'l=$!%70&7!%70'8Q1Rf:!%7\16!sR&4!&E:$!s0$!'j3&2Q13f7!s?%6!se%7f9!t9'!u&,f7!t:&:!t:+;f<!sN%S86!u0%!sl,!u0%6!t5%!u0&O!$>{J!#ABB`!s+$l!s+$m!$?51!$?/,!%X+/2O3!#N|%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#Ad$>!yF$!#Adw!s+$!$?9%Q12Q!#PK81!$n83aO3S8!xS&5s!w9%8!$Ck-!#Pk'88!#Nt$!w:,e!t7C87!%lV+O2S89!#Ql789!#Ou2e!u8K!$;k27k!%ms0O2S8:!tC9:!tC6G!#Fv,`O6Q7se!#>\$!s$/!}p$8!s+$0Q4_Q1cQ64fCQ4_Q5{Q63Q1sQ1FQ5zO2fd!s['i2n2E!#Mr$n!s6%o4SPAN!s8$oi2p2K!#Fk$!&_$$pi2q5NOGRP!s5$q!t<$N!s+$q!&LV&11100001!&M/-r2F!y>%ri2s3MP!&Mb$si2t3GS!#vT$t!&M>11!&M>2f0O1Q2vQ12Q2tQ2uQ!&??$!s1$!$nn1U!$nn$R!#Eu=V!#EuP!#Ei8Xf8!#w?&!#Ln/!&#v2vQ7QQ1@Q7RQ45!$RxQz!$&-17S!$&P0!#DOC~!#=1C!&Lsa|Q4{!&gX&?!%Y9'!#>qC!$Q?+7[!#:hY!#Q+1!|T$=!$OK$!$&3$3!#mJ$4pf7!#6uQ@f0!&:FP66!&:<B!#7M-A!#Qq-CfUf=!$mw/i2u!#x`$7!#n|$ui2v!#xq%!&#/$vi2w!s7&!%JG$wi2x!s7&!}g%x!s='y!s=&!#r<$y!se'z!s=&!t@%zi2{!s7&!w?%{!tF'|!tW&!#{^$!$H%$Ni2}3E6!$Jl$}!}oG!sD-2!~~$!s'$i2~3S3!t$%~i305GSC4!t_$30i313P2k!s3$1i323K32!s3$2i333KAI!s3$3i343TB!sM%4!&?@Y!'atEe!s/$gi353UNDpB0135!unC!s+$~!sL+1!sL9i364SMO!sz%6!sTE73S16!sS$7!sSC!s+$oi383B!sY&8!u&Ci392B!s2$39!sRE:2Hk!sR$:!sRE;2Hr!sR$;!vVH1!uS7!&^D$!sL%!#9e<!t@'<4AVAI!tB$<i3=2!s2&=!tzE>3Hgh!sS$>!t{H6!t{e?3ML!w>%?!xrE@3SC!vk%@!t$EA2FB!sR$A!t#EB2L!vC%B!sREC3FR!tS%C!sSED3AV!sS%D!sSEE3MSL!sS$E!sS=i3F2FG!~V$F!s+'012!#4B$!#AC$2!$8G$?!$Y@1!+Rg&!+R},!s9%Q!+Tw/sQ1f!s=1!#r0'!s;-!sZ,g04d\!#40Q!sj'!&LEA1!$DV$i3G3Heq!ud$G!ud/n10112W!#6[$12001!&yh$pB2!v&$212W!sV%i3H3GSC!v{$H!{oEI4!#77$013I!sT?2120i3J2FA!tk$Jo").
Qed.
End FASTFACTS.

End CANSEC1.
End RMalloc_fp.
