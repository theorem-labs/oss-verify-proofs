(* reloc-zl14c 902e904751d2bb0bab494309db202329 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AProto OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABytes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARep OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ALayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AHeapP OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ASecFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ASec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ASecFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AKitQ OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepQ OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepQP OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepKit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepExt OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AFreeModel OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AFreeRep OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AFrameD OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.FsKit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AFake_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASF_kit () := KReplay.lz_vm "#$%;I:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW5ABase7alayout00I47Corelib4Init9Datatypes4list00!t[~!t['6ablock00I45stdpp9bitvector;definitions2bv00K!t}+7Numbers7BinNums1N02!sD=8positive!sKI3!v5<6option00C9!v7s3Lib5Frame3ivlC!w?~W;AFake_iface5AFAKE!ug25Logic3and00!tX~!tX1:afake_geom!tB~!tB1;!tB%cells!uz82ex!x[{4Step8rw!tL%!ui~nW4AImg5aseg!t6~!#3e-_fakeK!#3c@2I!|RyCells4cell00K!t1~!t1%1!t1~!t1&5!vg<3nat!#5%-!sE71!wMB1C56Stdlib6ZArith6BinInt1Z3add!#6p=Z!#6KH1C!#7~?7Z_to_bv!ve~!ve&4!uB@1!|#~nW5FsKit5dc_at!w6=sub!#5P~!#5P/6FAKESZ!#51t4Spec9AsanEmbed4shad!t4~!t4%5shlenI!xO?0!w><2le!sB>t!wY~!wY17FK_NCLS!#<`~!#<`0fk_nframe!#;C:q!#;Cz3Mem2wa!vz~!vz2fk_flagK!#C`B1C!#AA7notC4!y:&5Lists4List2InK!#GI~!#GI01!t:~!t:-kind02!wa~!wa18fk_!zC$!t@~!t@6size!#I<~5munch!uJ~nW6AHeapP>fake_untouched!~%,!zg%7ListDef6Forall!#O[>prod!sF4!~j&or00C!#?P;snd!#E0~!#E0%4al_t!tS=fs!#<K<6modulo!ts~!ts,blk!ypy8RunConst4ATOP!uB~nW7ALayout7al_dtl!#JV~!#JV&4sclr!t6~!t6+i!t6~!t6-8ablk_lin!#N2~!#N2&AIMG_HI!#E3<pow!#6_~!#6_/Ddisjoint_from_!#4#$!#<-6;!sA%_impl!#73~=!t_0!t8u6Common7RunDraw:atop_rang!#E0<>pow_pos_nonneg!#6s74True!#F8=:pow!sf&!v|+9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_mod!ya=mul!sC=div!sC<=mod!uj$bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w+=1!z>y9LiaTuning9zify_doneI!wr5:ZM!s1';!v+%!tP$00K!sR56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!t{+7!sQ'0C!su;5eKind!#?[<uni!t\?4kind01!t|F6!sJF4K!uHL!tA77EnvRing5PExpr02!stD3Op2!wm8!sp2!sIF!#Zg=!va$1!#LJC2!wj<8B!ul&C!zY@CZ!sT$Checker_soundK!#PH:1!xa=bool!#l<-!sF81!tZA=!tZ0C!{Q<4fi!ts:3a!yo$!#\g~cell!#Ma~anW7AFrameDC!#gp&_transportD!#G4<of_natC!ur~:!t[%siz!#O?~!#_A&A!#?X0sub!#5q?1C;!wY~7ASF_kit7CANSEC1<dc_at!#RC$D!|>:x!#3vF4!#CH~!#CH/=!#X~%!#@S%!u&76eq_i!#O]~!ta2Cmunch_outside!tg%!#8@E5!#7JH!sM7!#=':!#8ED5Psatz!#:07!sO82!tLN!#;QF!#9EE7!xC88!xC%_r!|/~!|/5?fake!|-&_law".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma granules_rup : forall n, 0 <= n -> granules n = shlen (rup n 8).
Proof.
  intros n N. unfold granules, shlen, rup. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  Z.div_mod_to_equations. nia.
Qed.
Lemma rup8_facts : forall n, 0 <= n -> n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0 /\ shlen (rup n 8) = rup n 8 / 8.
Proof. intros n N. unfold rup, shlen. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. nia. Qed.

Lemma achunk_eq_dec : forall c1 c2 : achunk, {c1 = c2} + {c1 <> c2}.
Proof. decide equality; apply Z.eq_dec. Defined.

Lemma filter_is_sec_perm : forall (l l' : list achunk), Permutation l l' -> Permutation (List.filter is_sec l) (List.filter is_sec l').
Proof.
  intros l l' HP. induction HP; cbn; [constructor| | |].
  - destruct (is_sec x); [apply perm_skip|]; assumption.
  - destruct (is_sec x), (is_sec y); try apply perm_swap; try apply perm_skip; try apply Permutation_refl.
  - eapply Permutation_trans; eassumption.
Qed.

(* [comment removed for export] *)
Lemma live_in_achunks : forall st (p : aptr) ch, (a_live st) !! p = Some ch -> In ch (achunks st).
Proof.
  intros st p ch L. unfold achunks. apply in_or_app. left.
  pose proof (map_to_list_delete (a_live st) p ch L) as P.
  apply (Permutation_map snd) in P. cbn [map snd] in P. eapply Permutation_in; [exact P| left; reflexivity].
Qed.
Lemma live_sec_in : forall st (p : aptr) mb ms n, (a_live st) !! p = Some (CSec mb ms n) -> In (CSec mb ms n) (sec_chunks_of st).
Proof. intros st p mb ms n L. unfold sec_chunks_of. apply List.filter_In. split; [eapply live_in_achunks; exact L| reflexivity]. Qed.

(* [comment removed for export] *)
Lemma sec_chunks_of_delete_sec : forall st st' (p : aptr) mb ms n,
  (a_live st) !! p = Some (CSec mb ms n) ->
  a_live st' = delete p (a_live st) ->
  Permutation (List.filter is_sec (flat_map b_chunks (a_qloc st' ++ a_qglob st')))
              (List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st))) ->
  Permutation (CSec mb ms n :: sec_chunks_of st') (sec_chunks_of st).
Proof.
  intros st st' p mb ms n SOME E1 PQ. unfold sec_chunks_of, achunks. rewrite E1, !filter_is_sec_app.
  change (CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete p (a_live st)))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st' ++ a_qglob st')))
    with ((CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete p (a_live st))))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st' ++ a_qglob st'))).
  apply Permutation_app; [| exact PQ].
  pose proof (map_to_list_delete (a_live st) p (CSec mb ms n) SOME) as P.
  apply (Permutation_map snd) in P. cbn [map snd] in P. apply filter_is_sec_perm in P. cbn in P. exact P.
Qed.

(* [comment removed for export] *)
Lemma enq_app_qfilt_sec : forall s1 ch s, is_sec ch = true -> enq_app s1 ch = Some s ->
  Permutation (qfilt is_sec s) (ch :: qfilt is_sec s1).
Proof.
  intros s1 ch s Hf E. unfold enq_app in E.
  destruct (rev (a_qloc s1)) as [|b rl] eqn:RV; [discriminate|].
  destruct (b_count b =? Q_BATCH); [discriminate|]. injection E as <-.
  unfold qfilt. cbn [a_qloc a_qglob set_qloc].
  assert (QL : a_qloc s1 = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc s1)), RV; reflexivity).
  rewrite QL. cbn [rev]. rewrite !flat_map_app_chunks. cbn [flat_map b_chunks app]. rewrite !app_nil_r.
  rewrite !List.filter_app. cbn [List.filter]. rewrite Hf.
  rewrite <- !app_assoc. cbn [app]. apply Permutation_sym. apply Permutation_middle.
Qed.
Lemma enq_new_qfilt_sec : forall s1 ch, is_sec ch = true -> Permutation (qfilt is_sec (enq_new s1 ch)) (ch :: qfilt is_sec s1).
Proof.
  intros s1 ch Hf. unfold enq_new, qfilt. cbn [a_qloc a_qglob set_qloc put_cls set_cls].
  rewrite !flat_map_app_chunks. cbn [flat_map b_chunks app]. rewrite !List.filter_app. cbn [List.filter]. rewrite Hf.
  rewrite <- app_assoc. cbn [app]. apply Permutation_sym. apply Permutation_middle.
Qed.
Lemma st_enq_qfilt_sec : forall s1 ch, is_sec ch = true -> Permutation (qfilt is_sec (st_enq s1 ch)) (ch :: qfilt is_sec s1).
Proof.
  intros s1 ch Hf. unfold st_enq. destruct (enq_app s1 ch) as [s|] eqn:E; [exact (enq_app_qfilt_sec s1 ch s Hf E)| exact (enq_new_qfilt_sec s1 ch Hf)].
Qed.
Lemma st_after_enq_qfilt_sec : forall s1 ch, is_sec ch = true -> Permutation (qfilt is_sec (st_after (st_enq s1 ch))) (ch :: qfilt is_sec s1).
Proof.
  intros s1 ch Hf. eapply Permutation_trans; [apply st_after_qfilt| apply st_enq_qfilt_sec; exact Hf].
Qed.

(* [comment removed for export] *)
Lemma sec_chunks_of_free_sec : forall st (p : aptr) mb ms n s,
  (a_live st) !! p = Some (CSec mb ms n) ->
  a_live s = delete p (a_live st) ->
  Permutation (qfilt is_sec s) (CSec mb ms n :: qfilt is_sec st) ->
  Permutation (sec_chunks_of s) (sec_chunks_of st).
Proof.
  intros st p mb ms n s SOME EL PQ. unfold sec_chunks_of, achunks. rewrite EL, !filter_is_sec_app.
  pose proof (map_to_list_delete (a_live st) p (CSec mb ms n) SOME) as P.
  apply (Permutation_map snd) in P. cbn [map snd] in P. apply filter_is_sec_perm in P. cbn in P.
  unfold qfilt in PQ.
  eapply Permutation_trans; [apply Permutation_app_head; exact PQ|].
  eapply Permutation_trans; [apply Permutation_sym; apply Permutation_middle|].
  cbn [app]. rewrite app_comm_cons. apply Permutation_app_tail. exact P.
Qed.

(* [comment removed for export] *)
Lemma sec_chunks_of_quar_sec : forall s s' mb ms n,
  a_live s' = a_live s ->
  Permutation (qfilt is_sec s') (CSec mb ms n :: qfilt is_sec s) ->
  Permutation (sec_chunks_of s') (CSec mb ms n :: sec_chunks_of s).
Proof.
  intros s s' mb ms n EL PQ. unfold sec_chunks_of, achunks. rewrite EL, !filter_is_sec_app. unfold qfilt in PQ.
  eapply Permutation_trans; [apply Permutation_app_head; exact PQ|]. apply Permutation_sym. apply Permutation_middle.
Qed.

(* [comment removed for export] *)
Lemma awf_delete_sec : forall L st X (p : aptr) mb ms n s,
  awf L st X -> (a_live st) !! p = Some (CSec mb ms n) ->
  a_space_beg s = a_space_beg st -> a_ptr_array s = a_ptr_array st -> a_cinit s = a_cinit st -> a_cls s = a_cls st ->
  a_live s = delete p (a_live st) -> a_next s = a_next st ->
  awf L s X.
Proof.
  intros L st X p mb ms n s WF LIVE E1 E2 E3 E4 E5 E6.
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVEB & FRESH & UNIQ).
  assert (GC : forall c', get_cls s c' = get_cls st c') by (intros c'; unfold get_cls; rewrite E4; reflexivity).
  assert (MC : forall c', max_count s c' = max_count st c') by (intros c'; unfold max_count; rewrite E3; reflexivity).
  assert (ND : forall c', ndist s c' = ndist st c') by (intros c'; unfold ndist; rewrite GC; reflexivity).
  unfold awf. rewrite E1, E2, E5, E6.
  split; [exact SBE|]. split; [exact PAE|]. split; [exact SAL|]. split; [exact SLO|]. split; [exact SHI|].
  split. { intros c Hc. cbv zeta. rewrite GC, MC, ND. exact (PERC c Hc). }
  split. { intros c Hc. rewrite GC. exact (OUTC c Hc). }
  split. { intros b Hb. destruct (BUSY b Hb) as [CL M]. split; [exact CL|]. destruct (xb_st b) as [q| |]; [| exact M| exact M].
           destruct M as (M1 & M2 & M3 & M4 & M5 & M6). repeat (split; [assumption|]).
           rewrite lookup_delete_ne; [exact M6|]. intros ->. rewrite LIVE in M6. discriminate. }
  split. { intros q c n' Hq. apply lookup_delete_Some in Hq. destruct Hq as [_ Hq]. exact (LIVEB q c n' Hq). }
  split. { intros q ch Hq. apply lookup_delete_Some in Hq. destruct Hq as [_ Hq]. exact (FRESH q ch Hq). }
  exact UNIQ.
Qed.

(* [comment removed for export] *)
Lemma ablocks_free_sec : forall L st X LB (p : aptr) mb ms n st' X',
  (a_live st) !! p = Some (CSec mb ms n) -> awf L st X ->
  a_live st' = delete p (a_live st) -> (forall y, In y (x_busy X) -> In y (x_busy X')) ->
  ablocks L st X LB -> ablocks L st' X' (lb_remove p LB).
Proof.
  intros L st X LB p mb ms n st' X' LIVE WF EL INCL (BH & BF & NDI & NDL). split; [| split; [| split]].
  - intros p' A n' Hin. apply In_lb_remove in Hin. destruct Hin as [Hin NE]. cbn in NE.
    destruct (BH p' A n' Hin) as [(y & Hy & Sy & R)|(mb' & ms' & Lp & R)].
    + left. exists y. split; [apply INCL; exact Hy|]. split; [exact Sy| exact R].
    + right. exists mb', ms'. split; [| exact R]. rewrite EL, lookup_delete_ne; [exact Lp| congruence].
  - intros cls A n' Hin. apply In_lb_remove in Hin. destruct Hin as [Hin _]. exact (BF cls A n' Hin).
  - rewrite hb_ids_lb_remove. apply List.NoDup_filter. exact NDI.
  - apply NoDup_lb_remove. exact NDL.
Qed.

(* [comment removed for export] *)
Lemma freed_block_sec : forall L st X LB (p : aptr) mb ms n A n',
  awf L st X -> ablocks L st X LB -> In (HB p A n') LB -> (a_live st) !! p = Some (CSec mb ms n) ->
  A = mb + SEC_UOFF /\ n' = n /\ sec_wf1 L (CSec mb ms n).
Proof.
  intros L st X LB p mb ms n A n' WF (BH & _) Hin LIVE.
  destruct (BH p A n' Hin) as [(y & Hy & Sy & Uy & Ny)|(mb' & ms' & Lp & EA & G)].
  - exfalso. destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _). destruct (BUSY y Hy) as [_ M]. rewrite Sy in M.
    destruct M as (_ & _ & _ & _ & _ & M6). rewrite LIVE in M6. discriminate.
  - rewrite LIVE in Lp. injection Lp as <- <- <-. split; [exact EA|]. split; [reflexivity| exact G].
Qed.

(* [comment removed for export] *)
Lemma no_busy_live_sec : forall L st X (p : aptr) mb ms n y,
  awf L st X -> (a_live st) !! p = Some (CSec mb ms n) -> In y (x_busy X) -> xb_st y <> BLive p.
Proof.
  intros L st X p mb ms n y WF LIVE Hy E. destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY y Hy) as [_ M]. rewrite E in M. destruct M as (_ & _ & _ & _ & _ & M6). rewrite LIVE in M6. discriminate.
Qed.

(* [comment removed for export] *)
Lemma arng_sub : forall L RNG st st',
  (forall c, 1 <= c < K_NUM_CLASSES -> get_cls st' c = get_cls st c) -> a_nres st' = a_nres st ->
  (forall ch, In ch (sec_chunks_of st') -> In ch (sec_chunks_of st)) ->
  arng L RNG st -> arng L RNG st'.
Proof.
  intros L RNG st st' EC EN SUB (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  repeat (split; [assumption|]). split.
  { intros c Hc. rewrite (EC c Hc). exact (A7 c Hc). }
  rewrite EN. split; [exact A8|]. split; [| exact A10].
  unfold RSEC in *. rewrite Forall_forall in A9 |- *. intros x Hx. apply A9. apply SUB. exact Hx.
Qed.

(* [comment removed for export] *)
Lemma sec_not_live_after : forall L st cs (p : aptr) mb ms n s,
  asec_wf L st cs -> Permutation cs (sec_chunks_of st) ->
  (a_live st) !! p = Some (CSec mb ms n) -> a_live s = delete p (a_live st) ->
  ~ sec_live s (CSec mb ms n).
Proof.
  intros L st cs p mb ms n s WFS PC LIVE EL [q Hq]. rewrite EL in Hq.
  apply lookup_delete_Some in Hq. destruct Hq as [NE Hq].
  destruct WFS as (_ & _ & _ & _ & _ & _ & [ND _]).
  (* [comment removed for export] *)
  pose proof (map_to_list_delete (a_live st) p (CSec mb ms n) LIVE) as P1.
  assert (Hq' : delete p (a_live st) !! q = Some (CSec mb ms n)) by (rewrite lookup_delete_ne by exact NE; exact Hq).
  pose proof (map_to_list_delete (delete p (a_live st)) q (CSec mb ms n) Hq') as P2.
  assert (P : Permutation ((p, CSec mb ms n) :: (q, CSec mb ms n) :: map_to_list (delete q (delete p (a_live st)))) (map_to_list (a_live st))).
  { eapply Permutation_trans; [apply perm_skip; exact P2| exact P1]. }
  apply (Permutation_map snd) in P. cbn [map snd] in P. apply filter_is_sec_perm in P. cbn [List.filter is_sec] in P.
  assert (P3 : Permutation (CSec mb ms n :: CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete q (delete p (a_live st)))))
                                 ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st))) cs).
  { eapply Permutation_trans; [| apply Permutation_sym; exact PC]. unfold sec_chunks_of, achunks. rewrite filter_is_sec_app.
    change (CSec mb ms n :: CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete q (delete p (a_live st))))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st)))
      with ((CSec mb ms n :: CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete q (delete p (a_live st)))))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st))).
    apply Permutation_app_tail. exact P. }
  pose proof (Permutation_NoDup (Permutation_sym P3) ND) as ND2. cbn [app] in ND2.
  inversion ND2 as [|x l NI ND3]; subst. apply NI. left. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma sec_live_other : forall st (p : aptr) mb ms n s ch,
  (a_live st) !! p = Some (CSec mb ms n) -> a_live s = delete p (a_live st) -> ch <> CSec mb ms n ->
  (sec_live s ch <-> sec_live st ch).
Proof.
  intros st p mb ms n s ch LIVE EL NE. unfold sec_live. rewrite EL. split; intros [q Hq].
  - apply lookup_delete_Some in Hq. destruct Hq as [_ Hq]. exists q. exact Hq.
  - exists q. rewrite lookup_delete_ne; [exact Hq|]. intros ->. apply NE. pose proof (eq_trans (eq_sym Hq) LIVE) as XX. injection XX as <-. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma sec_wf1_facts' : forall L mb ms n, sec_wf1 L (CSec mb ms n) ->
     mb mod 4096 = 0 /\ ablk mb (mb + ms) /\ mb + ms <= ATOP /\ ms = sec_map_size n /\ 64512 < n <= AREQMAX
  /\ rz_size n = 2048 /\ 73728 <= ms <= 536821760 /\ ms mod 4096 = 0 /\ needed_size n + 4096 <= ms /\ 0 <= needed_size n
  /\ sec_clear L mb ms /\ is_primary n = false /\ n + 6144 <= needed_size n + 4096.
Proof.
  intros L mb ms n W. pose proof W as W0. destruct W0 as (MAL & MLO & MCE & MSE & NB & NPR & SCL).
  pose proof (sec_facts n ltac:(lia) NPR) as (_ & RZ & _ & RS1 & _ & NS & MS & MSB & MSAL & MSR). rewrite <- MSE in MSB, MSAL, MSR.
  unfold AREQMAX in *.
  repeat (lazymatch goal with |- _ /\ _ => split end); first [assumption| reflexivity| lia].
Qed.

(* [comment removed for export] *)
Lemma read_chunk_sec : forall cs L st X m (p : aptr) mb ms n,
  ASECc cs L st X m -> Permutation cs (sec_chunks_of st) -> (a_live st) !! p = Some (CSec mb ms n) ->
  let hm := mb + 6128 in
  exists order i b1 ctx uw,
     Permutation order cs /\ nth_error order i = Some (CSec mb ms n) /\ (i < length order)%nat
  /\ Z.of_nat (length order) = a_nsec st
  /\ Forall (sec_wf1 L) order /\ sec_disjoint order
  /\ u64arr asegs m (al_ptr_array L) (map (fun ch => Z_to_bv 64 (sec_mb ch)) order)
  /\ junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st))
  /\ (forall j ch, nth_error order j = Some ch -> exists lv : bool, (lv = true <-> sec_live st ch) /\ asec_chunk m ch (Z.of_nat j) lv)
  /\ asec_chunk m (CSec mb ms n) (Z.of_nat i) true
  /\ rw_cells asegs m mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 (Z.of_nat i))]
  /\ rw_cells asegs m hm [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)]
  /\ 0 <= b1 < 256 /\ Z.land b1 3 = 1 /\ 0 <= ctx < 2^31
  /\ rw_cells asegs m (hm + 16) [C8 uw] /\ junk_at m (hm + 24) (ms - SEC_UOFF - 8)
  /\ fill_at m (shad mb) 768 0xfa
  /\ rw_cells asegs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (block_shadow_bytes n)]
  /\ fill_at m (shad (hm + 16) + shlen (rup n 8)) (ms / 8 - 768 - shlen (rup n 8)) 0xfa.
Proof.
  intros cs L st X m p mb ms n (WFS & ARR & INST & PZ & SHZ) PC LIVE hm.
  pose proof WFS as (ALO & WP & WR & WL & WB & WF1 & WD).
  destruct ARR as (order & PO & U64 & JK & PER).
  assert (IN : In (CSec mb ms n) cs) by (eapply Permutation_in; [apply Permutation_sym; exact PC| eapply live_sec_in; exact LIVE]).
  assert (INo : In (CSec mb ms n) order) by (eapply Permutation_in; [apply Permutation_sym; exact PO| exact IN]).
  destruct (In_nth_error _ _ INo) as [i NTH].
  assert (IL : (i < length order)%nat) by (apply (proj1 (nth_error_Some order i)); rewrite NTH; discriminate).
  assert (WF1o : Forall (sec_wf1 L) order).
  { rewrite Forall_forall in WF1 |- *. intros c Hc. apply WF1. eapply Permutation_in; [exact PO| exact Hc]. }
  assert (WDo : sec_disjoint order) by (eapply sec_disjoint_perm; [apply Permutation_sym; exact PO| exact WD]).
  destruct (PER i _ NTH) as (lv & LV & CH).
  assert (Elv : lv = true) by (apply (proj2 LV); exists p; exact LIVE). subst lv.
  pose proof (proj1 (Forall_forall _ _) WF1o _ INo) as Wch.
  destruct (sec_wf1_facts' L mb ms n Wch) as (MAL & MLO & MCE & MSE & NB & RZ & MSB & MSAL & NMS & NS0 & SCL & NPR & N6).
  pose proof CH as CH0. cbn [asec_chunk] in CH0.
  destruct CH0 as (H1 & H2 & H3 & H4 & (b1 & cx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in H5, H6, S2, S3. replace (mb + 6144 - 16) with hm in H5 by (subst hm; lia).
  destruct (junk_split m _ 8 (ms - 6144 - 8) ltac:(replace (8 + (ms - 6144 - 8)) with (ms - 6144) by lia; exact H6) ltac:(lia) ltac:(lia)) as [U8 UR].
  destruct (c8_of_junk m _ U8) as [uw HUW].
  exists order, i, b1, cx, uw.
  split; [exact PO|]. split; [exact NTH|]. split; [exact IL|]. split; [rewrite (Permutation_length PO); exact WL|].
  split; [exact WF1o|]. split; [exact WDo|]. split; [exact U64|]. split; [exact JK|]. split; [exact PER|]. split; [exact CH|].
  split; [exact H1|]. split; [exact H5|]. split; [exact B1|]. split; [exact B3|]. split; [exact CX|].
  replace (hm + 16) with (mb + 6144) by (subst hm; lia). replace (hm + 24) with (mb + 6144 + 8) by (subst hm; lia).
  split; [exact HUW|]. split; [unfold SEC_UOFF; exact UR|]. split; [exact S1|].
  rewrite <- (granules_rup n) by lia. unfold sec_user_shadow in S2. split; [exact S2| exact S3].
Qed.

(* [comment removed for export] *)
Lemma asec_chunk_frameD' : forall L W m m' mb ms n idx lv,
  munch W m m' -> sec_wf1 L (CSec mb ms n) ->
  (forall A k, mb + 32 <= A -> 0 < k -> A + k <= mb + ms -> disjoint_from W A k) ->
  (forall A k, shad mb <= A -> 0 < k -> A + k <= shad mb + ms / 8 -> disjoint_from W A k) ->
  rw_cells asegs m' mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 idx)] ->
  (exists idx0, asec_chunk m (CSec mb ms n) idx0 lv) -> asec_chunk m' (CSec mb ms n) idx lv.
Proof.
  intros L W m m' mb ms n idx lv MU WF1 DC DS HDR [idx0 CH].
  pose proof WF1 as WF0. cbn [sec_wf1] in WF0. destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8).
  { unfold granules, SEC_UOFF. rewrite !shad_div, shlen_div. clear -G1 G5 RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3).
  cbn [asec_chunk] in CH |- *. destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [exact HDR|].
  split; [eapply junk_frameD; [exact H2| exact MU| intros _; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply cells_frameD; [exact H3| exact MU| cbn; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_frameD; [exact H4| exact MU| intros _; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split. { exists b1, ctx. split; [| split; [exact B1| split; [exact B3| exact CX]]].
           eapply cells_frameD; [exact H5| exact MU| cbn; apply DC; clear -RSR NSE MSR G4 G5; lia]. }
  split; [eapply junk_frameD; [exact H6| exact MU| intros _; apply DC; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply fill_frameD; [exact S1| exact MU| intros _; apply DS; clear -GR3 GR1; lia]|].
  assert (GRP : 0 < granules n) by (unfold granules; rewrite shlen_div; clear -G5; Z.div_mod_to_equations; lia).
  split; [eapply cells_frameD; [exact S2| exact MU| cbn; rewrite Nat.add_0_r, Z2Nat.id by exact GR1; rewrite GR2; apply DS; clear -GR3 GR1 GRP; lia]|].
  eapply fill_frameD; [exact S3| exact MU| intros POS; rewrite GR2; apply DS; clear -GR3 GR1 POS; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition sec_same0 (st st' : astate) : Prop :=
     a_nsec st' = a_nsec st /\ a_nres st' = a_nres st /\ a_ptr_array st' = a_ptr_array st
  /\ (forall ch, is_sec ch = true -> (sec_live st' ch <-> sec_live st ch)).

Lemma asecc_frame : forall cs L W m m' st st' X X',
  ASECc cs L st X m -> munch W m m' -> wmono asegs m m' -> sec_untouched L W -> sec_same0 st st' ->
  ASECc cs L st' X' m'.
Proof.
  intros cs L W0 m m' st st' X X' (WFS & ARR & INST & PZ & SHZ) MU0 WM SU0 (EN & ER & EP & EL).
  pose proof WFS as (ALO & WP & WR & WL & WB & WF1 & WD).
  pose proof (munch_filter_nonempty W0 m m' MU0) as MU. pose proof (sec_untouched_filter L W0 SU0) as SU. pose proof (nonempty_filter W0) as NE.
  set (W := List.filter nonempty W0) in MU, SU, NE.
  assert (ALLSEC : forall ch, In ch cs -> exists mb ms n, ch = CSec mb ms n /\ sec_wf1 L (CSec mb ms n)).
  { intros ch Hin. pose proof (proj1 (Forall_forall _ _) WF1 ch Hin) as W1. destruct ch as [c n|mb ms n]; [destruct W1|].
    exists mb, ms, n. split; [reflexivity| exact W1]. }
  split; [| split; [| split; [| split]]].
  - unfold asec_wf. rewrite EP, ER, EN. exact WFS.
  - destruct ARR as (order & PO & U64 & JK & PER). exists order.
    assert (LEN : Z.of_nat (length order) = a_nsec st) by (rewrite (Permutation_length PO); exact WL).
    split; [exact PO|]. split; [| split].
    + destruct order as [|o0 order'].
      * destruct U64 as [[B0 [B1 _]] [V0 [V1 _]]]. split; [split; [exact B0| split; [exact B1| cbn; intros; lia]] | split; [exact V0| split; [exact V1| cbn; intros; lia]]].
      * eapply u64arr_frame; [exact U64| exact MU| exact WM|]. rewrite length_map. apply (D_ptr L W0 SU0 ALO); cbn [length] in LEN |- *; clear -LEN WB WR; lia.
    + rewrite EN, ER. eapply junk_frame; [exact JK| exact MU| exact WM|]. intros POS. apply (D_ptr L W0 SU0 ALO); clear -POS WB WR; lia.
    + intros i ch Hi. destruct (PER i ch Hi) as (lv & LV & CH).
      assert (Hin : In ch cs) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact Hi]).
      destruct (ALLSEC ch Hin) as (mb & ms & n & -> & W1).
      exists lv. split; [| eapply (asec_chunk_frame L W0 m m' MU0 WM SU0 ALO); [exact W1| exact CH]].
      rewrite LV. apply iff_sym. apply EL. reflexivity.
  - destruct INST as (I1 & [srt I2] & I3 & I4 & I5 & I6). unfold asec_inst. unfold AINSTANCE in *.
    split; [eapply cells_frame; [exact I1| exact MU| exact WM| cbn; apply (D_inst L W0 SU0 ALO); unfold AINSTANCE; lia]|].
    split; [exists srt; eapply cells_frame; [exact I2| exact MU| exact WM| cbn; apply (D_inst L W0 SU0 ALO); unfold AINSTANCE; lia]|].
    split; [eapply junk_frame; [exact I3| exact MU| exact WM| intros _; apply (D_inst L W0 SU0 ALO); unfold AINSTANCE; lia]|].
    split; [eapply junk_frame; [exact I4| exact MU| exact WM| intros _; apply (D_inst L W0 SU0 ALO); unfold AINSTANCE; lia]|].
    split; [eapply cells_frame; [exact I5| exact MU| exact WM| cbn; apply (D_inst L W0 SU0 ALO); unfold AINSTANCE; lia]|].
    eapply junk_frame; [exact I6| exact MU| exact WM| intros _; apply (D_inst L W0 SU0 ALO); unfold AINSTANCE; lia].
  - unfold aprim0 in *. eapply azero_frame; [exact PZ| exact MU| exact WM|]. intros POS.
    apply (su_disjoint L); [exact SU| exact NE| exact POS|]. intros a Ha. apply (clear_prim0 L ALO). exact Ha.
  - intros x Hx HF HC.
    assert (SX : 0 <= shad x < 2^64) by (pose proof atop_range as ATR; rewrite shad_div; unfold ASHOFF, K_HIGH_MEM, AIMG_HI, KLS in *; clear -Hx ATR; Z.div_mod_to_equations; lia).   (* [comment removed for export] *)
    rewrite <- (SHZ x Hx HF HC). apply MU. rewrite wa_unsigned by exact SX.
    eapply (disjoint_outside W (shad x) 1); [| clear; lia].
    apply (su_disjoint L); [exact SU| exact NE| clear; lia|]. intros a Ha K. apply (clear_free_shadow L ALO x Hx HF). replace (shad x) with a by (clear -Ha; lia). exact K.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition depot_frameD_law (AD : alayout -> amem -> Prop) : Prop :=
  forall L m m' W, AD L m -> munch W m m' ->
    Forall (fun iv => forall a, fst iv <= a < snd iv ->
              ~ (0x1aa848 <= a < 0x5fa890) /\ ~ (al_nodes L <= a < al_nodes L + 1048576) /\ ~ (al_store L <= a < al_store L + 8388608)) W ->
    AD L m'.
(* [comment removed for export] *)
Definition fake_frameD_law (AFK : alayout -> list ablock -> amem -> Prop) : Prop :=
  forall L LB m m' W, AFK L LB m -> munch W m m' -> fake_untouched L W ->
    Forall (fun iv => snd iv <= al_t L + 48 \/ al_t L + 64 <= fst iv) W -> AFK L LB m'.

Lemma dc_at_frameD : forall W m m' A n, dc_at m A n -> munch W m m' -> (0 < n -> disjoint_from W A n) -> dc_at m' A n.
Proof. intros W m m' A n H MU D. exact (junk_frameD W m m' A n H MU D). Qed.

Lemma afake_frameD : fake_frameD_law AFAKE.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_kit ()) [] "#,xRp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g001]S10g002=S11O1g003iS12g004LS13g004jS14Q!s%1g005OS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;g0064Q12Q13Q!sJ%<O1S1=O1S1>pB1000S1?Q1?Q!tU$6V!tR$86S1@p,2rcf4f3f2O4g009eS1Ag00:@S1B!sC%5O2Q!s:$<4S1Cf5f3!s7'=iS1DQ1;!s%$!s/80Q!tT%EQ1Eg00>CS1Fg00?gS1Gf7g00AOS1Hf9!t_$C:S1Ig00CZS1Jg00E=S1Kf3O1Q1IQ1JQ1Kf2!s3/1!s3'g00F`S1Lg00HCS1MQ!s%~!s%~!s%%g00HbS1N!xT%OO1S1PO1S1QO1S1RO1!s>%S!s/%!s$~!s$2S1Tf0O2g00IAS1UQ1JO1O3S1VO3S1WO3S1XO3S1YO4i202hspB0120O2i212h2!s4$1O2i222h1!s4$2O2i232h0!s4$!yj%Q1FQ1Gf3g00IaS1ZQ1Hf5!y2$J>S1[!|%/J\S1\Q1\!s7$!|2&]O1S1^O1S1_!s7%`O1S1aO2!yJ+g00KAS1bQ1:Q!sv,]!u[&!yt$!uQ,cO4!tb-Q!t]+!s`-!s%+\!tS+dO1S1eO1S1fO1S1g!s<%h!tS'g00KgS1iQ1bQ1<g00MJS1jO2S1k!tL1l!tL$g00MhS1m!tNC4Q19!ww3n!wu$OQS1og00OnS1pQ1nO2S1qO3!uP$m!w1$Q^S1r!t&&!w3$SDS1sQ1pO1!sN$g00TkS1tQ1tQ1=!s7%UIS1uQ1jf2O2S1vg00UeS1wf2g00VAS1xO!s?$y!t5$vQ!s@&X2S1zf3!w1$2S1{g00YfS1|Q1>f8g00Z@S1}g00[]S1~f:f4f3O3!tc&]NS20Q1=!t@$21O3g00^0S22Q1|Q1=f3Q1kO3O1S2!s@$IS24Q11g00^`S25g00`LS26f6!ss$b8S27f<f6f5!so$cjS28f6O1O3f;O3!#62$!s+5i241bpB1124i253pos!s3$5i261c!s1$6Q!vF&tQ!tN$Q25Q26f2O1f1f0O3S29f7!wD&AQ!va%3O2S2:Q1wf3Q!vW&2;!sE$|Q1tf1Q28!vR$3S2<Q1D!t0'!sh-0O2S2=Q1wf0Q1zf4!w#&2>!sl,3Q27!vp$0O3O3Q!w:&Q1}Q!w0&0!w0%Q!w'$!z\%!z#$5O1O2S2?O2S2@O3O2O!~+%5O2!s2%!v7%71n!uw$7i281F!s1$8!v0%!sN%!s$'g00e\S2Af2!xL%g00g>S2Bf7f3!sD$i1S2Cg00iR!u_%O2S2DQ2Dg00j2S2EQ1ug00jLS2F!sG%!vu%GQ1Zg00jiS2Hf9!|3&gO1S2IO2O2!vG$ZQ!sB-9O1S2J!tA$lQS2K!ss/LO2O2i292iv!ub$9f4O3Q!#;t&9f8f6O4!y55f0Q!#;{&7!#4~%C!sR$!s2%!#;q@E!s%$FQ1Gf:Q1Hf<O1Q1YO4!#6G&!#6A&!#6;&!#6546!#3%%8O1Q!#5L$!#4p/!sE0hO2Q!#3i%Q1m!sB1nO2Q!#3%,6Q!~|%8!y5$!~w/Q!~r,yQ1{!yk&;!yk&=!}u,Q21O3Q23!{z06O1Q27f?!};%Q!}6+>!}6=!}1%!}&%!|}:9f:!tj%!|Q%!|@2!{x4=!{x2!u3/!{x+!{]<!{X%!{S=!xq&9!x}+!xqL;Q1Hf=!xqT7!x6&9!xq9!sE0!xq2!sB0!xq27!xq&9!xqJ<!vd&>!xqI@!xq3?!xqb;!xqO>!xq2!u3/!xqcQ2Af6f8f7O3Q2Bf;!xw$2CQ2D!s%$EQ1uQ2G!#4H%=O1Q!#4\2!s:$JO2Q!#4B$!#4<%8!#4<,=f<f:!#4<:Cf;f9!z:S>Q1Hf@!z:T:!yW&<!z:9!sE0!z:2!sB0!z:2:!z:&<!z:J?!x,&A!z:IC!z:3B!z:b>!z:OA!z:2!u3/!z:d!xcP?Q1HfA!xcT;!x$&=!xc9!sE0!xc2!sB0!xc2;!xc&=!xcJ@!vV&B!xcID!xc3C!xcb?!xcOB!xc2!u3/!xcaQ2Af:f<f;!#3u$?f;!#3u=A!#3u5A!#3u7<!#3u,Af@f>!#3u:!z+LAQ1HfC!z+L!s~LBQ1HfD!s~H!zc,?!zG&A!{&9!sE0!{&2!sB0!{&2?!{&&A!{&JD!xu&F!{&IH!{&3G!{&bC!{&OF!{&2!u3/!{&e>f@!|a$2BfCf?!{&>E!{&6E!{&8@!{&-EfDfB!{&7!{0,!z&FDQ1HfF!z&B!smEEQ1HfGO!#]n,4O1Q1XO3!s|;!zY,C!z=&E!zx9!sE0!zx2!sB0!zx2C!zx&E!zxJH!xk&J!zxIL!zx3K!zxbG!zxOJ!zx2!u3/!zxeBfD!|W$2BfGfC!zx>I!zx6I!zx8D!zx-IfHfF!zxP!z$-GQ1!t2%!z$+6!z$<!sk<HQ1HfJ!sk/7!s3/3O1Q1WO3!sz5!zU,G!z9&I!zt9!sE0!zt2!sB0!zt2G!zt&I!ztJL!xg&N!ztIP!zt3O!ztbK!ztON!zt2!u3/!zteFfH!|S$2BfKfG!zt>M!zt6M!zt8H!zt-MfLfJ!ztG!y~-JQ1HfL!yq/9!s3/5!y~6!si3KQ1!tl%!s\+:!{c4!#mo/V!sv$!sx+!zQ,K!z5&M!zp9!sE0!zp2!sB0!zp2K!zp&M!zpJP!xc&R!zpIT!zp3S!zpbO!zpOR!zp2!u3/!zpeJfL!|O$2BfOfK!zp>Q!zp6Q!zp8L!zp-QfPfN!zpA!y|'MQ1HfO!yb/<!s3/8O!#=p2!y|+!yW,N!y;&P!yv9!sE0!yv2!sB0!yv2N!yv&P!yvJS!wi&U!yvIW!yv3V!yvbR!yvOU!yv2!u3/!yvb!w?+O!v{&Q!w^9!sE0!w^2!sB0!w^2O!w^&Q!w^JT!uQ&V!w^IX!w^3W!w^bS!w^OV!w^2!u3/!w^_Q2AfNfPfO!~T%SfO!~T>U!~T6U!~T8P!~T-UfTfR!#R::!x`$Q!xD&S!y#9R!sE&T!y#6!sB0!y#2R!y#&T!y#JW!vr&Y!y#I[!y#3Z!y#bV!y#OY!y#2!u3/!y#`!w=+S!vy&U!w=6!sB0!w=2S!w=&U!w=JX!u0&Z!w=I\!w=3[!w=bW!w=OZ!w=2!u3/!w=]Q2AfRfT!~q$2BfWfS!}<>Y!}<6Y!}<8T!}<-YfXfV!}<@U!xB&W!x^6V!sB&X!x^6V!x^&X!x^J[!vQ&]!x^I_!x^3^!x^bZ!x^O]!x^2!u3/!x^^!vX%W!vt&Y!vt6W!vt&Y!vtJ\!tg&^!vtI`!vt3_!vtb[!vtO^!vt2!u3/!vt[Q2AfVfX!~,$2Bf[fW!|R>]!|R6]!|R8X!|R-]f\fZ!|R;mfY!x=&[!x=6Z!x=&\!x=J_!v0&a!x=Ic!x=3b!x=b^!x=Oa!x=2!u3/!x=\!vV%[!vV&]!vVJ`!tI&b!vVId!vV3c!vVb_!vVOb!vV2!u3/!vVYQ2AfZf\!}D$2Bf_f[!{k>a!{k6a!{k8\!{k-af`f^!{k=]!ww&_!wwJc!uj&e!wwIg!ww3f!wwbb!wwOe!ww2!u3/!wwZ!v6;d!t%&f!v6Ih!v63g!v6bc!v6Of!v62!u3/!v6WQ2Af^f`!|\$2Bfcf_!{,>e!{,6e!{,8`!{,-efdfb!{,;!wW7f!uJ&h!wWIj!wW3i!wWbf!wWOi!wW2g!u3&i!wW^afc!|<$2Bfffb!wW>h!wW6h!wW8cO3f`!$=4'h!{u&|Q1tg00lnS2MQ1Hfi!#<>'j!uz$g00mNS2N!s\$!sG+Z!s0+pO2S2!#_<%1uQ2Og00o6S2P!sW$O1!t5-Q2Mg010ZS2Q!t54!t8$12GS2RQ!sE0Ag013oS2S!s=1uQ1n!s8&O!#Cl+!uw%!sN,S2TQ!tX3AQ2RQ2!u_/AQ2S!s81!t+%H!t+8!sN,S2U!t+3!wc&O!ti+!s5$T!vL&!sp'!sL&U!sL3!t@,!sI,!s`'!s~'!tc-!s$3!|}+jfifgO4f0!w>+Q1Hfk!w93!xC-l!xC+l!xC+V!xC,VQ!x>:Q2Q!sX%!x91!w%$!s@/!w%%!s8/!x/'l!x/8!sN'S2W!x/<!t+3H!t+4H!t+8!sN,S2X!x/:V!ti+!s5$W!v8&!x/2X!sL3!t@,!sI,!s`'!s~'!tc-!x/5!w[0m!w[+m!w[+Y!w[,Y!w[?m!w[<m!w[4m!w[4m!w[8!sN'S2Z!w[<!t+3H!t+4H!t+8!sN,S2[!w[:Y!ti+!s5$!v8'!w[2[!sL3!t@,!sI,!s`'!s~'!tc-!wY3!|b&nfmfk!|b$!wh-o!wh+o!wh&!we+!s=%p!x#+\!wt?p!wt<p!wt4p!wt4p!wt8!sN'S2]!wt<!t+3H!t+4H!t+8!sN,S2^!wt:\!ti+!s5$]!v,&!wt2^!sL3!t@,!sI,!s`'!s~'!tc-!wt3!wB-q!wB+_!wB?q!wB<q!wB4q!wB4q!wB8!sN'S2`!wB<!t+3H!t+4H!t+8!sN,S2a!wB:_!ti+!s5$`!v,&!wB2a!sL3!t@,!sI,!s`'!s~'!tc-!w@1!|6&rfqfo!#9r$!wO's!wO&!wL?t!wL<t!wL4t!wL4t!wL8!sN'S2b!wL<!t+3H!t+4H!t+8!sN,S2c!wL9!us%t!zD+d!tx+!vj$b!sD&!w[2c!sL3!tO,!sI,!s`'!s5$d!tr0!w[1!w'1u!w'<u!w'4u!w'4u!w'8!sN'S2e!w'<!t+3H!t+4H!t+8!sN,S2f!w'?u!w'+g!tx+!v:$e!sD&!w'2f!sL3!tO,!sI,!s`'!s5$g!tr0!w%/!{^&vfufs!#BR02Qfw!w8<x!w84x!w84x!w88!sN'S2h!w8<!t+3H!t+4H!t+8!sN,S2i!w8?x!w8+j!tx+!vG$h!sD&!w82i!sL3!tO,!sI,!s`'!s5$j!tr0O!{;1!vd'y!vd4y!vd4y!vd8!sN'S2k!vd<!t+3H!t+4H!t+8!sN,S2l!vd?y!vd+m!tx+!us$k!sD&!vd2l!sL3!tO,!sI,!s`'!s5$m!tr0O!zt3zfyfw!zt%!vq'{!vq4{!vq4{!vq8|!uk+n!vq<|!vq4|!vq4|!vq8!t+,o!vq?|!vq+p!tb&!v$&n!sD&!vq2o!sL3!tO,!sI,!s`'!s5$p!tr0O2!v$6}!tz+q!v$<}!v$4}!v$4}!v$8!t+,r!v$?}!v$+s!tb&!u7&q!sD&!v$2r!sL3!tO,!sI,!s`'!s5$s!tr0O!yq1~f}f{!#>G,2Qp+01@!uZ'!v5:p+01A!v83!s;1!v;&!s;&!v>5!sT/S2t!vA>!sP+!vD$u!tq&A!uV'!u'+!st,v!s\,!v\2t!sd32v!ts1!sO,!si-!s8$u!uD3!uJ-!v5-B!v57B!v57B!v5;!sT'S2w!v5BB!v5+x!uO&B!v54!st,y!s\,!v52w!sd32y!ts1!sO,!si-!s8$x!uD3O!yu-p+01C!sD$p!yl$!#4q,!s[$D!vK7D!vK7D!vK;!$O}&S2z!vKBE!vK+{!ue&E!vK4!st,|!s\,!vK2z!sd32|!tZ,!vK/z!si/!s8${!sO1!uH9F!tR+}!uHBF!uH+~!tb&F!uH4!st+30!s\,!uH2}!sd330!tZ,!uH/}!si/!s8$~!sO1!xk3G!sB$p!x/$!#3k,!sY$HO!#3k8!u[2I!u['31!tu&I!u[4!$M|&S32!s\,!u[1!tE+!sR,3!sv332!sJ,!um-33!s{/!s8$1!sO1!t94!sV%J!u1+4!t9&J!u14J!t]+5!s\,!u1:!sR,6!sv335!sJ,!u1/6!s{/!s8$4!sO1!wv1K!s@$p!wd$4f0!uG3L!uG&!tL&L!uD4L!}r+!sV'!uA:!$K+&S37!sa&M!ss4!$KP'!sY+!uP/7!t2&!s^/!s8+!tt&!s^/!tU8N!tU+8!tC&N!tU4N!tU1N!tU18!tC&N!tU4N!tU1!s^'!w4-O!s>$p!vG$!w40!sX%!$GP'!tV%P!th4P!th1P!th0!sm+Q!wZ1Q!tw4Q!tw1!sG$O2g015W!ty$!sM&RO1!sZ,!s3$!%7D7!s%5\!s/1`O1!s$ES39O2S3:fQ!$6/%ug017CS3;!tO,O!#69'j!s;63:!#3_0!ug$3!%;T$7O1S3<!uZ$8nS3=!uA'!%:x$3>!s6$!%<c$^!t^'?O2S3@O!#7[0!t]+S!t]7!s;0Z!s;,Q!uS%A!to7AQ3<O2Q!t8'!yE/T!se$!wi%!#6K%!tN+U!tN7V!tN7V!tN+B!tN7B!tN3!sy1W!sy7W!sy+C!sy7C!sy/!uG/X!sc$!u5%!#8l&!t7'Y!t77Z!t7+D!t77D!t71!sb1[!sb+E!sb7E!sb,!tq/\!sa$!t_%!#^m-p+01]!sx&!su6!sJ+^!sJ'!t++g019KS3F!t#$!sL&_!sL$g01;IS3G!#y9%!#=6+G!sM&`O!}q3`!tQ+LO2O2S3H!s]1r!s`-1S3I!uf,IQ1sQ39O1S3!#yz+!sc0!#3j$!tB/!s8+!#3|%!sZ5!%D_8\!s/-\!s8-!sG+dO!~oDO1S3K!u5,K!vo$S3L!up+M!tW@\!#450!t`2!s;2e!tA,N!tT5O!s/'P!s</Q!tj,Q!tL$8O1S3RO2S3S!tr+T!vKC!tN$3OO1S3UO1S3V!tI1W!t3,W!uw&X!t'+Y!wPE3UO!uC2Z!sx,Z!sx&[!sx+\!sx4!w~2!#8$1!s55!%Ke$3]!tE1!s$3S3^!tU,^!%Bk,3_!tZ+`!uQ:!yc24!tW14Q!tJEa!tJ,a!t&$6O1S3bO2S3c!tM+dO!#H~'S3e!s/'f!$';$Q2DQ3H!s2-f!vW-!%CC&1O3S3g!}F&a!~$4a!#4M'hQ!%C&'!sZ$i!t:%j!sz,3g!~8,a!u;%k!u;,kQ3JO2S3lQ!sa%!s^0!}y%a!~34a!#A?'m!s]7!}1'3L!sD&S3n!sG1!{f&3S!sG+o!sG1!zz&3X!sG+p!sG1!zI&3[!sG+q!sG1!y;&3_!sG+r!sD-!x5&3c!sD+s!wz/tO!#AQ+!wZ+2O3S3u!vh&b!wZ4b!wZ+v!wZ,!sZ$wO2O2!#C8'!sv+3O3S3x!sd&c!sv4c!sv+y!sv,!sZ$z!w81!sw+4O3S3{!x\,d!x\%|!x\,|!x\&}!sx,!s[$~!x22!#RR&d!xi4d!xi'40Q!s]6!xi/!sD6!xf-!sD6!xc-!sD6!x`-!sD6!x]-~!x'-3{!xZ0~!xS,!xW$41!vi:5O3S42!vi,e!vi$43!v++43!vi%44!vi,!s[$5!sx14!#H_&e!vi4e!vi+6Q!s]6!vi-!sD7!vi,!sD7!vi,!sD7!vi,!sD7!vi,!sD&!sA,!vi,!sA%!vi/7!|@56O3S4!#Lb&f!{H4f!{H'49!vc,!sZ$:O!|@87O3S4;!w\,!%\4$4<!w\,<!w\&=!sw,!s[$>!xV:8O3S4?!wW&h!wi4h!wi+@!sw,!sZ$A!vV2?!wv0!sD6!wv-!sD6!wv-!sD6!wv-!sD6!wv-A!wv/?!wv0A!wv3B!v/89O3S4C!uu&i!v/4!$;-'4D!v/,!sZ$E!tg2C!v/0!sD6!v/-!sD6!v/-!sD6!v/-!sD6!v/-E!v//C!v/0E!v/3F!v&3:O3S4!#Gu&j!z}4j!z}+H!v&,!sZ$IO!z}8;O3S4J!vh&k!vz4!$<{&S4K!sv,!sZ$!#Ga2!sw'<O3S4M!w//!s^+!sA$N!v:2M!w<0!sD6!w<-!sD6!w<-!sD6!w<-N!w</M!w<0N!w<3O!uN6=O3S4P!uN8!sA$Q!sa%R!tO-P!uQ0Q!tm2P!uQ0!sD6!uQ-!sD6!uQ-Q!uQ/P!uQ0Q!uO1S!uL3>O3S4T!yS&n!ye4n!#N\'K!sW/UO!yb8?O3!v>8?!$Jr$S4V!vv6@O3S4W!vH/!s^+!sA$X!uq2W!vU0!sD6!vU-!sD6!vU-X!vU/W!vU0X!vU1Y!u-6AO3S4Z!u-8!sA$[!sa%!#KH,4Z!u10[!tk2Z!u10!sD6!u1-[!u1/Z!u10[!u//]!u+3BO3S4^!xL%22!x^322!x^4!sW$_O!x^8CO3S4`!uy8!sA$a!tS%b!v\6DO3S4c!v-/!sa+!sA$d!uu2c!v;0!sD6!v;-d!v;/c!v;0!#Ls-4e!tf6EO3S4f!tf8!sA$g!sa%h!tK-f!ti0g!ti2f!ti0g!ti/f!ti0g!tg,i!td3FO3S4!#\F%26!w|46!w|4!sW$k!w|9GO3!uV8G!}\'l!v66HO3S4m!u`/!s^+!sA$n!um2m!um0n!um/m!um0n!um,o!tF6IO3S4p!tF8!sA$q!sa%r!tI-p!tI0q!tI/p!tI0q!tG's!tD3JO3S4!#|/%2:!w64:!w64!sW$u!w69KO3!u68K!w6'v!un6LO3S4w!u@/!s^+!sA$x!uM/w!uM0x!uM'y!s~6MO3S4z!s~8!sA${!sa%|!t%'z!t%0!sD&}!s|3NO3S4~!v<&>!vN4>!vN4NO3S50!vN9OO3!tn8O!vN&51!sX3PO3!tu/!sX+P!sX'2fMi2:2X9pB012:i2;2X8!s2$;f1f0O2n211100001012!s/$00i2<1!#Xa$<i2=2X7!s2$=!sW=!sR'>2X6!s2$>!sRE?2X5!s2$?!sRE@2X!%@}$@!sREA2X3!s2$A!sR'0!sR<B2X!$_b$B!s~EC2X!&+B$C!sRC!s+$9!#g0;!#Z_'3h!#e]6!#[U&3l!#]W&53!sG0!#[M13m!sl'!#]r'5!vK%9S55f0O1Q3j!$cO$i2D1apB112Dep+01[fgO6O4g01;iS56p!#iL3O3Q!#ic$\Q3IQ3JQ!#iW$55!s+$3!u_,54!tq,!#^g'!#Z3'3v!#]-6!#PF'bO1O1S57!|J+57!#PF$58!#[V&59!sa0!uy%b!#I&3b!#I&&5:!t@'!#\'/3u!tD,c!tD%;!tD,;!tD&<Q!#[j1!#[]'d!#DU3d!#K<&5=Q!#[P23{Q!#WI&44Q!#Zt;!#W1'46!sK'!#XW2!#XJ-f!u-%>!u-,>!u-&?Q!#X=;f!vI4f!vI+@!s]'!#V2,48Q!#Tv&4=Q!#UW1!#UJ-h!t\%A!t\,A!t\&BQ!#U=2!#U0'!#R#'4D!#S'&!#R^0!#RQ'j!u-4j!u-+C!#P^&!#P9'4!#pD,k!tg%D!tg,D!tg&EQ!#Ox1!#Ok'l!t<4!$bf'5FQ!#O^%!#M9$4RQ!#Jq'4T!tE,o!tE%G!tE,G!tE&HQ!#J['4VQ!#H#$4\Q!#F#'4^!sl+23!sl%!#rQ+5I!sl$Q!#Ef'4bQ!#CL$4hQ!#Al'4j!si,7!si%J!si,J!si&!#AS&4lQ!#?_$4rQ!#>G'4t!si,;!si%!#qp+5K!si&!#>-&4vQ!#<Z$4|Q!#;b'4~!si,?!si%L!si,L!si%!#;I'51Q52fIpB012:!s+$;!#6^G=!sLH>!sLH?!sLH@!sLH!#9lC!s+$B!srH!#9`b!#7#-!#9`5!#6p&58!#y9<!si+5:!#:,'M!#9`,N!tQ%S5Of0O1Q59!$v1,!#9[$\fhO6O4Q!#9V$!#9?%!#9O']!#:m+Q1n!#9V&O!s+$M!uU,5NQ!#9V4!#kk'3y!#9V6!#8%&5<!#p[<c!~P4c!~P+P!#9s'Q!#9<3!sR%!#8]'40!#9%;e!#9%3e!#9%'R!#9%6!#8$&5?!#9%<!#7u'5@!#9%=!#7h-!#8g:g!uw4g!uw+S!#8g8!sM%!#et'4@!#8n>i!~_%T!t3+5T!#5f%U!#8n<!#8D'5C!#8nA!#`E'4K!#8\6!#7}15F!#8I;m!u~4!$oT'5V!#8I?!sT$20!sf320!sf+W!#8HD!sY%4!sk44!$'6&!#8GC!sV%8!sh4!&;3'!#8FC!sV%<!sh4!&-n'!#8EC!sV%@!sh4!$Pa'!#8D1E!~?$!#8D80!#8DG0!#8DG0!#8DG0!#8DG0!#8DG0!#8DG0!#8DG0!#8DQ!#5m-!#8D6!#5m+!#8D;!si+5P!#J{4X!tN%S5Y!#8A$Q!#8A3]fi!#8A,!#810!#8H'^!$2#$!#8A&YQ2DQ3!#8A-XQ!#8A4!#6p'5=!$$y7!#|K%3}!#8A<!#7[/!#JB8!#{}-!#7}9!#7$'49!#In7!#6y+!#7k;!#6y'5S!#7k=!#H%&5B!#7k<!#72/!#7Y6!#rZ-!#7R<j!#7R$!$2u+5Z!#7R%[!#7R<!#7$/!#7R?!#7,/!#7R4!tr/!#7K9n!#7K3n!#6c'\!#7K?!t'/!#72B!sR/!#6tB!sR/!#6^B!sR/!#6HB!sR-!#621A!|0$!#GP~!#GP~!#GP~!#GP^!#3^-!#Z26!#3^+!#62;!#3^-!#623]!tN%S5^!#Z/$n!#623^fj!#62,!#5s%!#6''_Q3QQ3R!#6'&^Q2DQ3T!uK,5]Q!#6'4!#EQ'5R!#5e6!#WB-!#6':!#WB/!#6'9!$2d,!#6'9!#E;-!s8+!#G&%_!#G&7!#5K+!#6=;!#5K-!#6==!#EP%5U!#6=<!#W5/!#6=7!#zj,!#6=3!#Va&5E!#5{<!#5Q/!#5{?!#E^'5V!#5{7!tX-!#5{9o!#5{3o!#5{'`!#5{@!t'-!#5{C!sR-!#5{C!sR-!#5{C!sR-!#5{C!sR,!#5{1=!|$$!#5{~!#5{~!#5{~!#5{^!#3V-!#5]5!#3V,!#5{;!#3V-!#5{3a!tN%S5b!#5{$o!#5{3_fk!#5{,!#5k%!#5{'`!$M0$!#5{&bQ2DQ3Y!uK,5aQ!#5{4!#CO/!#VC5!#T<,!#5{:!#T</!#5{9!$AC,!#5{9h!#5{3h!#5{'c!#5{7!#51+!#5{;!#51-!#5{=!#Cy%5[!#5{<!#TB/!#5{7!$'g,!#E:<l!#E:$d!ua+5d!#E:%e!#6=<!#5k/!#6=?!#DP'5\!#6=7!tr-!#6=8!#Tw+5W!#6'@!sq-!#6'C!sR-!#6'C!sR-!#6'C!sR-!#6'C!sR,!#6'1!#xi%!s+$!#6'~!#6'~!#6'~!#6'X!#3^-!#T46!#3^+!#6';!#3^-!#6'3!$V}%S5g!#6'$p!#6'3`fl!#6',!#5s%!#6''a!$[;$!#6'&gQ2DQ3\!uK,5fQ!#6'4!#Qi+_!#E$7!#RT,!#6':!#RT/!#6'9!$P&,!#6'9i!#6'3i!#6''h!#6'7!#59+!#6';!#59-!#6'=!#Cv,!#6':!#Rs/!#6'7!$5N,!#6'<m!#6'$i!ua+5i!#6'%j!#6'<!#5Y/!#6'?!#DX'5`!#6'7!tr-!#6'91!wM-!s8+!#EB%k!#6=@!t'-!#6=C!sR-!#6=C!sR-!#6=C!sR-!#6=C!sR,!#6=1!$-C$!#6=~!#6=~!#6=~!#6=^!#3p-!#EB6!#3p+!#6=;!#3p-!#6=3l!tN%S5m!#6=$q!#6=3afm!#6=,!#6,%!#6='b!$h{,!#6B&mQ2DQ3`!uP,5lQ!#6B4!#Cn'5c!#EG7!#RY,!#6B:!#RY/!#6B9!$_$,!#6B9!#5E'4H!#607!#5>+!#60;!#5>-!#60=!#Ct%5e!#60<!#S$/!#607!$@$,!#60<n!#60$!%8P&ZQ5n!$$A%!#6,:!#5[/!#6,>!#DH0!#6,5!to-!#6,92!#6,32!#pj'!#6&>!t$-!#6&C!sR-!#6&C!sR-!#6&C!sR-!#6&C!sR,!#6&1!$;G$!#6&~!#6&~!#6&~!#6&^!#3X-!#EA6!#3X+!#6&;!#3X-!#6&3o!tN%S5p!#6&$r!#6&3bfn!#6&,!#5r-!#6/'cQ3aQ3b!#6&&pQ2DQ3d!uP,5!$s90!#Cm15h!#6&7!#R`,!#6&:!#R`/!#6&9!$mi,!#6&9!$`m-!s8+!$Hh$!#696!#5G+!#69;!#5G-!#69=!#D&%5j!#69<!#R|/!#697!$KN,!#cE4!$9a%5H!#5z;!#5P0!#5z?!#D?'5k!#5z7!tX-!#5z93!#5z33!#5zG!t$-!#5zC!sR-!#5zC!sR-!#5zC!sR-!#5zC!sR,!#5z1!~R%!#5z~!#5z~!#5z~!#5z^!#3P-!#5z6!#3P+!#5z;!#3P-!#5z1!tK%!#5t$s!#5t3cfo!#5t,!#5_%!#5o'd!{P$!#a#'2IO2S5q!#rK+!&2/3!tZ&!sP&rO2S5sQ!|?&!sC,!%7?+S5t!v;-EQ!sT+5rQ3RO!&2b0Q2DQ5tg01=SS5u!%:9%Q!%;U%!%C:I!s%D\!s%:!sA>!s%55O!%1P>5v!sE?!s$I!%=2-S5w!wJ$!s8'!v'~!v'&\Q!u:gS5!'S2$5yg01??Q3>Q3?O2Q1wQ1jQ3!$Ol&j!s<0@!&9p,00!%B:&3>O2S5zg01?gS5{g01@C!sv%f1O3pB0000i2E2H!#l6$EQ5zQ5{!sc'!sz/12Eg01@gS5|!#X8+Q1n!'0l$!%CO$nO2S5}!s4&2M!#IV+!sA$!ss'Q5|!}T&!s@'!sX'!s;'O2Q!sm/!#:o'!t0&~!ua1g01AXS60!#J;+!s{%!'Y7%tQ1nQ1jO3S61O1S6!s<'!s|-Zg01B9S63Q1ng01BVS64!tD2O2Q5~O2!&?g&g01C3S65!sL2!wS&!tu$66!}9'!u;-!#Ya'67!sT%67!v:0g01CZS68!sU2!s~$!u<$2S69!s~$!s7$!s~+!#KZ&S6:!vm%6:!sT$!s~-DAS6;!sU2Q61!v+&!ug+!#=P'1j!uc-DgS6<!sH3!sc+!tU+!$@I'!s5+!sj-EMS6=g01EiS6>!sW2S6?eQ6?Q6!%]K%25!t3+!x4+!s>$6!wv$Q!wq$Q64!s</!$k=%M!s:4!tR'Q65!sB2Q!wk2!sD%7!tc+@!wk&@!wk0Q68!sP2Q!w[2!sD%!$Be&S6!#ID%6A!w[0Q6;!sP2!wV0!sA%9!wV5Q6<!sC3!wQ/!sA%:!s^+!s5'!se,=Q6>!sM2S6BeQ6B!$gq$!s%$Ug01GSS6CO1Q10Q6CO1g01H?S6DQ1tg01H]S6EQ1tf2O2S6Ff1Q!s5%3O2S6GO4g01I;S6HQ1t!sa$IYS6Ig01J=S6J!s;'JhS6Kg01KGS6LQ6Lg01KgS6Mg01LGS6NQ!sQ&Q6KQ!sG$Q!sB%kS6O!sB:MOS6P!tq%N:S6Q!uD$5O2S6Rg01N]S6Sg01ODS6T!w0$!sG%!%Ud%2S6Ug01OgS6V!vn$IO2O3S6W!uF$PJS6XO7S6YQ!tM9Q!tH$Q!t$&UQ!sk&JO2O3Q6S!t;'\!t;+ZO4Q6XO7O7g01PjS6[Q6LO1Q!up9Q!tGJW!tG&3R!tG+!t7,O8g01QL!sl,MO2S6\g01Qnf0f2g01R`g01S:S6]g01SZS6^O!}=$!s6$T:f0f2O2Q6^O3dg01Tf!uK$jf1O3O4S6_i2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$Hi2I4__x!#Vg$Ii2J4__x!#@j$Ji2K4__x!$hE$K!z],2EQ1uf0Q1Zf!&M@0f!#A~$f2!~l%!sM$1Q1Zf2!#B[$6`!sP'Q6`!v?$f3O!&Nu0I!s+$J!s+$Kf0Q4a!#C'$2<O1Q4`fBO4i2L7__arith!u:$L!#Kp+!#CY&2;!#Cv&6a!tA,a!#CE$!#L2$ei2M3H11!si$Mi2N3H10!s3$Ni2O2H9!s2$Oi2P2H8!s2$Pi2Q2H7!s2$Qi2R2H6!s2$Ri2S2H5!s2$Si2T2H4!s2$Ti2U2H3!s2$Ui2V2H2!s2$Vi2W2H!tG%Wi2X2H!tF%Xi2Y7__sat1!sO%Yi2Z!s7&!sl%Zi2[!s7&!t1%[i2\!s7&!tN%\!s+$<i2]3H!'h5%]!#I`/!#GA4j!vI+b!vI+!s@-!&RS30O!$ul&3gQ!sZ-6b!v}%!#V3$!xA-!#IK$d!#IK/dQ5qQ3RO3g01UES6c!&SL&!#H^$2Q1AQ!%t|$ip+01fO2S6d!s;$!'NtJ!u7$!#Ad-!'NzCS6eO2S6f!t5$!si'fQ!#v0/1aO2S6gQ1cO4S6h!sQ@hO2S6iQ1lO4S6j!sQ$m!sN7nO2S6kQ1qO3S6l!sN/5T!&b`+S6m!sA$!};%!&Zz/p+01k!&Xp$p+01n!&[$1S6n!&['8p+020!&[-1p+01o!&[1NS6o!~x-!&[4%!t`$O3S6!%Q,$!&[:F!u0'0O3O3S6q!uQ<0O3O1S6r!&[IQS6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2p+01aQ6cQ6dQ6y!xJ0gQ3K!'6p'Q!'~%2!%Z9:!#Kw1f!#KCB!'~j16z!'+u,!tT&Q!tT=!t9'!%]_0O2O1S6{!s]4!z>'!tB1!'98/!tA&W!sb3!#Ib$!sb5!s`4Z!t{E1!%a`4!sG-!%aI4!s$4!vQ2|!tT4!$Bu'!|{$[!wM$S6}O2!tkB!%bQ-!t43~!ub5^!su'iQ2?!sT070!sT5a!sT%g01U`!tM'j!t4271O4!~i&g!#Vz%!{T$!s$'!#5w%j!sG$!z|%]!t3,iQ3KQ!yX4j!yX,!y&;l!y&Dj!y&<l!y&BjQ3ZQ!wj4j!wj,lO1Q!wb$!w%4jQ3^Q!vi4jQ3aQ!vG-j!#:\+l!#:v%!vV6!sg-k!v/Em!v/Dk!v/<m!v/Bk!v/8k!v/,m!v/<k!v/8k!v/2k!v/,m!v/9!y]&n!sT$O2!'/v&!sX$!v;Eo!v;Dn!v;;!#jE$!v;>n!v;8n!v;+20!v;<n!v;8n!v;2n!#D_+0!v;;!se-o!u@<1!u@Bo!u@8oQ!$1}/!u@9o!u@8o!u@2o!u@,1!u@7!xS%22!wy%!xS/21!uL<3!uLA22!uL722!uL,4!uL;22!uL722!uL1!sq&H!sq'!uL6!sc-3!t\83!t\,5!t\<3!t\83!t\23!t\,5!t\5!w$&6!vW%!w$05!th86!th,8!th<6!th86!th26!th,8!th7!sa-7!tD,9!tD<7!tD87!tD27!tD,9!tD3!v+&:!sN$!v+19!tP,;!tP<:!tP8:!tP2:!tP,<!tP5!s_-;!su8;!su2;!su,=!su1!uE&>!u'%!uE0=!t%8>!t%2>!t%,@!t%3!s]-?!s]2?!s],A!s]/!t^&B!sJ$!t^1A!si2B!si,D!si06c!s[,B!#>k62B!#8MC2E!#8M4S72O4S73!sq3!#3k9!sh4S74O4S75!sf3!|Q%S76!s?2!yd+E!yd&S77!yg$S78!sj3!wp%S79!s?3!vQ%S7:!vT5!'rl&S7;!vW$S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2g01WCS7B!wT'p+02C!w%-fIp+01OfR!#Rg$2AQ3Kg01Y<S7Cg01Y\S7DQ6zO1O1O3eO9Q6cQ73Q7AQ!sz9QQ72fE!sz%Q!sz,QQ7CQ7DQ72!sp15Q7@!sp:WQ74fA!sp%P!sp,W!sp'4!sp16Q7?!sp:ZQ6|f=!sp%O!sp,Z!sp&6|!sp18Q7>!sp9!x7$f9!sp$g01[CS7E!ss%!x`,1nQ77Q7CQ1SO1S7FfSQ!#w-+5yQ1tQ1UQ!#dx-!#dY%1O2S7GQ!#dR%!#`iARQ6S!#`o&R!#`o%6}O2O3S7H!#`l%Q6\Q6_pB212F!s+$G!s+$!%NW$I!tW$!#^t%0!zf&IO2!#^3$f!#pO%2GO1O1S7J!s`$L!#Zk$!uFD!u<L!u6$7H!#c#&!{-$K!#c&%!uR11nO2S7LO3S7M!uUNQ1ZQ7I!&6>$!u^$!sn%N!u^'Q!uP@!uM1g01]8S7O!uD&!uWH!u2%jO2S7PQ6SQ7K!u3B!#n=%3<O2f0!ti/S7QO9!zz+!yx%7DQ6~!zz19Q7=!{l:^Q70f5!{l%N!{l,^!|^'0!sp1:Q7<!sp:aQ71f1!sp%M!sp,a!sp'1!sp+g01]VS7R!|W4;Q3Rf0!si$!#zS&RO2fMi2^2_!x1%^O8O4!s$/!#9[%!}$$BO2ei2_2C!%W2$_i2`2C!%Ve$`!$,@'01!$,7$!$,@1i2a2C!%Ve$a!$,l1!sR6b2C!$OH$b!sREc2C!#`b$c!sREd2C!#i?$d!sREe2C!#\B$e!sREf2C!#j[$f!sR=Q6cQ6fQ6xg01_PS7SQ1;Q6ep+01VQ!s4%!#cO@i!#TJ+!#<4'p!&BW$!+'[?p+01R!t01!t#1h!t#&k!t#2X!s62TO!'|p:p+01N!t1$!t$1!$?9&j!sp2W!s62S!s62OO!'v24p+01J!|'+1!vW$gp!#dy$!t3$i!sk2V!s62R!s62N!s6,LQ!&Hz$JO2!#Q{/3O3S7!s@$IfrQ7E!tG$!t=-39!s3-7C!+e&U!s%:T!#\e,!s$Jf9!#8rl!#;0$R!#:rOf0!#:g,!yg+O1S7U!#:g}!#:K+aO2S7VO3S7W!#:j539O2S7XO3S7Y!#:jPf0!t&&Z!s3%!sp%[!#:l+U!#:lKQ!#:gO!#:\%V!#:\H1a!#:\2!#:Y&!zp0!#8|%!yv%3eO9!#87'6cQ6hQ6w!|q96gQ1cp+01E!{o;6gQ7F!zCt7W!#B7P7Z!w_I!#AwcWQ!#Al&!ygSQ7!&I/$Q!y[=!#?^+1e!vw$!w|$!%d+$!#>l'6jQ6v!wt:iQ1lp+01A!wt<i!#4^&N!#3Cx!}T2h!#GM$\!#GMU1hO2S7]!xF~!xF/\!u$'!&LB'7^!xV[]!sl,Q!#38~!#381^!#38I!tj'!#3=;!y;%7DQ!%#$$!z8,lQ6uQ7R!z54kQ1qf|fr!$<5&qO2!z=&f!#>H,39Q!&7g/!#J>$_Q1o!sA$!s4$`f:!#3PrM!#3PQN!#:n3!%%~$7a!z>~7Mg01_j!s1$XQ!#N;$b!z>[NQ7`!z92a!z9~SQ7b!z9I7`!z4<fQ7_Q1qO3e!uE$^O8!z0$mQ6t!z06!$%S+fx!z5,!$%e%2f!s{,5Z!$%|+!t$1oQ6s!vR$!$&0,6nQ23g01`MS7cp!$%X&f3f2O!#]%$!$]&+!$Di,~!sP+O3S7dO2Q1wQ7d!sQ2!&kJL6O!#Cu=S7!$Re%g01bD!$%\%n!$%\'21f7f6O3S7fO1S7gO1Q1>!$&,$f0!+vH$f6O2O3i2g1!$bJ$gf!#m0$Q7gO1S7hg01b`S7ip+0!#mv%!t1&!uB$1!~#%7ffzfA!{k5!#Yg5D!{L$Ff!yp+O4!yr,I!yr7g01d]S7j!z69!zM@MQ6SQ6U!zM+!}0@Ug01eAS7k!#:U27eO2S7lO3!sn&O7Q!$=v&!tdW!#;a%!tdKQ7k!~S,O7O8!~WA!s+$JS7m!wG'!zf$7Nf1!zH$!$<3$0Q!yN'!sF%f1f!s2$wf2!$<j$39!sE%!$<=4S7nf0!yt&3f9f8O3S7o!x}&3O1f2O3!~1-X!y'0p-!'gy'tQ1IQ6Cg01ehS7pg01fTS7q!$Cw$g=S7r!sJ$QO2Q!s<$Q!s7&!#@:%2!s6'NO2S7sO3O3g01gfS7tO2!t%%Q7p!sa1R!sr3P!s73OO2Q!ss%O3Q!sp%!z~%!'gg$!{&1!s+%Gf3!{0,f1Q6F!{7D!yL:g01hR!s?7f5O6!y<B!$Ef$6O2S7u!yt$!zw$5xO2!zr5!tcP!#N<GZQ7L!#ar%R!{<IRQ!|u,ZQ!|j9!tv:!t_JX!#;u%u!t_+!s}^!#:v$!$HK'!~]`!sr&!vGNg01i6!s4$!#Q{$>O2Q1:!vQ-O8!s$%!~xG!s+$Ki2h4__p!#]E$hS7v!}P1Af3Q1uf2!yX%2!#;3'f2Q1nO2!#3R/2!#3R,!sJ$3Q39O2f4!s7&jf4O2S7wQ1AQ7wQ1wf4Q3=Q3>!$Mf$!#3k-!$>`6!$I</!s+$hS7xf0Q5!';l,!#4,+Q7of1f2fEfIO8!#46-O:O6!#;@$Q7h!#;A%5O2O3f}f8f7f6f5f4f0f2O7i2i2Hb!s]$i!#?~$i2j2NZ!vK$j!s+$ii2k2Hp!s2$ki2l2Hc!s2$!%-Z$!#]B$!#cB$!'to,6pfwf3f2f1f!#xs%!$@]=!$@E-lQ!$@2;!wa$!vw,1!wv,|Q1tf2Q28f4O1O3!t101AQ!,6M,5O1!s\14!$A{%of5!'v:-p+01m!$Ax+!sD'!'v@8!t5&!xp%5!yF%5!tn43Q28!tN$!tn?6!tn35!$EH,!tn<!sD+!'x0:f0!to,6!to%6!to45Q28f7!toB8!to37!to&2f8!to220!to,!sD'!v_>!st$6Q28!t2$!tR?9!tR38!tR&3f9!tR31!tR,!sD'!tR7!x109O2S7yQ1wf9!vC47Q28!tO$!to?:!to39!to&4f:!to>!sD'!x4?!uf'8!t3$!tS?<!tS3;!tS&6f<!tS34!tS,!sD'!vD9!t<<=!t<3<!t<&7f=!t<35!t<,!sD'!t<5!wX0=!zr%=!wU4;Q28!tJ$!v$?>!tj3=!tj&8f>!tj>!sD'!wU?!t<6?!t<3>!t<&9f?!t<37!t<,!sD'!t</!uz0!#:#+zf@!t23?!t2&:f@f1!t218!t2,!sD'!t2,!t00A!t0%A!w+4?Q28fA!w+BB!tb3A!tb&<fB!un39!tb,!sD'!#4i@!,Gz'!t66B!t6&=fCf4!t61;!t6,!sD'!ur2!sh$C!sh&>fDf5!sh1<!sh,!sD'!sh'!vZ0E!vZ%E!vZ4CQ28fE!vZBF!uJ3E!t`&@fF!vZ3=!t`,!sD'!#37C!su/7!su1?!su,AfGf8!uW/6c!uW,H!uW%H!uW4FQ28fHO1O3S7z!uZ>I!uZ3H!tc&CfI!uZ3@!tc,!sD'!uZ5S7{O2S7|O2fAQ6cQ7zQ7|f=Q7SQ1tQ7{f9!u7&!#7r'z!tv$!tS0G!tS&BfHf9O3O3S7}!v;8!sG&S7~!tY+S80O2f5!tJ$}Q80f1Q!#Y3$!sR$fAf5!#Y34!'Xv'7~!vo$Q7~!sC1!#X4,iY!tU&A!v,1:O3S81O1S82!#X41@O!#~+$gf1!ve%!sH$7i!uB$p!$%U&@!t=&C!#Wx$81p+01M!$2a27mQ!#R^,EfKf<O3S8!'P8%2E!#R^AQ7vQ!#F;:EO1Q83f1f2fWf[!#F;4!#E`$!$&r+!uJ$ii2m2HF!s2$m!%1j'!$&\$!%0v8k!sLH5!sL%i2n1x!%2c012n!$%%,o2Hn!s2$o!%37Gl!sL?212Di2p3Hi!sy%!#H+$!$,0$!$,B$6!$,l0O4i2q2DT!sa$qi2r2D!vD%ri2s2D!$i=$si2t2D!$iZ$ti2u2D!we%ui2v2D!$j<$vi2w2D!$je$wi2x2DD!s2$xi2y2DS!s2$yi2z2D!#Mm$zi2{3GL!wI%{i2|3GL!yz%|!uW2!$+T5}3GL!}c%}!sSE~3GL!#Nc$~!sS?212<!'F=-Rp+01Qp+01OO4ei303G1!sm$30i313G1!t/$31!$0~C322G9!sR$2!t{D332G!wn$33!sRE42G!xH$34!$/~C352G6!sR$5!s~E62G5!sR$6!s~E72G!x1$37!s~E82G!xP$38!sRE92G!xO$39!sRE:2G!w_%:!xNCi3;3UT!t#%;i3<2UT!s2$<i3=2MU!s2$=i3>2LV!s2$>i3?2FL!s2$!&e>D3@3D!$4X$3@!~%Ci3A3D!$4Y$3A!t$EB3NGC!sS$B!t$EC3LOG!sS$C!sSED2HS!sR$D!s8$0!sX7!#4^-!s+$1!sLH2!sLH3!sLC!v<EE2CE!u:$E!ufEF1!v9%F!sQEG1W!sQ$Gi3H2m'!s2$Hi3I1m!s1$Ii3J2LB!s2$Ji3K1!y>%Kg01j7!#3P&O1O1eo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma qcoupled_add1_sec : forall L s s' X X' Q Q' mb ms n k (newb : list xbusy),
  qcoupled L s X Q ->
  length (q_loc Q') = length (a_qloc s') -> length (q_glob Q') = length (a_qglob s') ->
  Permutation (qentries (a_qloc s') (q_loc Q') ++ qentries (a_qglob s') (q_glob Q'))
              ((CSec mb ms n, k) :: qentries (a_qloc s) (q_loc Q) ++ qentries (a_qglob s) (q_glob Q)) ->
  Permutation (map qb_slot (q_loc Q' ++ q_glob Q')) (map xb_slot newb ++ map qb_slot (q_loc Q ++ q_glob Q)) ->
  (forall y, In y (x_busy X') /\ xb_st y = BQuar <-> In y (x_busy X) /\ xb_st y = BQuar) ->
  (forall y, In y (x_busy X') /\ xb_st y = BBatch <-> (In y (x_busy X) /\ xb_st y = BBatch) \/ In y newb) ->
  Forall (fun y => xb_st y = BBatch /\ xb_class y = K_BATCH_CLASS /\ 0 <= xb_slot y) newb ->
  (forall y, In y (x_busy X) -> xb_st y = BBatch -> xb_class y = K_BATCH_CLASS -> In (xb_slot y) (map xb_slot newb) -> False) ->
  List.NoDup (map xb_slot newb) ->
  q_pend Q' = q_pend Q ->
  qcoupled L s' X' Q'.
Proof.
  intros L s s' X X' Q Q' mb ms n k newb (LN1 & LN2 & OK & ND1 & ND2 & BS & PS & NN) L1 L2 PE PB HQ HB NEWB FB NDB PD.
  assert (PEQ : Permutation (qprim_ids (qentries (a_qloc s') (q_loc Q') ++ qentries (a_qglob s') (q_glob Q')))
                             (qprim_ids (qentries (a_qloc s) (q_loc Q) ++ qentries (a_qglob s) (q_glob Q)))).
  { pose proof (qprim_ids_perm _ _ PE) as P. cbn [qprim_ids flat_map fst snd app] in P. exact P. }
  unfold qcoupled. cbv zeta. rewrite PD.
  split; [exact L1|]. split; [exact L2|]. split.
  { eapply Permutation_Forall; [apply Permutation_sym; exact PE|]. constructor; [exact I|].
    eapply Forall_impl; [| exact OK]. intros [ch k'] HOK. unfold qentry_ok in *. cbn [fst snd] in *.
    destruct ch as [c' n'| mb' ms' n']; [| exact I]. destruct HOK as (b1' & ctx' & Hin). exists b1', ctx'.
    apply (proj1 (proj2 (HQ _) (conj Hin eq_refl))). }
  split; [eapply Permutation_NoDup'; [apply Permutation_app_tail; apply Permutation_sym; exact PEQ| exact ND1]|].
  split.
  { eapply Permutation_NoDup'; [apply Permutation_sym; exact PB|]. apply List.NoDup_app; [exact NDB| exact ND2|].
    intros k0 Hn Ho. apply (BS k0) in Ho. destruct Ho as (y & Hy & Sy & Cy & Ky). subst k0. exact (FB y Hy Sy Cy Hn). }
  split.
  { intros k0. split.
    - intros H. apply (Permutation_in _ PB) in H. apply in_app_iff in H. destruct H as [H|H].
      + apply in_map_iff in H. destruct H as (y & <- & Hy). pose proof (proj1 (Forall_forall _ _) NEWB y Hy) as (Sy & Cy & _).
        exists y. split; [apply (proj1 (proj2 (HB y) (or_intror Hy)))|]. auto.
      + apply (BS k0) in H. destruct H as (y & Hy & Sy & Cy & Ky). exists y. split; [apply (proj1 (proj2 (HB y) (or_introl (conj Hy Sy))))|]. auto.
    - intros (y & Hy & Sy & Cy & Ky). eapply Permutation_in; [apply Permutation_sym; exact PB|]. apply in_app_iff.
      destruct (proj1 (HB y) (conj Hy Sy)) as [[Hy0 _]|Hn].
      + right. apply (BS k0). exists y. auto.
      + left. subst k0. apply in_map. exact Hn. }
  split.
  { intros c0 k0. split.
    - intros H. apply (Permutation_in _ (Permutation_app_tail (q_pend Q) PEQ)) in H.
      apply (PS c0 k0) in H. destruct H as (y & Hy & Sy & Cy & Ky). exists y. split; [apply (proj1 (proj2 (HQ y) (conj Hy Sy)))|]. auto.
    - intros (y & Hy & Sy & Cy & Ky). eapply Permutation_in; [apply Permutation_app_tail; apply Permutation_sym; exact PEQ|].
      apply (PS c0 k0). exists y. pose proof (proj1 (HQ y) (conj Hy Sy)) as [Hy0 _]. auto. }
  eapply Permutation_Forall; [apply Permutation_sym; exact PB|]. apply Forall_app. split; [| exact NN].
  apply Forall_forall. intros k0 H. apply in_map_iff in H. destruct H as (y & <- & Hy).
  pose proof (proj1 (Forall_forall _ _) NEWB y Hy) as (_ & _ & P). exact P.
Qed.

Section QUpdatesS.
Variables (L : alayout) (st : astate) (X : aconc) (Q : qconc) (mb ms n : Z).
Let ch := CSec mb ms n.
Hypothesis WF : awf L st X.
Hypothesis CP : qcoupled L st X Q.

(* [comment removed for export] *)
Lemma qcoupled_app_sec : forall s' l bl ql qz ia k,
  a_qloc st = l ++ [bl] -> q_loc Q = ql ++ [qz] ->
  a_qloc s' = l ++ [mkABatch (b_count bl + 1) (b_size bl + n) (ch :: b_chunks bl)] -> a_qglob s' = a_qglob st ->
  qcoupled L s' X (mkQConc (ql ++ [mkQB (qb_slot qz) (k :: qb_ks qz)]) (q_glob Q) ia (q_pend Q)).
Proof.
  intros s' l bl ql qz ia k QL QQ QL' QG'.
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _).
  assert (LNl : length ql = length l).
  { rewrite QL, QQ, !length_app in LN1. cbn in LN1. lia. }
  eapply (qcoupled_add1_sec L st s' X X Q _ mb ms n k []); try exact CP.
  - cbn [q_loc]. rewrite QL', !length_app. cbn. lia.
  - cbn [q_glob]. rewrite QG'. exact LN2.
  - cbn [q_loc q_glob]. rewrite QL', QG', QL, QQ. rewrite !qentries_app by exact LNl. cbn [qentries combine b_chunks qb_ks app].
    rewrite <- !app_assoc. cbn [app]. apply Permutation_sym. rewrite ?app_nil_r.
    apply Permutation_middle.
  - cbn [q_loc q_glob map app]. rewrite QQ, !map_app. cbn [map qb_slot]. apply Permutation_refl.
  - intros y; tauto.
  - intros y. cbn [In]. tauto.
  - constructor.
  - intros y _ _ _ [].
  - constructor.
  - reflexivity.
Qed.

(* [comment removed for export] *)
Lemma qcoupled_new_sec : forall s' k24 cnt sz ia k,
  c_count (get_cls st K_BATCH_CLASS) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (cnt - 1)) = Some k24 ->
  a_qloc s' = a_qloc st ++ [mkABatch 1 sz [ch]] -> a_qglob s' = a_qglob st ->
  qcoupled L s' (xbatch X k24) (mkQConc (q_loc Q ++ [mkQB k24 [k]]) (q_glob Q) ia (q_pend Q)).
Proof.
  intros s' k24 cnt sz ia k CNT POS NK QL' QG'.
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & _ & BS & _).
  pose proof (k24_not_busy L _ X k24 cnt WF CNT POS NK) as (NB & KR & _).
  eapply (qcoupled_add1_sec L st s' X (xbatch X k24) Q _ mb ms n k [bbatch k24]); try exact CP.
  - cbn [q_loc]. rewrite QL', !length_app. cbn. lia.
  - cbn [q_glob]. rewrite QG'. exact LN2.
  - cbn [q_loc q_glob]. rewrite QL', QG'. rewrite !qentries_app by exact LN1. cbn [qentries combine b_chunks qb_ks app].
    apply Permutation_sym. rewrite <- ?app_assoc. cbn [app]. apply Permutation_middle.
  - cbn [q_loc q_glob map xb_slot bbatch]. rewrite <- app_assoc, !map_app. cbn [map qb_slot app]. apply Permutation_sym.
    apply Permutation_middle.
  - intros y. rewrite (In_xbatch X k24 y). unfold bbatch. split.
    + intros [[-> |H] S]; [cbn in S; discriminate| exact (conj H S)].
    + intros [H S]. split; [right; exact H| exact S].
  - intros y. rewrite (In_xbatch X k24 y). cbn [In]. split.
    + intros [[-> |H] S]; [right; left; reflexivity| left; exact (conj H S)].
    + intros [[H S]|[<-|[]]]; [split; [right; exact H| exact S]| split; [left; reflexivity| reflexivity]].
  - constructor; [| constructor]. cbn. split; [reflexivity|]. split; [reflexivity| lia].
  - intros y Hy Sy Cy Hin. cbn in Hin. destruct Hin as [E|[]]. apply NB.
    unfold busy_slots. rewrite E. apply in_map. apply List.filter_In. split; [exact Hy| rewrite Cy; apply Z.eqb_refl].
  - constructor; [intros []| constructor].
  - reflexivity.
Qed.
End QUpdatesS.
End CANSEC1.
(* [comment removed for export] *)
