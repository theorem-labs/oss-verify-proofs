(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import AcctCore ModelX NodesA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import BackingAlgebra. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsAsan. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.X2W.AS Require Import MainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Stdio AsanCtrl AsanCtrlProps SizeHist AsanProgDeps
  AsanInv AsanBudget AsanOK RSim Prog ProgA EquivPA.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ProgC ProgAC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanHandoff () := KReplay.lz_vm "##YyI47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z!sD/5Lists7ListDef6Forall00I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS:MainExport5pfact00C!t:~!t:'8!t:$_ok!t;|=MainFactsAsan?!sZ$pure_facts!tEt3X2W4Spec;AsanHandoff:!u\%findK!x/~!x/21K!zI@2!sEA!sd-!zh62!sD=8positive!sKI1!sKG3!tz25Logic2eq01!|~<4bool00K!sFA!sf3!t$,0C46Std!}B+4List7existsb!yN~!yN-9!yN%eqb!wS@1!yk~!yk32!t:~!t:+4zexp03!t9~!t924!t9~!t92!|fA!uj~!uj3!x8~!x835!z_~!z_3!#3183and!~J:!sA$0C5!~K&6ZArith6BinInt1Z2le!sB<6modulo!sF<3mul!sC=addC9!v6sSpec7AsanInv7PRIM_SZ!tQ=sub!tQ~Inv6PTR_SZC!w?76eq_ind!tl<4la!sD?ones!#@1~!#@1&5two64!vb=pow!sC<9land_ones!#9}<list01I!#9c&9micromega:ZM!s1';!s~%!uX$!#DT-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!#<2+!su35eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#3g3!u'31!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4f!|~?=mod_pos_bound!v'I5!#66=t!zF@2!z$F8!sJF5!xGE!#Fh<6option!t[8!ud61!#4v73not!#8q<divid!#99<:mod_!sJ%!ucF7!ucE7!#?F=N02!#;I75False!#3_3!#G2&x!#Gl>lis!x;9!#4m:3!w2D5Psatz06!sOK4!v4>3Pol!~8F!sp&!u>O2!s{K5!sOK7!tLN1!|k@3!y>E!sIF5!#3P59SatDivModCZ_mod_nonneg!s,&!{%F6!sJF!tjF4!zj9or00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Definition a_space_beg0 (V : nat -> Z) : Z := 4096 * V 208%nat - 4096 * V 209%nat + 65536.
Definition a_ptr_array0 (V : nat -> Z) : Z := 4096 * V 226%nat.
(* [comment removed for export] *)
Definition atop_of (sp : word) : Z := bv_unsigned sp - 8388608.
(* [comment removed for export] *)
Definition a_usp0 (V : nat -> Z) : Z := 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ivs_sep_seps : forall l, ivs_sep l -> seps l.
Proof.
  induction l as [|p l IH]; intros H; [constructor|]. constructor.
  - apply Forall_forall. intros q Hq. apply In_nth_error in Hq as [j Hj].
    destruct (H 0%nat (Datatypes.S j) p q ltac:(lia) eq_refl Hj) as [A|B]; unfold wsep; [left; exact A| right; exact B].
  - apply IH. intros i j p' q' Hij Hi Hj. apply (H (Datatypes.S i) (Datatypes.S j) p' q'); [lia| exact Hi| exact Hj].
Qed.

Lemma live_bytes_ivs_sum : forall l, live_bytes l = ivs_sum l.
Proof. induction l as [|[a n] l IH]; [reflexivity|]. cbn [ivs_sum snd]. rewrite <- IH. reflexivity. Qed.

Lemma ivs_sum_app : forall l1 l2, ivs_sum (l1 ++ l2) = ivs_sum l1 + ivs_sum l2.
Proof. induction l1 as [|e l1 IH]; intros; cbn [ivs_sum app]; [lia|]. rewrite IH. lia. Qed.

Lemma ivs_sum_nonneg : forall l, 0 <= ivs_sum l.
Proof. induction l as [|e l IH]; cbn [ivs_sum]; [lia|]. pose proof (bv_unsigned_in_range _ (snd e)). lia. Qed.

Lemma ledger_den_In : forall V l maps, ledger_den V l maps ->
  forall b n k, In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  induction l as [|[b n k|n] l IH]; intros maps HD b' n' k' Hin; cbn [ledger_den] in HD.
  - contradiction.
  - destruct HD as (maps' & -> & HD'). destruct Hin as [E|Hin].
    + injection E as -> -> ->. left. reflexivity.
    + right. eapply IH; eauto.
  - destruct Hin as [E|Hin]; [discriminate|].
    destruct HD as [HD'|(iv & maps' & -> & _ & HD')]; [eapply IH; eauto| right; eapply IH; eauto].
Qed.

Lemma ledger_den_length : forall V l maps, ledger_den V l maps -> (length maps <= length l)%nat.
Proof.
  induction l as [|[b n k|n] l IH]; intros maps HD; cbn [ledger_den] in HD.
  - subst maps. cbn. lia.
  - destruct HD as (maps' & -> & HD'). cbn. pose proof (IH _ HD'). lia.
  - destruct HD as [HD'|(iv & maps' & -> & _ & HD')]; cbn; pose proof (IH _ HD'); lia.
Qed.

(* [comment removed for export] *)
Lemma pfact_In : forall V f, Forall (pfact_ok V) asan_pure_facts -> In f asan_pure_facts -> pfact_ok V f.
Proof. intros V f H Hin. rewrite Forall_forall in H. apply H, Hin. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma live_chunks_ainit : forall sb pa, live_chunks (ainit sb pa) = [].
Proof. intros. unfold live_chunks, ainit. cbn [a_live]. rewrite map_to_list_empty. reflexivity. Qed.

Lemma get_cls_ainit : forall sb pa c, get_cls (ainit sb pa) c = aclass0.
Proof. intros. unfold get_cls, ainit. cbn [a_cls]. rewrite lookup_empty. reflexivity. Qed.

Lemma all_chunks_ainit : forall sb pa, all_chunks [] [] (ainit sb pa) = [].
Proof. intros. unfold all_chunks. rewrite live_chunks_ainit. reflexivity. Qed.

Lemma CH_ainit : forall sb pa, CH [] [] (ainit sb pa) = [].
Proof. intros. unfold CH. rewrite all_chunks_ainit. reflexivity. Qed.

Lemma commit_bytes_ainit : forall sb pa, commit_bytes (ainit sb pa) = 0.
Proof. intros. reflexivity. Qed.

Lemma AINV_init : forall ATOP sb pa, sb mod 65536 = 0 -> 0 < sb -> pa mod 4096 = 0 -> 0 < pa -> AINV ATOP [] [] (ainit sb pa).
Proof.
  intros ATOP sb pa H1 H2 H3 H4. unfold AINV.
  rewrite all_chunks_ainit, CH_ainit. change (qbatches [] (ainit sb pa)) with (@nil abatch).
  split.
  { intros c Hc. unfold cls_inv. rewrite get_cls_ainit, all_chunks_ainit. change (qbatches [] (ainit sb pa)) with (@nil abatch).
    unfold max_count, ainit. cbn [a_cinit c_allocated_user c_mapped_user c_mapped_free_array c_num_freed c_count aclass0 cntP zlen List.filter length Z.of_nat].
    unfold nbatch. unfold UNUSED_MAX, K_FREEARR_OFF, K_USER_MAP, K_FREEARR_MAX, K_FREEARR_MAP. cbn [zlen length Z.of_nat].
    destruct (c =? K_BATCH_CLASS); rewrite Z.mul_0_r; repeat split; cbn; try lia; reflexivity. }
  split; [constructor|]. split; [constructor|].
  unfold ainit. cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array bsum zlen length Z.of_nat].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|].
  split; [intros id ch Hl; rewrite lookup_empty in Hl; discriminate|].
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  change (live_budget (ainit sb pa)). unfold live_budget. rewrite live_chunks_ainit. unfold AsanInv.cntP, AsanInv.zlen. cbn [secs secbytes flat_map List.filter length Z.of_nat].
  split; [| split; [unfold SMAX, HB; cbn; lia| unfold LSBYTES, HB; lia]].
  intros c Hc. rewrite Z.mul_0_r. unfold LMAX, HB. destruct (c =? 1); [lia|]. destruct (c =? 2); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | PDisjS a1 n1 a2 n2, PDisjS a1' n1' a2' n2' => zexp_eqb a1 a1' && zexp_eqb n1 n1' && zexp_eqb a2 a2' && zexp_eqb n2 n2'
  | _, _ => false
  end.

Lemma pfact_eqb_eq : forall f g, pfact_eqb f g = true -> f = g.
Proof.
  intros [n lo hi|e lo hi|a1 n1 a2 n2|a1 n1 a2 n2] [n' lo' hi'|e' lo' hi'|a1' n1' a2' n2'|a1' n1' a2' n2'] H; cbn in H; try discriminate.
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. subst. reflexivity.
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply zexp_eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. subst. reflexivity.
  - apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply zexp_eqb_eq in H1. apply Z.eqb_eq in H2. apply zexp_eqb_eq in H3. apply Z.eqb_eq in H4. subst. reflexivity.
  - apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply zexp_eqb_eq in H1. apply zexp_eqb_eq in H2. apply zexp_eqb_eq in H3. apply zexp_eqb_eq in H4. subst. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma pfact_find : forall V f, Forall (pfact_ok V) asan_pure_facts -> existsb (pfact_eqb f) asan_pure_facts = true -> pfact_ok V f.
Proof.
  intros V f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.

Definition uns2 (p : word * word) : Z * Z := (bv_unsigned (fst p), bv_unsigned (snd p)).
Lemma reserved_eval : map uns2 (segments_reserved asegs) = [(65536, 176128); (241664, 593920); (835584, 20480); (856064, 5951488)].
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Definition resv_entries (V : nat -> Z) : list (word * word) :=
  flat_map (fun e => match e with LMap b n _ => [(wa (zv V b), wa n)] | LFog _ => [] end) asan_ledger
  ++ segments_reserved asegs.
Definition iv_of (e : word * word) : Z * Z := (bv_unsigned (fst e), bv_unsigned (fst e) + bv_unsigned (snd e)).
Definition resv_of (V : nat -> Z) : list (Z * Z) := map iv_of (resv_entries V).
Lemma live_bytes_uns2 : forall l, live_bytes l = fold_right (fun q acc => snd q + acc) 0 (map uns2 l).
Proof. induction l as [|[a n] l IH]; [reflexivity|]. cbn [map fold_right uns2 fst snd]. rewrite <- IH. reflexivity. Qed.
Lemma Forall_uns2 : forall (P : Z * Z -> Prop) l, Forall P (map uns2 l) -> Forall (fun e => P (uns2 e)) l.
Proof. induction l as [|e l IH]; intros H; [constructor|]. cbn [map] in H. apply Forall_cons_iff in H as [H1 H2]. constructor; auto. Qed.
Lemma reserved_facts :
  Forall (fun e => bv_unsigned (fst e) + bv_unsigned (snd e) <= RES_HI) (segments_reserved asegs)
  /\ zlen (segments_reserved asegs) <= LEN0 /\ live_bytes (segments_reserved asegs) <= RTOT0
  /\ Forall (fun e => 65536 <= bv_unsigned (fst e) /\ bv_unsigned (fst e) + bv_unsigned (snd e) <= 6807552) (segments_reserved asegs).
Proof.
  pose proof reserved_eval as E. split; [|split; [|split]].
  - apply (Forall_uns2 (fun q => fst q + snd q <= RES_HI)). rewrite E. unfold RES_HI. repeat constructor; cbn; lia.
  - unfold AsanInv.zlen. rewrite <- (length_map uns2), E. unfold LEN0. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  - rewrite live_bytes_uns2, E. unfold RTOT0. cbn -[Z.le Z.pow]. lia.
  - apply (Forall_uns2 (fun q => 65536 <= fst q /\ fst q + snd q <= 6807552)). rewrite E. repeat constructor; cbn; lia.
Qed.

(* [comment removed for export] *)
Lemma region_free_of_hull : forall l (g G : Z), 0 <= g -> 0 <= G -> g + G < 2^64 ->
  Forall (fun e => 65536 <= bv_unsigned (fst e) /\ bv_unsigned (fst e) + bv_unsigned (snd e) <= 6807552) l ->
  (g + G <= 65536 \/ 6807552 <= g) ->
  region_free l (Z_to_bv 64 g) (Z_to_bv 64 G) = true.
Proof.
  induction l as [|[a sz] l IH]; intros g G Hg HG Hhi HF HD; [reflexivity|].
  apply Forall_cons_iff in HF as [H1 HF]. cbn [fst snd] in H1.
  cbn [region_free]. rewrite (IH g G Hg HG Hhi HF HD), andb_true_r.
  unfold iv_overlap. rewrite !unsigned_lit by lia.
  apply negb_true_iff. apply andb_false_iff.
  destruct HD as [HD|HD]; [right| left]; apply Z.ltb_ge; lia.
Qed.

(* [comment removed for export] *)
Lemma placement_facts : forall V, Forall (pfact_ok V) asan_pure_facts ->
  4295491576 <= V 208%nat <= 34326181871 /\ 0 <= V 209%nat <= 15 /\ 1662 <= V 226%nat <= 34359734272
  /\ (4096 * V 208%nat) mod 65536 = 4096 * V 209%nat
  /\ (0 <= V 6%nat <= 255 /\ 0 <= V 10%nat <= 7 /\ 4294901760 <= V 0%nat <= 4294967295)
  /\ 4096 * V 208%nat + PRIM_SZ <= 32768 * V 0%nat + 4096 * V 10%nat - 8388608
  /\ 4096 * V 226%nat + PTR_SZ <= 32768 * V 0%nat + 4096 * V 10%nat - 8388608.
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanHandoff ()) [] "#$Drp%1p%2p%3p'2g0000g000OS10pB1!s4&mg001NS11g003:S12f0O1g004gS13O3g006^S14f1g008OS15g00:;S16Q!s%~!s%~!s%~!s%~!s%~!s%~!s%mg00:ZS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1!sH%>!s/%!s$~!s$~!s$~!s$~!s$=S1?g00;9S1@g00;WS1AQ!s%$g00<<S1BQ!s%QA!s%Gg00<aS1C!tO%D!s,%E!s,%F!tl1GO1S1HO1!s$IS1IQ1@!t`4!tu8B!s%I!sP>!u6&JO1S1K!tQ,LO1S1MO1!s$WS1NO3S1Of0g00=FS1Pg00=`S1Qg00>@S1RO2S1Sg00>`S1TQ!s>$?:S1UQ11g00?VS1VQ1OO1Q13O3Q1RO3dO4Q12f1Q1OO2Q14f2Q15!}q$?O1S1Wg00AFS1X!vX$KO1S1YO3S1Zf1Q1SQ!t3$Q!t-$Q1VQ1Z!t%62Q1Z!t%%3!t%'!s%SW!v:G[!tq$!x?;A!w[,!sc7\!sc'!s%DB!s%L!xT2S1]!s73^!s71!sC1_O3S1`f2!w-7`!w-63Q1`!w-%4g00Adg00CPS1ag00E;S1bg00FfS1cg00HQS1dQ!|M%eO1g00HoS1f!w/%2g00JZQ1bQ1c!v4$!sM$gO1S1hQ1f!y/$O2S1i!sF']O1S1jO1O2O2Q1XQ1XO3S1kf3!u07k!u064Q1k!u0%5!y8$<Q!z-&!|;$lO3S1mf4!st7m!st65Q1m!st%6!st$>!st'!}A$nO3S1of5!st7o!st66Q1o!st%7!st$7!y?L!s%/]!xW=!x_,p!#4L3!s%2!yE8S1qO3S1rf6!uI7r!uI67Q1r!uI%8g00LES1sQ1i!{gO!s28!s%/H!th%tO1S1u!tx,v!u77!s$3S1wQ1a!s%$!zA+!so$xO1!z>$7O1O2!sC$!zN%>!z9'cQ1d!tS-!t<&S1yO1S1z!zt%{!x-X!s%8BQ1yO1!s$SS1|O4S1}f7!wv7}!wv68Q1}!wv%9Q1s!uo-[!v#%@!tV$S1~Q1{Q!t+$20f8!t+620!t+69Q20!~R$N1S21g00NLS2!s6$gS23Q1If:!#8Z$24O2Q23Q24Q1N!w7$2!s%%3Q1Xf:Q1WO1S25!sK&5Q1YO2O2S26!sN-\f:!u,$S27!sN&7Q1_!sN%8Q22!u$$0g00OCS29g00OcS2:Q1gQ24O2S2;!ud$uO1S2<O2Q!sA&5O2O3S2=!t7'!tb-<O1S2>!t:&>Q1l!u/7>O1S2?!sK&?Q1n!sK+3Q1pf:!z1'23!s2&Q1qO2!s$%S2@!sP%g00P@S2AQ2;g00P]!vr$RCS2BQ2A!tx$x!sp-!u/%?!zv%~O2S2C!tN&A!sC'7!sh%`O2Q2C!t9%DO2S2EO2S2FO2S2GO2f8Q21Q26Q2Gf7!s1$8Q2Ff6!s1$=Q2Eg00TE!vr%TaS2H!tm%U?!vg$EO1S2I!y\%0!v1+Q29!tU'ef;!#8c%f!y;%U]S2JO2S2K!t}&KQ1XO2O2i201zpB0120f5!sh$;g00WGS2L!}$'!#AH$2MQ2I!uE%Ng00WdQ2;Q2Ig00XGS2Og00XgS2PO1g00YSS2QQ!s3&Z3S2RQ1!#RC$ZQS2S!s3+oS2Tg00[SS2U!s;'\>S2Vg00\]S2WQ2Wg00]=S2Xg00]]S2Y!v2%^HS2ZQ10!u<$S2[g00^kS2\Q!s<%!tx$4g00_RS2]O7g00`2Q!t3&Q2!sZ$^g00`Tf0!#=@,g00aFf0f!xL$RO3dg00b!w&$1Xf1O3O4S2_i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wb'IO2f0i247__arith!sD$4O3O6!x/8!|+$S2`Q2NO2Q!x&%a!x&&a!x&&g00bQ!z5%f;!#=v&2bQ2<Q2O!wE$Q!wM&Q!wH&Q!wC&Q2T!v+,VQ!w/$Q2XQ!v}$Q!vm$c8S2c!vm'<O2S2dO4Q2]O7Q2^Q2_!uu%!ui%!u`%g00c_S2e!u@$<O2f0!uZ'!uX1b!sv&fO2Q2eQ2f!s6$O2!sC$!uC$<!#4h%gO2S2h!sE$!wK$P!t[$!sL'=!ui&!su&iO!#45%f0Q2iO3S2jeQ2j!sY$!v+1g00d;S2kQ10f!sf$!zP+dYS2l!v87g00e=S2m!vT9!vkAQ2\g00eaS2n!u<$CO2S2o!vk&S2p!sfBoQ2\Q2[!sV&!{2$fDS2qQ2W!x7Dog00ffS2r!sg-8!x-;i254__x1!~l$5!#3`-f0!#6D$!|}%!w-+1Q1XO3!#]p$pB1125f0!#43/?!#43&2O2S2s!{,$f4O!t>%4i265heq_u!s5$6!s{%!sf0=!#4s,!sc$!t?$!vc$0g00gMS2t!xb+1XO3O1S2u!#:-'Q29f2!xP$1XO3g00gfS2vf2f3O2!u+%S2wQ2vf1f!uK+Q29f3!s5%XO3S2x!sO%Q2xQ2vf3!u4%!#`Y%hFf2f1f0O3f1n20010!s#$12!s-%0pB0000i271b!vr$7i281a!s1$8!u;%Q2uQ2w!v`-7!s+$8f0Q!vM$!{Y3?!{Y1y!wQ+2Q2yO3S2zeQ2z!~\Cg00hj!{0Tg00iN!t\$!~r%MO2g00j1Q1FO1O3S2{Q!y~06!y~;!w/'LQ2MQ1@!sf%2S2|!wm'jO!v0%!#3G&!y6&!xZ'!v6$!x[$ef1O4Q2vQ2JQ2s!t^%l!vx&!sQ&!ya'A!#@v%}!z@%Q2:f0!#6U%~O3!#;G$!vj&4!#=`&}O2O!{[$!st4C!zW'6O2Q2~O3!wo3D!wo030!wo+7Q30O3S31eQ31!ty'0g00kFS32Q2Pg00kfS33g00lRS34!sD%m;!s-&d!sW$d!#=+$2g00nES3!}c$1;O2S36O3S37Q!s9&9O2S38O3Q33Q!sq$!s?'!td$9!s4'6!#@n%S3:!wG$nnS3;!sW':Q!tS'oZS3<!s1$10CS3=!sb$!#Hdj!s%5!#HsU!s$'S3>!wD$!uV&7O2S3?O3!s6':O2S3@O3O3g010lS3A!#DC$Q!wH$!vK-7Q!s]%!v'+<!s+$!upO3!#dH>2!t-&!t'%9!s/'6!t71gO2S3B!u3'8O2O3S3CO3O3O3Q!u2%!~Q'!s9$!#;,'11XS3DQ10Q!#;3$2O2S3Ef1Q!s;%!sA/3O2S3Ff3!#32&O4!s2/O4!#>x+l!#3@U126S3G!s1&YS3HQ!#3N'1eO2Q!#;`%!#EC%2S3IO3Q2oO3Q2rQ!sT&!sI%BQ1D!|g%{O3!#?w'!#;S&!tj:!#=M9!#<hEcQ!#A,'!t6]!#>]CQ3I!#>M&3J!sVA3IQ!#Fd'1YO2!tk6!uJC!vp+Z!yt,KQ3I!vn+O8O8!#>e<!#>]$i294__x2!s4$9i2:4__x!sB%:!s}$!#656!#=a':f2Q2|O2!#DI,!#Bh$ef1!#D<'!s?'!zY$LQ23f3!#QS%!#6J%3!#6k%4O2!#?m,!s+/125!s+$9!s+$:f0f3fFQ1WO1f9f2f:fCO6!#9Z-i2;2Hk!u<$;i2<1!s1%<f1f0O2i2=1xn201100001012112=000i2>2Hv!sh$>i2?1H!s1$?!s7'@1!#@p$@i2A1B!s1$Ai2B2H!tC%BQ21Q2@Q2D!vV,!#=W2!}f&!}q$F!}CF!zGW!x|%pO2S3M!yz$!}#+!}J&N!|}+!z_@N!z_-q!z_-S3O!|OZ!{zPn!tA0P!~z~!tA+l!tA0Q!tA,!uE:Q!s@<PQ3OO7!}8I!}0%!}$3!#XL'!|Q$3f2!#XB%!|],2O2S3R!sB&!#Y%'!s8+!#Y`-!}++!#Yu4!#\C$f4!#Yl3!#\7$f5!#Yb,!}QJ;Q17O1f;Q1>!s,%<O1f3f4f5!}['g013<Q2AQ2`Q2HQ2;Q1jO!uF$S!#J=$!#Ps$3S!s1+!s<-!#Jw-<!#CF%!sl$h!sl&!sS$!t|2-!s%&!w#,10!#>d&;!#=N3!#=K-xO2Q36!#=s+!sB%BQ3@O3!s4-:!#=]$!#=_%S3T!t+'T!t54!#>=$=O2!tF:BQ!#Cq$!#>X-!st,!#>_,!#>c-!#>I54O2f2!#>F,!#3zGg013mS3U!#4#T3G!s+$H!s+$K!#3}&DO2S3VO3S3W!|u'~O2S3XO3S3YQ2\!s^'!sd-!sN&!w@$IO3!sz,3NO3O3S3Z!sI'z!#Az$[!#5$H!t1%[!sc'|!sc%\!tS$W!#>\K!v:goO3S3]!tW'w!tW%^!tW$!uBJ!u+%]!#@b~Q!#96$!#@b'g014QS3_!sX7f6O6!#B7~!#:S+!tN:7!tN^!sy:8O6!v>BV!#93,_!#CJ7!#=nsIO2!tC$o!y=H!#:}/N!tp8!y-W^Q2\g0155!s4$ZQ!~+%`!zxI!~S%!sS'!#;j&!#;pRi2C4__x4!s4$Ci2D4__p!#^1$Di2E4__p!#FR$Ei2F4__p!sj%F!#8X7g015XS3aQ!#lo,!#F,$bQ1~O2!s;$!#m[&!#mV'f!#Pz$1zO2S3c!#:>$2AQ3cQ1|O2Q3b!#QA$!s|11O2S3d!~R$!s|02!sX&!su&e!su,e!su&d!#=603!#W\&!#=`&5O2f8!s7$f:Q23f!#r8&!sH'I!#=i,!#sF+!ti-6O2!tf&!#pA,7!ud+8!ud%~O2S3fO!sa19!s@&Q3f!#>g;!#>yC!s+$C!s+$D!s+$E!s+$Ff0!u6$\f<!#tj$3g!u>%<!#s@$3hQ1n!s8+!#r|&Q3gQ3h!s8'2gf2!#?i$f8f:O=!#?m$i2G7__sat1!z'%GQ2DeO4!s$'i2H2D!z?%Hi2I2D!sL%Ii2J2H!#]i$Ji2K3H1!s3%Ki2L2H!#@q$L!#J1$i2M2H3!s2$Mi2N2H!su%Ni2O2H!su%Oi2P2HP!z\$Pi2Q1V!s1$Qo").
Qed.

Lemma ivs_wf_of_bounds : forall l K, K <= 2^64 ->
  Forall (fun iv : word * word => bv_unsigned (fst iv) + bv_unsigned (snd iv) <= K) l -> ivs_wf l.
Proof. intros l K HK H q Hq. rewrite Forall_forall in H. unfold iv_wf, B, BackingAlgebra.S. pose proof (H q Hq). lia. Qed.

(* a worker : helpers for the launch's reservation tail rx (amodel's am_reserved) *)
Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a n] l IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.
Lemma live_bytes_sum_sizes : forall l, live_bytes l = AsanPlanSound.APS.sum_sizes l.
Proof. induction l as [|[a n] l IH]; [reflexivity|]. cbn [live_bytes AsanPlanSound.APS.sum_sizes fst snd]. rewrite IH. reflexivity. Qed.
Lemma sum_sizes_nonneg : forall l, 0 <= AsanPlanSound.APS.sum_sizes l.
Proof. induction l as [|[a n] l IH]; cbn [AsanPlanSound.APS.sum_sizes fst snd]; [lia|]. pose proof (bv_unsigned_in_range 64 n). lia. Qed.
Lemma region_free_app : forall l1 l2 lo n, region_free (l1 ++ l2) lo n = (region_free l1 lo n && region_free l2 lo n)%bool.
Proof. induction l1 as [|[a sz] l IH]; intros l2 lo n; cbn [app region_free]; [reflexivity|]. rewrite IH. apply andb_assoc. Qed.
Lemma region_free_of_wsep : forall l (lo n : word), (forall e, In e l -> wsep (lo, n) e) -> region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n H; [reflexivity|]. cbn [region_free].
  rewrite (IH lo n (fun e He => H e (or_intror He))), andb_true_r.
  pose proof (H (a, sz) (or_introl eq_refl)) as Hw. unfold wsep in Hw. cbn [fst snd] in Hw.
  unfold iv_overlap. apply negb_true_iff. apply andb_false_iff.
  destruct Hw as [Hw|Hw]; [right| left]; apply Z.ltb_ge; lia.
Qed.

Lemma AMI_init : forall V sp fs mo,
  amodel V sp fs mo -> Forall (pfact_ok V) asan_pure_facts ->
  AMI (resv_of V) (atop_of sp) [] (ainit (a_space_beg0 V) (a_ptr_array0 V)) (MX mo []).
Proof.
  intros V sp fs mo HM HP. destruct (placement_facts V HP) as (F208 & F209 & F226 & FR & _ & _ & _).
  destruct HM as [Hh Hfds Hfs Hres Hlim Hbrk Hsbrk Htop Husp Hmaps Hkinds Hsep Hbnd Hlzb Hnawf Hnasub Htot Hnl Hab Hbud Halw Hnd Hmat
                  Hmres Hrdr].
  (* a worker : the reserved list is the image segments followed by the launch's tail rx (the vDSO pair) *)
  destruct Hres as (rx & Hres & Hrx & Hrxlen & Hrxsum & _).
  unfold AMI. rewrite m_vm_materialized_MX, m_vmmaps_MX, m_vm_lazy_MX. change (Pm (MX mo [])) with (Pm mo).
  destruct reserved_facts as (R1 & R2 & R3 & R4).
  set (ATOP := atop_of sp). assert (EA : ATOP = bv_unsigned sp - 8388608) by reflexivity. clearbody ATOP.
  assert (W1 : ivs_wf (vm_maps (m_vmmaps mo))).
  { apply (ivs_wf_of_bounds _ ATOP ltac:(lia)). eapply Forall_impl; [|exact Hbnd]. cbv beta. intros iv (_ & _ & _ & _ & _ & H). lia. }
  assert (W2 : ivs_wf (vm_noaccess (m_vmmaps mo))) by (apply (ivs_wf_of_bounds _ (2^64) ltac:(lia)); exact Hnawf).
  assert (W3 : ivs_wf (m_vm_lazy mo)).
  { apply (ivs_wf_of_bounds _ ATOP ltac:(lia)). eapply Forall_impl; [|exact Hlzb]. cbv beta. intros iv [_ H]. lia. }
  (* [comment removed for export] *)
  assert (END : forall b n, In (b, n) (vm_maps (m_vmmaps mo)) -> bv_unsigned b + bv_unsigned n <= ATOP
                             /\ (bv_unsigned b + bv_unsigned n <= 65536 \/ 6807552 <= bv_unsigned b)).
  { intros b n Hin. rewrite Forall_forall in Hbnd. destruct (Hbnd _ Hin) as (_ & _ & _ & _ & A5 & A6). cbn [fst snd] in A5, A6.
    unfold MainEntry.AIMG_LO, MainEntry.AIMG_HI in A5. lia. }
  split; [reflexivity|].
  split; [exact Hlim|].   (* [comment removed for export] *)   (* [comment removed for export] *)
  (* a worker : AMI's third conjunct is amodel's am_mres (cs_ok co_mres): AsanPlanSound.APS.iv_disjoint is wsep *)
  split. { eapply Forall_impl; [|exact Hmres]. cbv beta. intros iv H. eapply Forall_impl; [|exact H]. cbv beta.
           intros q Hq. exact Hq. }
  assert (L4 : length (segments_reserved asegs) = 4%nat).
  { rewrite <- (length_map uns2 (segments_reserved asegs)), reserved_eval. reflexivity. }
  (* a worker row 27: the port-introduced total of reserved_eval's four sizes is row 27's 176128 + 593920 + 20480 + 5820416 (rows 1-3: 6057984) *)
  assert (B4 : live_bytes (segments_reserved asegs) = 6742016).
  { rewrite live_bytes_uns2, reserved_eval. reflexivity. }
  rewrite Hres.
  split. { unfold AsanInv.zlen, LEN0. rewrite length_app, L4. lia. }
  split. { rewrite live_bytes_app, B4, live_bytes_sum_sizes. unfold RTOT0. pose proof (sum_sizes_nonneg rx). lia. }
  split. { eapply Forall_impl; [|exact Hbnd]. cbv beta. intros iv (A1 & A2 & A3 & A4 & A5 & A6). unfold entry_ok. repeat split; try assumption. lia. }
  split; [exact W2|]. split; [exact W3|]. split; [apply ivs_sep_seps; exact Hsep|].
  split. { split; [unfold atop_ok, ACEIL, AsanInv.ATOP_MAX; lia|]. unfold alloc_top, stack_max_size. rewrite Htop. lia. }
  exists (vm_maps (m_vmmaps mo)). split; [rewrite app_nil_r; reflexivity|]. split.
  - (* [comment removed for export] *)
    cbn [ledger_den asan_ledger] in Hmaps.
    pose proof (ledger_den_In V asan_ledger _ Hmaps) as HIN. pose proof (ledger_den_length V asan_ledger _ Hmaps) as HLEN.
    unfold START, ainit. cbn [a_space_beg a_ptr_array].
    assert (INL : forall b n k, In (LMap b n k) asan_ledger -> In (went (zv V b, n)) (vm_maps (m_vmmaps mo))).
    { intros b n k H. exact (HIN b n k H). }
    Ltac inled := cbn [In asan_ledger]; repeat (try (left; reflexivity); right).
    assert (INP : In (went (4096 * V 208%nat, PRIM_SZ)) (vm_maps (m_vmmaps mo))).
    { apply (INL (ZMul (ZLit 4096) (ZV 208)) _ AsanPlan.AP.KRW); inled. }
    assert (INQ : In (went (4096 * V 226%nat, PTR_SZ)) (vm_maps (m_vmmaps mo))).
    { apply (INL (ZMul (ZLit 4096) (ZV 226)) _ AsanPlan.AP.KNONELAZY); inled. }
    pose proof (END _ _ INP) as [EP _]. pose proof (END _ _ INQ) as [EQ HQ]. cbn [fst snd] in EP, EQ, HQ.
    rewrite !unsigned_lit in EP by (unfold PRIM_SZ; lia). rewrite !unsigned_lit in EQ by (unfold PTR_SZ; lia).
    rewrite !unsigned_lit in HQ by (unfold PTR_SZ; lia).
    split.
    { exists (4096 * V 208%nat). split; [exact INP|]. unfold a_space_beg0, PRIM_SZ, KHIGH in *. lia. }
    split; [exact INQ|].
    split; [unfold a_ptr_array0; lia|].
    split.
    { (* a worker : the image's part as before; the tail rx because the pointer array is a map and every
         map is apart from every reserved range (am_mres) *)
      unfold a_ptr_array0. rewrite region_free_app. apply andb_true_intro. split.
      - apply region_free_of_hull; [lia| unfold PTR_SZ; lia| unfold PTR_SZ in *; lia| exact R4| exact HQ].
      - apply region_free_of_wsep. intros e He.
        rewrite Forall_forall in Hmres. pose proof (Hmres _ INQ) as HD. rewrite Forall_forall in HD.
        rewrite Hres in HD. pose proof (HD e (in_or_app _ _ _ (or_intror He))) as HDe. unfold went in HDe. exact HDe. }
    split; [apply (INL (ZLit LS_LO) _ AsanPlan.AP.KRWLAZY); inled|].
    split; [apply (INL (ZLit GAP_LO) _ AsanPlan.AP.KNONELAZY); inled|].
    split; [apply (INL (ZLit HS_LO) _ AsanPlan.AP.KRWLAZY); inled|].
    split; [unfold AsanInv.zlen, LEN0; cbn [length asan_ledger] in HLEN; lia|].
    split. { rewrite live_bytes_ivs_sum. rewrite ivs_sum_app in Htot. pose proof (ivs_sum_nonneg (vm_reserved (m_vmmaps mo))).
             unfold TOT0. unfold asan_totsz in Htot. lia. }
    (* [comment removed for export] *)
    unfold resv_of, resv_entries. rewrite map_app. apply Forall_app. split.
    + apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv as (e & <- & He). apply in_flat_map in He as (le & Hle & He).
      destruct le as [b n k|n]; [|destruct He]. destruct He as [<-|[]].
      exists (wa (zv V b), wa n). split; [apply in_app_iff; right; exact (INL b n k Hle)|]. unfold iv_of. cbn [fst snd]. lia.
    + apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv as (e & <- & He).
      exists e. split; [apply in_app_iff; left; apply in_app_iff; left; exact He|]. unfold iv_of. cbn [fst snd]. lia.
  - rewrite commit_bytes_ainit, Z.add_0_r.
    assert (W4 : AsanCeil.init_sp_ok (m_vmmaps mo)) by (unfold AsanCeil.init_sp_ok, sp_window_lo; rewrite Htop; lia).
    rewrite <- (nonlazy_sum_count (MX mo []) eq_refl ltac:(split; [exact W1| split; [exact W2| split; [exact W3| rewrite m_vmmaps_MX; exact W4]]])).
    rewrite (same_but_mat_nonlazy mo (MX mo []) (same_but_mat_MX mo [])). unfold EAGER0. unfold asan_eager in Hnl. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma minv_fds3 : forall mo,
  m_fds mo = init_fds -> m_tid mo = Some (Z_to_bv 64 1) -> m_vm_lazy mo = [] -> m_vm_materialized mo = [] ->
  sp_window_lo <= bv_unsigned (vm_init_sp (m_vmmaps mo)) <= sp_window_hi ->
  (* a worker : minv's last conjunct, the channel reader *)
  m_channel_reader mo = true -> minv mo.
Proof.
  intros mo Hf Ht Hl Hm Hsp Hr. unfold minv. rewrite Hf, Ht, Hl, Hm. unfold init_fds. cbn [fd_lookup].
  repeat split; try reflexivity; try exact Hr; try (intros; discriminate); try lia.
  - intros k c H.
    destruct (bv_eqb (Z_to_bv 64 0) k) eqn:E0. { apply bv_eqb_eq in E0. subst k. vm_compute. reflexivity. }
    destruct (bv_eqb (Z_to_bv 64 1) k) eqn:E1. { apply bv_eqb_eq in E1. subst k. vm_compute. reflexivity. }
    destruct (bv_eqb (Z_to_bv 64 2) k) eqn:E2. { apply bv_eqb_eq in E2. subst k. vm_compute. reflexivity. }
    discriminate.
  - intros k p off H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k e H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [inversion H; exact I|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [inversion H; exact I|].
    destruct (bv_eqb (Z_to_bv 64 2) k); [inversion H; exact I|discriminate].
  - match goal with H : Some _ = Some _ |- _ => injection H as <- end. vm_compute. reflexivity.
  - match goal with H : Some _ = Some _ |- _ => injection H as <- end. vm_compute. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma space_beg0_facts : forall V, Forall (pfact_ok V) asan_pure_facts ->
  a_space_beg0 V mod 65536 = 0 /\ 0 < a_space_beg0 V /\ a_ptr_array0 V mod 4096 = 0 /\ 0 < a_ptr_array0 V.
Proof.
  intros V HP. destruct (placement_facts V HP) as (F208 & F209 & F226 & FR & _). unfold a_space_beg0, a_ptr_array0.
  pose proof (Z.div_mod (4096 * V 208%nat) 65536 ltac:(lia)) as E. rewrite FR in E.
  split; [| split; [lia| split; [rewrite Z.mul_comm; apply Z_mod_mult| lia]]].
  replace (4096 * V 208%nat - 4096 * V 209%nat + 65536) with ((4096 * V 208%nat / 65536 + 1) * 65536) by lia.
  apply Z_mod_mult.
Qed.

Theorem AI_init : forall V sp fs mo,
  amodel V sp fs mo -> Forall (pfact_ok V) asan_pure_facts ->
  AsanOK.AI [] (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) (MX mo [])
  /\ aps_so (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) = stdout_init
  /\ m_fds (MX mo []) = init_fds /\ m_fs (MX mo []) = fs /\ m_halted (MX mo []) = None.
Proof.
  intros V sp fs mo HM HP. destruct (space_beg0_facts V HP) as (S1 & S2 & S3 & S4).
  pose proof (AMI_init V sp fs mo HM HP) as HAMI. pose proof (am_halted _ _ _ _ HM) as Hh. pose proof (am_fds _ _ _ _ HM) as Hfds. pose proof (am_fs _ _ _ _ HM) as Hfs.
  split; [| split; [reflexivity| split; [rewrite m_fds_MX; exact Hfds| split; [rewrite m_fs_MX; exact Hfs| rewrite m_halted_MX; exact Hh]]]].
  unfold AsanOK.AI, aps_init. cbn [aps_m aps_resv aps_atop]. split.
  { split; [apply AINV_init; assumption|]. rewrite CH_ainit. exact HAMI. }
  split. { unfold live_pairs, ainit. cbn [a_live]. rewrite map_to_list_empty. reflexivity. }
  split; [unfold Q_CACHE; cbn; lia|]. split; [unfold Q_MAX; cbn; lia|].
  split; [| rewrite m_halted_MX; exact Hh].
  rewrite strip_MX. apply minv_fds3.
  - rewrite m_fds_strip. exact Hfds.
  - apply m_tid_strip.
  - reflexivity.
  - reflexivity.
  - change (m_vmmaps (strip mo)) with (m_vmmaps mo). rewrite (am_top _ _ _ _ HM). pose proof (am_usp _ _ _ _ HM). unfold sp_window_lo, sp_window_hi. lia.
  - (* a worker : amodel's am_rdr; strip keeps the process state *)
    change (m_channel_reader (strip mo)) with (m_channel_reader mo). exact (am_rdr _ _ _ _ HM).
Qed.

(* [comment removed for export] *)
Corollary AHAND_init : forall rsA V sp inp mo,
  amodel V sp (in_fs inp) mo -> Forall (pfact_ok V) asan_pure_facts ->
  AHAND AAllocAsan nstepA PhiA minvA rsA AAllocAsanOK inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) (MX mo []).
Proof.
  intros rsA V sp inp mo HM HP. destruct (AI_init V sp (in_fs inp) mo HM HP) as (H1 & H2 & H3 & H4 & _).
  unfold AHAND. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split.      (* [comment removed for export] *)
  { cbn [ok_cost AAllocAsanOK]. unfold aps_init. cbn [aps_m]. rewrite acost_ainit0. lia. }   (* [comment removed for export] *)
  apply tglob_trivial. intros; exact I.
Qed.

(* [comment removed for export] *)
Corollary equiv_PA_asan : forall lim, 2^31 <= lim -> forall rsP rsA V sp enP inp mo,
  valid_entry (mkImage psegs p_init_pc p_phdrs) enP inp -> valid_input_either inp ->
  amodel V sp (in_fs inp) mo -> Forall (pfact_ok V) asan_pure_facts ->
  trace_equiv (tree_traces (prog psegs rsP inp enP) (mo0 psegs lim enP inp))
              (ptraces nstepA nexit (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rsA (argv_Z (in_argv inp))) (MX mo []))
  /\ (forall tr r mo', ~ tpath nstepA (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rsA (argv_Z (in_argv inp))) (MX mo []) tr r mo').
Proof.
  intros lim Hlim rsP rsA V sp enP inp mo He Hi HM HP. apply (equiv_PA _ _ _ _ rsP rsA AAllocAsanOK lim Hlim enP inp _ _ He Hi). apply AHAND_init; assumption.
Qed.

(* [comment removed for export] *)
Corollary equiv_PA_asan_toP : forall lim, 2^31 <= lim -> forall rsP rsA V sp segsX pcX phX enX inp mo,
  valid_entry (mkImage segsX pcX phX) enX inp -> valid_input_either inp ->
  amodel V sp (in_fs inp) mo -> Forall (pfact_ok V) asan_pure_facts ->
  trace_equiv (tree_traces (prog psegs rsP inp (toP enX)) (mo0 psegs lim (toP enX) inp))
              (ptraces nstepA nexit (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rsA (argv_Z (in_argv inp))) (MX mo []))
  /\ (forall tr r mo', ~ tpath nstepA (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rsA (argv_Z (in_argv inp))) (MX mo []) tr r mo').
Proof.
  intros lim Hlim rsP rsA V sp segsX pcX phX enX inp mo He Hi HM HP.
  apply (equiv_PA_toP _ _ _ _ rsP rsA AAllocAsanOK lim Hlim segsX pcX phX enX inp _ _ He Hi). apply AHAND_init; assumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Corollary AHAND_D_init : forall D rsA V sp inp mo,
  amodel V sp (in_fs inp) mo -> Forall (pfact_ok V) asan_pure_facts ->
  AHAND_D AAllocAsan nstepA PhiA minvA rsA AAllocAsanOK D inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) (MX mo []).
Proof.
  intros D rsA V sp inp mo HM HP. destruct (AI_init V sp (in_fs inp) mo HM HP) as (H1 & H2 & H3 & H4 & _).
  unfold AHAND_D. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split.
  { cbn [ok_cost AAllocAsanOK]. unfold aps_init. cbn [aps_m]. rewrite acost_ainit0. lia. }   (* [comment removed for export] *)
  apply tglob_trivial. intros; exact I.
Qed.

(* [comment removed for export] *)
Corollary equiv_PA_asan_toP_D : forall lim, 2^31 <= lim -> forall D1 D2 rsP rsA V sp segsX pcX phX enX inp mo,
  valid_entry (mkImage segsX pcX phX) enX inp -> valid_input_either inp ->
  amodel V sp (in_fs inp) mo -> Forall (pfact_ok V) asan_pure_facts ->
  trace_equiv (tree_traces (ProgC.progD D1 psegs rsP inp (toP enX)) (mo0 psegs lim (toP enX) inp))
              (ptraces nstepA nexit (ProgAC.progA_treeD AAllocAsan D2 (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rsA (argv_Z (in_argv inp))) (MX mo []))
  /\ (forall tr r mo', ~ tpath nstepA (ProgAC.progA_treeD AAllocAsan D2 (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rsA (argv_Z (in_argv inp))) (MX mo []) tr r mo').
Proof.
  intros lim Hlim D1 D2 rsP rsA V sp segsX pcX phX enX inp mo He Hi HM HP.
  apply (equiv_PA_D _ _ _ _ rsP rsA AAllocAsanOK lim Hlim D1 D2 (toP enX) inp _ _ (toP_valid _ _ _ enX inp He) Hi). apply AHAND_D_init; assumption.
Qed.
