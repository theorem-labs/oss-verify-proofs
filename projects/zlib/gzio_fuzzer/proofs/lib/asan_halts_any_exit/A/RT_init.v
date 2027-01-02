(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the runtime invariant's reserved-list clause (the image's reservations followed by at most two vDSO intervals of at most 81920 bytes, every tracked mapping apart from them) is derived from the plan invariant, given the table's bounds on that tail. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/RT_init.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 76 of its 518 lines of code are new or changed and 58 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require BackingAlgebra.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound AsanPlanSoundSums.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_iface D_defs R_sizeclass R_cache_defs R_thread
  R_depot_defs R_fs_defs R_glue_defs R_tlsgetaddr RT_state RT_usage RT_rep HandoffKit HandoffImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_init () := KReplay.lz_vm "#$#DI99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_state7layoutA00C!swi9!sw%_okI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!sB<:mul_div_!sJ>3add!sC=divK!tf?2!sD=8positive!sKI3!voa6Shadow3SHB!t<G1!sK,4Init9Datatypes4list01I4!v1&9micromega:ZM!s1';!vF%!tt$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!wj/!z86!t:E3Op205K!uIA1!v0<8B!tz&C!xy@CZ!sT$Checker_sound!tB25Logic2eq01!w#=bool00K!sFA!sf3!t$,0!ttA=!tt0C!z1<4fin!~m=2lt!#31<mul!sC<7div_mod!tG69SatDivModCZ_div_nonneg!s,&!{eF7!xwI!vY95False!#6]=6modulo!sF<=mod_pos_boun!uVDmod!uV1!tc83and!ta>3sub!#4mA2K!x|@!#4m/2!v^D5Psatz06!sOK2!tl<3nat!sEC1!t5K4!#3I=3Pol!#3GA3!t6K5!sOK7!w<N1!#8c?3!sD@2!{|F8!sJF5!sJF3!w'>!#7N%!x>=6option!u#8!sk24!sIE!tYF!wqE!~j$3!#CCi5pg_up!#@Gg4shad!tendnI!|t@0C!sE;7nat_in!t[`2AS8AsanAcct7A_bytes!uSj;allow_prims!#7\<of_nat!tAj7PRIMWIN!#8+5;ZifyClasses;rew_iff_rev!sQB5mkrelC!#8K68!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eap!{Ob;R!w{$_defs2rb!wbkUSERWIN!xy34Znat5Nat2Z9is!#<\%!yF<>pow_po!sND3pow!#=I74Tru!#?,>:pow!#@a<!#4t17!#:V=N02!#Dr<prod00!#J,';setoid_ring<Ring_polynom!t6&!#Db+!sP/:!u1%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK6!sPL5!sPL4!sPL9!sPL3!xM<4to_NK!y/=!vY9!t20>mk_monpol_lis!#H6=opp!sC=eqb!#HS<quotrem!y6E3Mon!y^G3Pol!y\:!sN2eq!sLE:norm!yW%!#5p76eq_!#Kd5!~H-8inj_succ!#4Xmfa!#;p;3s!#OQ3!}C31!sc=fs!#:>j9!t|$uwin!swpfwinC4ELinuxProcessSemantics?!s<25State<sp_window_lo!#@[jl_sp0!tV\hi!tVmtop!ssj8grant_ok!tkmPRB!ssj4l_SB!tgnA!ssk3l_T!tfmTCX!ssmDTV!ssmF!wEoDN!ssnS!thmapart!#]e8or!#j}k4l_f0!~`ni!#M,k4A_wf!thmal!u]k7AL0_MA!|'k8maps0!#5Al>pairwise_!yX$!s|kstartup_grant!#Qbj:!#Qb$ma!#=0lAMAIN!weiiface8SEGTOP_A!#OhA7!#R;%!#Qj8!#Bx$_r!zAkl_ACEIL!#FI;;!#u'$_mon!#eq<3le!#G3<6leb_le!u#a6Layout?K_LOW_SHADOW!#A0c!s{&@K_HIGH!s|'hi!#E@+5Lists7ListDef6Forall!#_m3!#gr,1!w|83not!#PZ;:comparison!#nT=!sL/2!um_3Lib9LiaTuning9zify_done!#S35!#e$:3!v?C!#lp,!sG9!#E<Q9page_size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance ri_fx : PropExec.FPState := PropExec.fx0.

Definition kw_at (ch : acs) (e : expr) (off : Z) (w : nat) : option expr :=
  let '(b, o) := split_lit e in kw_find (kn ch) b (o + off) w.
Definition kwv (ch : acs) (e : expr) (off : Z) (w : nat) : expr :=
  match kw_at ch e off w with Some v => v | None => ELit 0 end.
Definition isSome {X} (o : option X) : bool := match o with Some _ => true | None => false end.

Definition eSB (ch : acs) : expr := kwv ch (ELit 0) i_spacebeg 8.
Definition eRIS (ch : acs) : expr := kwv ch (ELit 0) i_regioninfo 8.
Definition ePRB (ch : acs) : expr := kwv ch (ELit 0) INST 8.
Definition ePAB (ch : acs) : expr := kwv ch (ELit 0) i_sec_chunks 8.
Definition eTCX (ch : acs) : expr := kwv ch (ELit 0) g_pthread_tsd_main 8.
Definition eT (ch : acs) : expr := kwv ch (eTCX ch) 0x98 8.
Definition eTop (ch : acs) : expr := kwv ch (eT ch) off_t_stack_top 8.
Definition eFSB (ch : acs) : expr := kwv ch (ELit 0) tpA 8.
Definition eDTV (ch : acs) : expr := kwv ch (ELit 0) g_tls_dtls 8.
Definition eDNB (ch : acs) : expr := kwv ch (ELit 0) d_map1 8.
Definition eSSB (ch : acs) : expr := kwv ch (ELit 0) s_data0 8.
Definition ef0 (ch : acs) : expr := kwv ch (ELit 0) s_total 8.
Definition etid (ch : acs) : expr := kwv ch (ELit 0) 0x602370 4.
Definition eH1 (ch : acs) : expr := kwv ch (eDNB ch) 16 8.

Definition sigma_init (L : layoutA) (D : depot) : rtsA :=
  mkRtsA L (fun _ => reg0) (fun _ => []) false [] 0 [] [] [] D (fs0_init 0) (fs0_init 2) (fs0_init 1) false CREDIT0 [] [].

Section Sigma0.
Variables (A : atable) (E : env) (ch : acs) (model : Model).

Definition lay0 : layoutA :=
  mkLayoutA (bv_unsigned (vm_init_sp (m_vmmaps model))) (uE E (eTop ch)) (uE E (ePRB ch)) (uE E (eSB ch)) (uE E (ePAB ch))
    (uE E (eT ch)) (uE E (eTCX ch)) (uE E (eDTV ch)) (uE E (eFSB ch)) (uE E (eDNB ch)) (uE E (eSSB ch)) (uE E (ef0 ch))
    (uE E (etid ch)) (List.filter vpos (vm_maps (m_vmmaps model))) (APS.allowA A E ch) [].

Definition dep0 : depot := mkDepot [uE E (eH1 ch)] (uE E (ef0 ch)).

Definition sigma0 : rtsA := sigma_init lay0 dep0.

End Sigma0.

Lemma nbusy_repeat0 : forall n, nbusy (repeat 0 n) = 0%nat.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat nbusy]. rewrite IH. reflexivity. Qed.

Lemma fs_cls_wf_init : forall c, 0 <= c <= 14 -> fs_cls_wf c (fs0_init c).
Proof.
  intros c Hc. unfold fs_cls_wf, fs0_init, flags_ok. cbn [fss_flags fss_hint].
  rewrite repeat_length, nbusy_repeat0. split; [split|].
  - rewrite Z2Nat.id; [reflexivity|]. unfold NF. apply Z.pow_nonneg. lia.
  - apply Forall_forall. intros z Hz. apply repeat_spec in Hz. left. exact Hz.
  - split; [lia| cbn; lia].
Qed.

Lemma ClassSize_pos0 : forall c, 1 <= c <= 31 -> 0 < ClassSize c.
Proof.
  intros c Hc. unfold ClassSize. destruct (c =? 31); [lia|]. destruct (c <=? 16) eqn:H16; [lia|].
  assert (T : 512 <= Z.shiftl 512 ((c - 16) / 2)).
  { rewrite Z.shiftl_mul_pow2 by (apply Z.div_pos; lia). pose proof (Z.pow_pos_nonneg 2 ((c - 16) / 2) ltac:(lia) ltac:(apply Z.div_pos; lia)). nia. }
  assert (0 <= c mod 2) by (apply Z.mod_pos_bound; lia). assert (0 <= Z.shiftl 512 ((c - 16) / 2) / 2) by (apply Z.div_pos; lia). nia.
Qed.

Lemma reg_wf_0 : forall c, 1 <= c <= 31 -> reg_wf c reg0.
Proof.
  intros c Hc. pose proof (ClassSize_pos0 c Hc) as Hcs. unfold reg_wf, reg0, kUserCap, kUMap, kFaCap.
  cbn [r_muser r_mfa r_st r_fl length]. repeat split; try lia; constructor.
Qed.

Lemma sum_cls_0 : forall k, sum_cls (fun _ => 0 + 0) k = 0.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [sum_cls]. rewrite IH. reflexivity. Qed.

Lemma rt_wf_init : forall L D, layout_ok L -> depot_ok D (l_DNB L) (l_SSB L) (l_ACEIL L) ->
  d_n D + 2 < 2 ^ 16 -> d_tot D + 255 < 2 ^ 20 -> dep_inv D -> rt_wf (sigma_init L D).
Proof.
  intros L D HL HD H1 H2 H3. unfold rt_wf. split; [exact HL|]. split.
  { unfold regs_wf. cbn [pr ca ca_init sigma_init]. split; [exact reg_wf_0|]. split; [intros; reflexivity|].
    split; [|split; [intros _ c; reflexivity | split; [intros c i Hc Hi; cbn [r_st reg0] in Hi; destruct i; discriminate Hi | intros _ c; reflexivity]]].
    intros c Hc. cbn [length app]. split; [unfold MaxCount; lia|]. split; constructor. }
  split.
  { unfold live_wf. cbn [live pr sec sigma_init]. split; [cbn; unfold LIVE_MAX; lia|]. split; [constructor|].
    split; [intros p n []|]. split; [intros c i n _ Hn; destruct i; discriminate|]. intros s []. }
  split.
  { unfold sec_wf. cbn [sec sec_nres sigma_init length]. split; [unfold SEC_MAX; lia|]. split; [left; reflexivity|].
    split; [intros H; exfalso; apply H; reflexivity|]. split; [constructor|].
    split; [intros k1 k2 s1 s2 Hk; destruct k1; discriminate| constructor]. }
  split.
  { unfold quar_wf, qbytes, qsum. cbn [ql qg sigma_init fold_right length app map]. unfold QMAX_L, QMAX_G.
    split; [lia|]. split; [lia|]. split; [constructor|]. split; [constructor|]. split; [constructor|].
    unfold qents. cbn [ql qg sigma_init app flat_map map]. split; [constructor|]. split; [constructor|].
    intros c i Hc Hi. cbn [pr sigma_init r_st reg0] in Hi. destruct i; discriminate Hi. }
  split.
  { unfold fs_wf. cbn [fs0 fs2 fs4 frames sigma_init]. split; [apply fs_cls_wf_init; lia|]. split; [apply fs_cls_wf_init; lia|].
    split; [apply fs_cls_wf_init; lia|]. split; [constructor|]. split; [constructor|]. split; [cbn; lia|].
    split; intros k Hk; destruct Hk as [ -> | [ -> | -> ] ]; unfold sigma_init;
      cbn [fs_of fs0 fs2 fs4 fss_flags fss_hint fs0_init frames List.filter length credit];
      first [rewrite nbusy_repeat0; reflexivity | lia]. }
  split.
  { (* this tree's budget_wf: 0 <= credit /\ A_wf aw /\ pot_ok /\ fa_ok; sigma_init's potential is a closed number *)
    unfold budget_wf. cbn [credit aw sigma_init]. unfold CREDIT0. split; [lia|]. split; [constructor|]. split.
    - unfold pot_ok. apply Z.leb_le. vm_compute. reflexivity.
    - unfold fa_ok. intros c _. apply Z.leb_le. vm_compute. reflexivity. }
  split; [exact HD|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [intros c i n Hc Hi; cbn [pr sigma_init r_st reg0] in Hi; destruct i; discriminate Hi | intros s Hs; destruct Hs].
Qed.

Definition grant_facts (e : expr) (n : Z) : list kentry :=
  [ KRange e 1 (2 ^ 47 - n); KAlign e 4096;
    KDisj (SA e 0) (ELit n) (SA e_band 0) (ELit BANDLEN);
    KDisj (SA e 0) (ELit n) (SA (ELit 0) K_LOW_SHADOW_lo) (ELit (K_HIGH_SHADOW_hi - K_LOW_SHADOW_lo));
    KDisj (SA e 0) (ELit n) (SA (ELit 0) 0x10000) (ELit (SEGTOP_A - 0x10000)) ].

Definition kapart (e1 : expr) (n1 : Z) (e2 : expr) (n2 : Z) : kentry := KDisj (SA e1 0) (ELit n1) (SA e2 0) (ELit n2).

Definition grant_exprs (ch : acs) : list (expr * Z) :=
  [ (ePRB ch, 0x2000011000); (ePAB ch, 0x800000); (eT ch, 4096); (eTCX ch, 0x10000); (eDTV ch, 4096); (eFSB ch, 0xb09000);
    (eDNB ch, 0x100000); (eSSB ch, 0x800000) ].
Fixpoint pairs_of {X : Type} (l : list X) : list (X * X) :=
  match l with [] => [] | x :: r => map (fun y => (x, y)) r ++ pairs_of r end.
Definition apart_facts (ch : acs) : list kentry :=
  map (fun pq => kapart (fst (fst pq)) (snd (fst pq)) (fst (snd pq)) (snd (snd pq))) (pairs_of (grant_exprs ch)).

Lemma nth_error_map_inv : forall {X Y : Type} (f : X -> Y) l i y, nth_error (map f l) i = Some y -> exists x, nth_error l i = Some x /\ y = f x.
Proof. intros X Y f l i y H. rewrite nth_error_map in H. destruct (nth_error l i) as [x|]; [injection H as <-; exists x; split; reflexivity | discriminate]. Qed.

Lemma pairs_of_In : forall {X : Type} (l : list X) i j x y, (i < j)%nat -> nth_error l i = Some x -> nth_error l j = Some y ->
  In (x, y) (pairs_of l).
Proof.
  intros X l. induction l as [|a r IH]; intros i j x y Hij Hi Hj; [destruct i; discriminate|].
  cbn [pairs_of]. apply in_or_app. destruct i as [|i].
  - cbn in Hi. injection Hi as <-. destruct j as [|j]; [lia|]. cbn in Hj. left. apply in_map_iff. exists y. split; [reflexivity|].
    exact (nth_error_In _ _ Hj).
  - destruct j as [|j]; [lia|]. right. exact (IH i j x y ltac:(lia) Hi Hj).
Qed.

Definition lay_facts (ch : acs) : list kentry :=
  [ KAlign e_sp0 16;
    KAlign (eTop ch) 4096; KRange (esub (eTop ch) (eaddz e_sp0 (-0xa0))) 0 4095;
    KRange (esub (eSB ch) (eaddz (ePRB ch) 0)) 0 0x10000;
    KRange (ef0 ch) 2 3; KRange (etid ch) 1 (2 ^ 31 - 1) ]
  ++ grant_facts (ePRB ch) 0x2000011000 ++ grant_facts (ePAB ch) 0x800000 ++ grant_facts (eT ch) 4096
  ++ grant_facts (eTCX ch) 0x10000 ++ grant_facts (eDTV ch) 4096 ++ grant_facts (eFSB ch) 0xb09000
  ++ grant_facts (eDNB ch) 0x100000 ++ grant_facts (eSSB ch) 0x800000
  ++ [ kapart (ePRB ch) 0x2000011000 (ePAB ch) 0x800000; kapart (ePRB ch) 0x2000011000 (eT ch) 4096;
       kapart (ePRB ch) 0x2000011000 (eTCX ch) 0x10000; kapart (ePRB ch) 0x2000011000 (eFSB ch) 0xb09000;
       kapart (ePRB ch) 0x2000011000 (eDNB ch) 0x100000; kapart (ePRB ch) 0x2000011000 (eSSB ch) 0x800000;
       kapart (eT ch) 4096 (eTCX ch) 0x10000; kapart (eT ch) 4096 (eFSB ch) 0xb09000;
       kapart (eTCX ch) 0x10000 (eFSB ch) 0xb09000; kapart (ePAB ch) 0x800000 (eFSB ch) 0xb09000;
       kapart (eDNB ch) 0x100000 (eSSB ch) 0x800000 ]
  ++ apart_facts ch.

Definition lay_lookups (ch : acs) : list (option expr) :=
  [ kw_at ch (ELit 0) i_spacebeg 8; kw_at ch (ELit 0) i_regioninfo 8; kw_at ch (ELit 0) INST 8; kw_at ch (ELit 0) i_sec_chunks 8;
    kw_at ch (ELit 0) g_pthread_tsd_main 8; kw_at ch (eTCX ch) 0x98 8; kw_at ch (eT ch) off_t_stack_top 8;
    kw_at ch (ELit 0) tpA 8; kw_at ch (ELit 0) g_tls_dtls 8; kw_at ch (ELit 0) d_map1 8; kw_at ch (ELit 0) s_data0 8;
    kw_at ch (ELit 0) s_total 8; kw_at ch (ELit 0) 0x602370 4; kw_at ch (eDNB ch) 16 8 ].

Definition sb_resid (ch : acs) : kentry :=
  KRange (eadd (esub (eSB ch) (eaddz (ePRB ch) 0x10000)) (mkAlu ALU_AND (ePRB ch) (ELit 0xffff))) 0 0.

Definition maps0_exprs (ch : acs) : list (expr * Z) := grant_exprs ch ++ map (fun g => (ELit (fst g), snd g)) shadow_res.
Definition amap_is (e : expr) (n : Z) (m : amap) : bool :=
  (negb (is_fog m) && expr_eqb (am_base m) e && expr_eqb (am_len m) (ELit n))%bool.

Definition am_lit_pos (m : amap) : bool := match am_len m with ELit n => (Z.ltb 0 n && Z.ltb n (2 ^ 64))%bool | _ => false end.
Definition hs_fog1_ok (ch : acs) : bool :=
  (forallb (fun m => is_fog m || am_lit_pos m) (a_maps ch) && Nat.leb (length (List.filter is_fog (a_maps ch))) 1)%bool.
Definition hs_maps0_ok (ch : acs) : bool :=
  (forallb (fun g => existsb (amap_is (fst g) (snd g)) (a_maps ch)) (maps0_exprs ch)
   && Nat.leb (length (a_maps ch)) 64 && Z.leb (a_totsz ch) (2 ^ 45) && hs_fog1_ok ch)%bool.

Definition amap_rwlazy (b l : Z) (mp : amap) : bool :=
  (expr_eqb (am_base mp) (ELit b) && expr_eqb (am_len mp) (ELit l) && mkind_eqb (am_kind mp) KRWLAZY)%bool.
Definition hs_shlazy_ok (ch : acs) : bool :=
  (existsb (amap_rwlazy K_LOW_SHADOW_lo (K_LOW_SHADOW_hi - K_LOW_SHADOW_lo)) (a_maps ch)
   && existsb (amap_rwlazy K_HIGH_SHADOW_lo (K_HIGH_SHADOW_hi - K_HIGH_SHADOW_lo)) (a_maps ch))%bool.

Definition hs_lay_ok (ch : acs) : bool :=
  (forallb isSome (lay_lookups ch) && forallb (fact_ok (kn ch)) (lay_facts ch) && existsb (kentry_eqb (sb_resid ch)) (kn ch)
   && expr_eqb (eRIS ch) (eaddz (eSB ch) (2 ^ 37))
   && Z.leb (a_eager ch) E0_MAX && Z.leb (a_abytes ch) AL0_MAX && hs_maps0_ok ch && hs_shlazy_ok ch)%bool.

Lemma A_bytes_allow_main : forall L, layout_ok L -> A_bytes (allow_main L) <= AMAIN_MAX.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_init ()) [] "#&Bwp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001Af0O1g002RS10Q10g0030S11f1f0O2S12g003Lg0040S13Q13g004MS14f1g004jS15g005HS16Q!s%$g005mS17O1O1S18O1S19O1S1:O2g006RS1;O2Q!s\$7[S1<Q!s%B!so&=O1S1>O1S1?O1!s$/S1@O1S1AO2S1BQ15Q!tW'!s%7!tX$CO1S1D!sl3EO1S1Fg008@S1Gg008`S1H!v:$9LS1IQ!s3'lS1JQ1!vT%:JS1K!s3+hS1Lg00;LS1M!s;'<7S1Ng00<VS1OQ1Og00=6S1Pg00=VS1Q!w9%>AS1R!s1&dS1SO2S1Tg00?BS1UQ!sA$Q1FO2S1VO4g00?iS1WO7g00@IQ!t;&Q1PO2S1Xg00@kf0f2g00A]S1Yg00B7S1Zg00BWS1[O2S1\g00C7S1]Q!s>$CQf0f2O2Q1[O3dg00D=!tA$Sf1O3O4S1^i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00D\S1_Q1S!u/$f0i237__arith!sI$3S1`O3Q11g00E8S1aQ1FQ14Q1B!sW$O2Q1B!yI$EUS1bQ13Q14f3Q1:O2Q1;O2S1cQ!wv$F6S1df2!s@&1Q1S!u@%1!tJ$:O2S1e!s4'4f4!s9&fO2pB1000!s+%Q1d!t1$cQ!y`%g!tS$!s]'g!s1,!wK$h!sv+!s[$!ti$5!t#&i!tl&j!sp$!uB&!t91G!yb$Q!yj&Q!ye&Q!y`,FgS1k!xF,NQ!yQ$Q1PQ1L!s=9Q!wu$Vg00GKS1lQ1TO4Q1WO7O6Q1XQ1^!w~%!wr%!wi%Q1]!ym%Q1SO3g00H2S1m!tr%f!sP%3i246__sat!s6%4i25!s6%!sj%5O3!sl'c!u}$!x3+c!uo&g00HOS1n!s8,!t9%oS1o!sX$f!vM&p!x;%IVS1qQ!s4$!w:,pO2Q!w:,n!w7&6!w7&r!sh$!w/8d!x]&!y,&4O2Q!xz,r!sT56!sT/6O2S1s!sW-4f8!tA&t!yS94f7!sG&u!uL&v!u>0vO2S1wQ!yU34f9!s]&x!s]&y!uD9!sT$v!z`&z!t%0z!vA0!s~%y!z@=`!x,%i26!x=%2!s6$6i27!s6%3!s6$7i28!s6%4!s6$8i29!s6%5!s6$9!x:$JGS1{!wc-!x&%S1|O2Q1_Q1|!~-+b!|3$Q1qQ1j!u40j!xO3v!x=:5!wg/5!x=0u!sT5!wT'}!sW&7O2S1~!sZ-x!sZ1S2!w++t!wP%21!tv/21O2S2!w/54f:!t8%23!s]&4!x/=21!x/%25!t%05!x/524!sP&6!#3LUQ!#3GW!#9_$!uA$7Q!#3MP:Q1SO3Q!#3H2S28!yr%!yh%!y^%!yT%i2:!yd%!sB%:!#3S&f5!#3R&:Q1iO2Q1n!xg&O2O3Q1o!}^$Q1q!}f+!}\/n!}\&!vM3q!yl'Q!}90nQ!||:}Q!x|$!}R&!yX&9O2S29!~r0;!vN&:!x\5!xu&!xQ'4O2S2;!yT6<!si&<!yT&=!yT:!xw&!sv'6!yI6=!#9lZ!y/BTQ1UQ27!x|&!xz=!#>/$:O2!xn,>!xh5!x^%i2;!xn%!sB%;i2<!s6%!sL%<O3Q!#3_,!#8>&2?O!t6$2?!xU&Q1b!y#+!~P&2@Q!~F0n!x4&!~M3AQ1qQ!~B'!~70nQ!}z;!yu&!y#&8O2S2B!t9,23!sW5!~{'C!sZ&!s3$D!sZ-<!tf3E!#32&:!y$&F!xg0FO2S2G!y_6=!t8&H!s]&I!#45=F!#3c%J!t%0J!yj6I!sP&K!st7!xA&!xG0!x=%!x3%i2=!xC%!sB%=!~C+6!~C-rO2Q2?!~<'7Q1:Q2@Q!we$!#;b&2LQ!}/0n!}/&!vY3M!xA$!}/&!||0nQ!|g92CQ!w7$!}=&!wk&<O2S2N!~H0>!tX&O!}P6I!vd0IO2S2P!wg6!zr%S2Q!wg&R!~H;K!sv0K!w\6R!~H<!}$&!wS6!wI%i2>7!#CK$!}Z%>i2?!s7&!}~%?!}02!|d'S!}0&S!}0,g00JbS2Tf8!#5r$U!}?&!|3&!|%/1n!{p&!#7@3!|0+VQ!{~/1n!wY&!xR3W!xR$!{z&!{o0nQ!{Z;!yE&!xL&!wC$X!}9-H!sW5!|['Y!sZ&=O!#?U,2Q!tc3Z!|g'O!xJ&[!x10[O!#>v6@!t2&\!sZ&]!}g>[!}=&^!s~0^!y16]!sP&_!}g>!y-6!x{%!xp%i2@!y%&!#DI$@!#I`'2U!}o-4!s5$!x{&n!s3,!~#$Q2Tf9!#5D$`!~1$LQ!}U$!wQ'!wG/1n!w6&!y34!}l'!ug'=O!#7N1[!|R;Tf<f=O2S2a!xi-Q2a!x6/14Q2Tf>f?O2!tM72YQ!xG$!}o&!xx&?!sh1fA!x4&b!tS6]!u30]!xt8B!sf&c!xt&d!uH;_!ss0_!xi6d!#>><qQ2TfAfBO2S2e!v00e!uF0nQ2TfCfD!v0:>!yOA!yD%i2A!yU&!#Jh$Ai2B!s7&!#Ji$Bi2C!s7&!#Jj$C!#3z0Q!yI$O2S2fO!#3{$f!y~'2VQ!~`$!#7V&!#7L/n!#7L%!us6!#7I%!#7>/nQ!#7%<Tf=f>O2S2g!vK0g!yU5?f@!vK91d!t]&!yO&>!sb/2\!sT5@!sT/@!sT0c!~t9b!yJ&h!y10h!y~8C!t+&!sW$i!#3q=h!#3G%!#Nd/2j!s{52i!z-BBfCO2S2k!va0kO!z-4DfEO2S2l!xc&mO2S2n!sv/p-!s%,Q1!s%Eg00K?S2oQ1Hg00K_S2pg00LKS2q!sD%M4S2r!s1&]S2sQ!s%=g00N<S2tO1O1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O2Q!t;$Q!t6$Q2|!s73{!s7'g00N[S2~!s1%OD!s-&e!#d+$2S3!sY+zO2S31O3!so1yO2S3!t'2xO2S33!t-+PCS34!s1&lQ!#OL&35!sU'wO2S36!t#+!sR$Q!sE,vO2S37!sE<uO2S38O3!s?4tO2S39O3!s$5g00QUS3!y,$!#Ka$O3Q!#e=+RAS3;!sr$!s+,g00R_S3<Q10f8O2f4Q!s2%<O2S3=O4f2!sT'!s=$!uW$>f6!#LY&O4O4f1!sw/!sO&9O2f5!sL,f3!sD0;O2S3?f7!sm/O4!#`<,S=S3@!#MS6g00SaS3A!sB:TES3B!sB7f>O6!#NN?g00TiS3C!x6$!#iP$!#jH'3DO1S3EO2S3F!#Ns/O7g00ULS3GQ1OO1Q!u&9!tFCUnS3H!v;$!tL%<!tL$!tI&IO2S3J!sA'8O2S3KO3Q1lg00VQS3L!sj%W4S3M!y5$7!sm-!{Q&NO3Q3FO3!#Py&!t}B!v|9!#R+Bg00WWS3O!tM,3IO1S3PO2S3Q!tI+!wd9?O6!tfE!tO@3JQ1lQ!v,$Q!v$23DO2S3RO3Q3Q!u{c!u6:@!ytB!v3'6!v3&SO2S3!#UW0!uvcK!uv<19O2S3UO3Q3T!uvzA!uvJ<Q18O1S3VO2S3WQ1UQ1V!uvj!up%U!t8'=O2S3X!|8$!v401V!wR,!|-'YO3Q3W!v9L!tVA!t427O2S3ZO3Q3O!tV'!s+%RQ!tm%!#aV$AO2!tNjK!t8$J!sr3!s[AH!u1,3ZQ1VO3!s4'Y!s4$!u60N!u''5!x?$@!#4W$[O2S3\!u;+O8!s$5!#]z:i2D4__x1pB012Di2E4__x2!s4$Ei2F4__x3!s4$Fi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x6!s4$Ii2J4__x7!s4$Ji2K4__x8!s4$Ki2L4__x9!s4$Li2M5__x10!s5$Mi2N!s5$!t\%Ni2O!s5$!t]%Oi2P4__p!sC%Pi2Q4__p!sB%Qi2R4__p!ty%Ri2S4__p!ty%S!#BJRQ1{f<Q1_!#Z1'!#P9&Tf5!#q'$!#P?%f3O2f<!#P,${Q2N!#M`$]Q10f7!sK,8O2f=!sK&fBQ1_!#P%'!sR&8!sR,<O2f>!sR'EQ1_f>!#Ec%!#hf&3f>!#Ti$!#tM%f8O2S3]f!#\]%1Q3]!sB$3!#Ie$!{D%2Q11!#PL$Q11Q2TQ1af:!#G3%af;!t1+3f<Q3[!#Fz2!s+V12D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf0!#H:+!#J$$E!#D,%^!#J'$3!#Pg$S3`!#Hs'1n!sK+aO!#fW$nfD!s8&b!#N8%nQ2mQ3bQ3aQ3`Q!st$Q14!sM+cfDfEQ14Q!#IN%Q14Q!t9&!#K[&3Q3!#RT$!#Jf+f:f;f<f=f>f?f@fAfBfCOJ!}3$3!#Q+@!#Py$!#Pn$!#Pc$i2T!#Pt%!#mz$Ti2U2H!#h>$Ui2V2H!s>%Vi2W2H!#Q@$Wi2X2H!#Q]$Xi2Y2H!tE%Yi2Z2H!#X]$Zi2[2H!~p%[i2\2H!#3&$\i2]1H!s1$]!yP%g00X>S3dg00YKS3ef1O1O1g00ZUS3fQ3ef2O1O1!z_&4Q2Tf1!$$N$:O2!yr&S3gei2^3Hxy!}W$^i2_1!s1%_i2`1x!s1$`!}C'2Q3g!yo-_!s+$`!#BY$[bS3hg00\AQ3h!$&[$\bS3ig00^2S3jf2f0O2O1Q1ag00_ES3k!$2?%_eS3lO2S3mO2S3ni2a1k!tF$ag00a4S3o!yP'aQ3kQ2tO1Q!sW%p!yk,aQ1S!s<&qO2g00a_S3r!u/'1Q10f0!uC'1!s=%g00bDQ12O!#4u$_!sE%S3s!sw$SQ1Y!sN$SO2S3tQ3pQ3qg00bbS3u!#4X6a!t20!s19a!sS'Y!tN%cHS3v!t\+ckS3wQ1a!$58$O4O2i2b1m!sc$bi2c1n!s1$cS3x!v#+1Sg00dOS3y!w=$!t\'3kQ3k!tT:3h!uQ&!wH%O2!uo'zQ2t!ve$tO<Q3lQ3l!sO'!vv${OBO<!t-$!#rO1!#L<$1O2S3|!#rTK3O!#>c&TQ3Z!#>4+!#;c9!tr$D!sV$!x_,!vE$2!zD$Df!tu$!sT%!ss$1Q3iQ3jf1Q2t!z7$3pO2eQ3hQ3ng00e4S3}f3!vg$s!|J%S3~O2S40Q10f5f0Q13f0g00fAS41O2S42!v,'}f4!s^&!|q&S43!#8f&f0Q43O3S44eQ44g00gPS45f3O1!u0&3kf3O1!zb$h5S46!$8h&!#LX$47!s6&3SO1S48O1S49O2S4:!#uY%47O2S4;!ss&49!#6A%Sg00h]S4<Q47!s<$S4=!#920S4>!s['!si$?g00i:S4@g00iVS4A!s`%f1O3pB0000i2d2Ha!w?$dS4BQ4?Q4@!si'!t'/!sF$CQ46Q!u4&?O1S4DO2S4EQ!ty,D!ty'Q!tt&!sH$F!tt3G!t7&!t_&D!t_,!tY'H!tY1F!tY3I!zc8!zYJ3Z!#Cj,ZQ!#Ph&j:S4J!s~$RQ10!va&Kg00j]S4L!ui$O3Q!sI%4KQ4LQ48O1!#W9%!{AM!z4&Q13Q4F!w+$S4M!{K/f7!{J'!s+$!#9O$!$%9/i2e4cstr!s4$ei2f6heq_r!tA%f!t2%42O2e!#@3$2TQ3dQ3eQ4!{2$Q!#91$0!#911Q42f0!#920f6Q13f1!$@gB!s%_=O1S4NO1S4O!$AI-!s$OS4PO2S4Q!tz%!z7%15Q1DO1S4RO2S4SO2S4T!~9,5!~9&3!sg$2S4U!~9+1Q4UO3S4VeQ4VQ45f4!~4/4!vP$!{l%!t%%W!{d-R!{d,S!{Y3X!{Y1R!{Y5Y!{Y1S!{Y3Z!#h#$Q13f5Q!#4\$[f5O2S4\!#dO-4\O!#h22Q13f7!sY$f7O!#h:8!|[^!|U'!|D&PO2!#MZ/Z!|@01D!|@&!#8YN3f!s~%!s0&S!|;>!$2H4e!{{%!{p3TO!{p+Q4Q!xv%!{q-TQ4Q!{r1Q1Gg00k;S4]g00k[S4^!v1%!s-&O2S4_O1S4`Q1IQ!s1%aQ2oQ10f3!v|$0!#c+'!#AK$lES4bg00m4S4cf0f1g00mcS4d!#4=$nMS4e!s1%o7!v%$7O2S4fQ!s<+aS4g!s1$10KS4h!#4c+ig0115S4jQ4!w6$Q!sN$Q4iQ4jQ49!wI%S4kO3Q4fO3S4lQ4kg011SS4mQ1\Q!$Hi%11o!tG$S!|^$7O1!#Lw%2Tg012`S4ng013=S4og013ZS4pf1O:S4q!uy$]Q4]!tm%4;O2g014c!vH&O1S4rg015KS4s!th$og0161S4t!t>:Q4nQ4oQ4pQ4cf0Q4lO<Q!sSLkO<O4i2g3lm!$JO$g!$K1$O7i2h7fv_lis!$JY$hi2i8hyp!s8,i!#QE'Q13f2Q4MO2f2O!s/$3e!sC31!sC-S4ueQ4uQ4`Q!xw+4!xw5Q4b!tu$f1Q!xh$!xM%Q4f!w{1R!w{%!sD-!x^%!|}$O3S4v!sV0!#WX$4N!#5v$wO1O3S4xQ!xL-Q4qQ4rQ!wF'!vlMv!wAOxO<O4!w:1!w/%!v{63!~9$!s0&P!}&$!#?+%wO2S4yO3S4zeQ4zg016^S4{!sa,4!#5g%|!#V0$0!~J1[!~J,f5!~I/f0!~@,S4}O2i2j1zpB012jf3Q4Mf1O6!sr1|!sr-4!#3=/4M!#Qp$4~!#38&!tp/5!uS$S50!s3&PO2S51!t{513f6!#59$!#4N+!s:%PO!#OS&4}!#IG%!ts$y!ts450!sc-51!tt1y!tt%5!#5-+!#Lr$3!#<$+4OO1S53O2S54!#<>,<!$Wi$55O1S56O2S57O2S58!#<&&Q4~Q58O3!sx&!s_,6Q1<Q3DO1S5!sg$:O1S5;O2S5<!sb+52Q5<O3!vR&4~!v669!xS$!wF-9!uP+f0!x2%5=!v8-58!v8413f8!sl38!v>,58!sm&>!x++5!wh7:!wh6:!wh/!tV1<!tV79!sj69!sj/13Q5!#[g$S5?!wn/!tw%!vZ%!#Bw'EO1O1S5@O1S5AO2S5B!vy+3lQ5B!w]+3}f?!#A5%=!t8%S5C!sR'f;Q5CO3S5DeQ5DQ!#TE%3!u/0<!v_3<!u#,!sN2!uW4<!uW/!#Nz$@f>!s8$2O2S5E!#UW&sf>!uG%F!#QP$5GO2Q11Q!sH%13Q3kf>O1!#4-&O2S5H!sP&IO2Q!#Um<3sQ5E!sm$!v+$5EO2Q5GQ5IQ!#UI^3xQ5FQ5HQ!#TRNz!u]&!s^,!sa+2s!sa+!{D%!u^+!sc%g017:f>!u|+!#UB&>!vg$<!#U2'!#U#%45!sM%!#FE&!sM$Q1d!#4b&!s@&4MO!#Di,4~!#DS14WQ4XQ4YQ4Z!#G%%56O2!#F~+!s4$!#F~$57!sb3!#F{,56!#F{2!#Fx/!sb0!sC$6!#8S&!#H:,w!t:+4y!t:>4w!t:@4yO2S5J!t=1:Q4>Q4BQ!#RN'53!u]03!u],4!u]?3!u]A4!u]3EQ4GQ4HQ4I!tF';!tF0;!tF,<!tF?;!tFA<!tF21d!#8c&Q5J!xm,5!#JB6!s%42oQ1HQ2p!$+m&~!zG$0Q!$+<-7!s/'8!$,;0sQ2t!~g%9O3O3S5K!#q5$!$'\7!$&X54O2f2!s2&6O2!$&~-!s:$5O2f3!s2&7O2!$&W-!#swXX!#va,!s+-!#Uh/O!#U{355!#H>%5L!s>1:O1O3S5M!#ur'5!#url!#u=$NQ3KO3S5N!#NN+5MQ!#tj,!t3gZQ3YO3S5O!t3-L!t3mJ!#a}+!#y@%!#x?P!t_%!th+NQ3J!#x4'M!sH,3R!#x:,7O1!#Q|$X!#x43!#Qh@!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!#\P$!s%5!$QN%!#=@$1Q2Tf3f4O2Q!#>:$!s7$2f3O2Q5>!s7$f7Q1a!$Lh$!#7g%3Q2Tf4!$bx$!s2$6f7O2S5Pf8!sJ%a!#?J$!uX+f:!#t'A!#s_If0Q3lQ3kfPO!#eh&RfP!#eg$!#>8&N!#>8'!#>`+N!#>`1fN!sF4!#?P%fCfDfEfOO;!#UB,!$Zt5!s+$!$DMA!s+$!#rG/!s+$Ti2k!#rM%!t#%ki2l!s7&!t2%l!s+$e!#L>%fi2m2PW!s2$mi2n2W!#r<$ni2o2W!y+%oi2p2D!s>%pi2q2D!s>%q!sP%!sJ'r2E!sJ%ri2s2E!sJ%s!sJ1t2!#`m%tQ!#Bq3Q40!vH+S5Q!#W|&0!s6%R!#By3!sV$!w@&S5S!sV%g017^f3Q3~!s?'T!#C&'3f!#Tc$5U!y_'3~!#BL%VO2e!t`+g018kS5W!{:%g019HS5X!{H&5RQ5QO4S5YO3g019hS5Z!sA'YO3!tt+!se'Q!s`,TQ5SO4S5[O3Q!s[,[!s[$!tb&!tW1Q!tR-:E!uL&S5\!sf0\!tC6g01;V!sV+]!sV0]!t>8!v@&!#mx&2O1!sB%i2u2I!~W%u!s+$af0O!$%Z$ai2v2SB!s2$vQ10!#vL$!#o2&!#vB%3m!#]{%a!s+$vQ1{!$Kj$g01<gS5^g01=bS5_!#n%$Q11Q!s2%g01>oS5`!wq%{!$$Y&n!sE&!~]$CO1S5aO2!$jU%!t$&!v#$!sK,!#ez&4!#M8$!y&$bO2S5cg01?jS5d!tI'_Q!s2%Q13Q5!$vj'!tL2!sH&F!tD,g01A7S5ef3g01BGS5f!tJ4!s%?<!s2:!s%'5!$0~$5g!u5,h!s1'!s$?S5i!v3&!u2&g01CTS5j!tl$!#R5$5aO2S5k!v`4!u9&!sR%!w\&j!v9+!sC&k!v=,!us&D`S5l!us4!t}'S5mO1S5n!t7%!sY&EmS5o!vq'!s?/G8S5p!sr'5gO1S5q!sG0HES5r!s`7IRS5s!wIY!wF13PO1!s$KS5t!tS0J_S5u!u5+hO1S5v!sG0KlS5w!vg%n!y]'M9S5x!v~+iQ!vk&5nO4!s`$!sB0!vT+!sB6!vW%5q!sB7!v9%5t!sB7!u$%5v!sB7w!tZ4!tP'!t>7!sB,!t>5!sT'!sB7!uh'!sB2g01NFS5y!{3%g01N`S5z!sH$47O!$_>&!s8&!#[+%!#zE$5{!#5v$!{A'!#>u%g01OlS5|f!~Z,!s2$Q4!$4E%{g01Q9S5}g01RFS5~!sP$1!sl&3iQ!s8'g01SSS60!{p&x!vd,!vR2g01TbS61f!#54$V2S62g01WHS63!sq%!|_%!s$W!tb%g01X^S64!#`a$g01Z0S65O2f!uv%1Q5^Q5_f5!#6h,5O1Q!#6c,!sI'6!sI-6!sI&Q!#7+17O1Q!#6|;!sC$bO2S66Q5df7!#6`,!#e?%66!#6`;7!#6`1Q5ef7Q5f!s|%!#5,1Q5j!s>%!#4u7!s@$j!tN'!s2'!#4u%!s]'O!#4u+7Q5l!s>%n!tI/o!tb'!s:-p!sN%q!s:/r!sN6s!sN%t!s:/u!s:%v!s:/w!tF1x!ug,!tb-4!sB5!tj+!sB6!tr+!sB6!tf+!sB6!tn+!sB6w!tZ4!tP'!t>7!sB,!t>5!sT'!sB7!uh'!sB4y!~K,7!~]4!sP$!~P9Q5|f!zE,!s2$!~K,Q5}Q5~!sF$!~A1!s8%!~<1!v9%!v#361!s5$62Q63!s]%O2!s$[!tN&64!#fU$Q65!#LO&!$?n$!}[%8!}[-9O!}[9:O!}[>!sC$!}[$7Q5df:!}[-:!}[&7!}[<:!}[6:Q5f!s|%!}[6!s>$!}[8!s@$j!tN'!s2'!}[&!s]'O!}[,:Q5l!s>%n!tI/o!tb'!s:-p!sN%q!s:/r!sN6s!sN%t!s:/u!s:%v!s:/w!tF1x!ug,!tb-4!sB5!tj+!sB6!tr+!sB6!tf+!sB6!tn+!sB6w!tZ4!tP'!t>7!sB,!t>5!sT'!sB7!uh'!sB4!}[-:!}[4!sP$!}[=!zE,!s2$!}[4:!}[4:!}[6!v9%!v#361!s5$!}[%:!}[af8Q5jf;O1Q!$ip?!s%F}O1!s$KS68!~}+3j!tO'68O2S69O1!#n7%68O1S6:!#R;$6;O2f:Q5qg01[AS6<g01\QS6=!sm0<!sm&O1S6>Q6;!t4%6>Q1aQ4D!sp&?O2S6@!#nV@6>!s\$YQ10Q6>O2Q6;!#n>14DO1S6A!sz&B!#nqb6:Q6A!#nqQ68Q4D!#x0&DO2!#n%/S6CO<f0O4Q6@!%7Za!#d?$qO2Q3O!#`$,6!s%L!#Ka03E!y8E!s$%S6DO2O!$3e@Q1!~6$6D!%8y+!s+$\!s?'<!$<&46<!t+%E!#}-&q!s6%FO!$3>,6<!uj$S6G!#}<$6H!#xO$6IO2f;Q5sf=!#8,%!s0%5tO2S6JQ!zQ2=!zQ-K!zQ,KQ!zF%L!zFBKQ6K!zF'K!zF%6BQ!xJ$1O4Q6LQ1dQ!tq+M!sk$SQ6GO!#sD,6!%-S1S6N!t>$!$BQh!y5&t!#jN-!$AqM!s_$!$8Q'Q5sf@O1!$8V&i2w!#a,$3!#_{$w!xI%!x=3JO!$&B,!#|:&1!x;0J!s?'!$8W0!$2/,Q5sf?O1!$24@h!ub'S6O!$2B26O!$7&&6P!$1Tf6O!$1TM6P!$1TG5tQ2T!zs&>!zs&!s2&O2O3S6QeQ6Qg01]8Q!$/V&!v7'!um%R!s5&O!$&k5!x+&!xB%!wY0@!wY+!$/W,1Q5tf0!$&m16R!s`1?!x;25t!{R&S!}E&TO2!}&3@!}&-U!}&,U!}&&V!}&BUQ6U!}&'U!}&14O4Q6V!$MR,<Q1<!#YZ%S6WO1S6XO2S6Y!#xz+6XO!$M_0!sH%Z!}J3[!#y0/6X!$E+36\!#y3/!sh0!sF$]Q1d!v>,^!sN&!xQ$!~j,!$FL26_Q6MQ!~pD!#s6WZ!#9#Z!s%@5mO1!s$SS6`!#9@+!$mtN!#56'nO2S6aO3S6bQ3O!#y4/6WO1O3S6c!t/&!#tHBQ!#5W&6!$e=%2Tf1!t0&d!xF3Df0Q5_fFO1f<O2!#;#,wi2x!#5s%!s7%xi2y!s7&!~g%yi2z!s7&!$Q/$z!#6=$!#i/$]VS6e!|9%ZO2S6feQ6ff?Q6efA!s;$f0!#6f2Z!vi%g!}T&!sP%!s$$!#6i-Z!s?'!#6i/g01^e!sF,BO1O2S6h!s8&2TQ5^!uy$O2S6iQ1:!~23B!~2-j!~2,j!~2&k!~2BjQ6j!~2'j!~216O4S6lQ6kQ6YQ6[Q6\Q!|Y%!t{+E!t{%m!$0o-6mO!$NZ3!sT%G!uq+!$'<16^Q!||+!#u^%!#:o$x!wu%!wj%i2{!w{&!$Lo${!w{&!tq%!te+!#R[$C!#J5$!vT$n!tm0n!tm8!s\%E!s\+!tu8!u|-!u%/!v|&!#3&2!$'l,2O2f!#E3'O!$'haYQ3OQ3Z!}kV6cQ6b!$#=%!s7'!~,&YQ6a!$Qj,!$#&H!up'!}b&!xU$dO2!vq+f2!vl&!}o1!#}E$f0!#X7%IO1f@O3!}x/!xk5!x`011Q6hQ6iO2eO5!x8$4Q6h!xT&4Q!|5$O2S6o!#<z%0Q!#WS%Zg01_JS6p!#tp$Q1[!~$$f2f1!tq'S6q!uG$]Q1ZQ6p!sA%!sO$S6r!xw'rQ11f3f!uN+g01_g!sz%f1n20010!s#$12!s-%!}&%b!s+$c!ta&6q!u~$b!s+$cf!$A+&!s%%6IQ6T!#3C$6o!#Br&!#5_$s!~B$S6tQ65Q1\!vW&]!v3$tQ65O2S6uQ6=Q6u!v9$3Q6s!~j$!sB&v!~oBt!sY'BO2!#N{93!#N{E3!sS'!$=M$!$m4%Q3wQ13!$m/+!v606sQ6s!#4:&sO!$Ca&!s=$O3e!#4I+BQ65!ut$!sQ%5O2!#O8&v!#5t2E!#5t,w!#5t+w!#5t%x!v'BwQ6w!t5'w!#5t09O4Q6x!~s6!#5w-I!#5w$y!#40/y!#5w:K!#5w;!#3n$d!{A'!sp'i!sp/6oO!$:kE!s%;!$;'131!s/'!%A+&!%@y&Q36Q!$:d$!$:hK!$:t3=O2f8!%>N,4!s2-2!sV6?O2f?!sJ-6Q3?!%?S6!sY->O2f9!sY-5Q3>!%?`,!s?&f7Q3=!%?V0!#7;XU!$rg,!$aZ$DO2!%86,V!#Jf&zO!$9#fL!s+@!tD$59O2Q3\O3S6{!s?04N!s?+|O3!sZ15O2S6}!$:w$3Q6aO3Q6z!#9$%W!u0h!v0%CO2S6~Q3OQ6}O!$==lJQ3RO3S70!#T7+6~!$==l!u2%>!#[6$!#FT'!sz`!$@E$6|!srhO!sr${O!$>za!s/$7!yd+H!sM,3X!y&%3XO3Q3U!~c,!y5-!%83H!#?,-!s+$!$?1;!s+$K!s+$L!s+$M!s+$N!s+$Oi2|5__x1!%6e$|i2}!s5$!$42$}i2~!s5$!%8b$!$Yf$!s%M!$?e$Q4Df>!#DA$1!#=:/13f:Q3[O2Q13f;!$\X'3f>!#=G-!sh&?O2O2f9!sl$!%^L&1Q2Tf7f8O2S71Q13f?!#Th$72O2S73Q11f?Q6ZO2Q!s3$Q5PQ7!tV,!sY$Q!#<Y$2Tf;f<O!$87&13f=!tK$f=!%7d%!#iI$?O!$A?>!s+5!%62l|!s+$}!s+$~!$B%$6o!#;B/M!#M-+!s4%Q6SQ6HQ65!#=c+M!#=c'Q5w!s4$!#N-'M!#N-$Q!#NB'5s!s:+!#Y|-M!#Y|-6FQ6Ef7f8!%5h'@OF!#E^Fi30!#KQ%7pB213!%4J&313CK!s3$31i322CK!s2$2i332M!sz$33i342W!s2%4i353HA!sW%!#Q@$!$AB$]!s2-oi363H3!|F$36!#@k%2o!$n6$Q10O2S74!$?-+!uJ$O4Q2oQ!s=/!v3+;!v36;!v3-!sa;6e!sa+6g!sK55w!sl$13!s0'5nO2O4Q6!%WA+!#{/$!$?6&64!sv%!s;%i372_!~U$37i383Hhi!s3$8i393Hlo!s3$9!#Df$!#H-'10121!#H-,]!sF+1!#HN'!s/&i3:2HP!va$:i3;1W!s1$;i3<2HL!t'$<i3=1!s1%=o").
Qed.

Lemma A_wf_app' : forall l1 l2, A_wf l1 -> A_wf l2 -> A_wf (l1 ++ l2).
Proof. intros l1 l2 H1 H2. unfold A_wf in *. apply Forall_app. split; assumption. Qed.

Lemma A_wf_allow_main : forall L, layout_ok L -> A_wf (allow_main L).
Proof.
  intros L HL. unfold layout_ok in HL.
  destruct HL as ((Hlo & Hhi) & _ & _ & _ & (P1 & P2 & P3 & P4 & P5) & _ & _ & _ & _ & _ & _ & (F1 & F2 & F3 & F4 & F5) & _ & (S1 & S2 & S3 & S4 & S5) & _).
  (* this tree's allow_main ends in allow_prims (l_SB L) 31: unfold it to its 62 windows first *)
  unfold A_wf, allow_main. cbn [allow_prims].
  unfold prim_uwin, prim_fwin, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A.R_prim_defs.fa, USERWIN.
  unfold pg_up, pg_dn, shad, SHB, l_ACEIL, STACK_WIN, SEGTOP_A, page_size, sp_window_lo, sp_window_hi in *.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  repeat constructor; cbn [fst snd]; lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Section Pure.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Hypothesis HT : hs_lay_ok ch = true.

#[local] Notation M := (APS.Mr A argH E ch model FULL).
#[local] Notation L := (lay0 A E ch model).
#[local] Notation sp0 := (bv_unsigned (vm_init_sp (m_vmmaps model))).

Lemma ri_know : know_ok asegs E M (kn ch).
Proof. exact (APS.co_know _ _ _ _ _ _ _ _ _ _ _ _ HC). Qed.

Lemma ri_test : forallb isSome (lay_lookups ch) = true /\ forallb (fact_ok (kn ch)) (lay_facts ch) = true
  /\ eRIS ch = eaddz (eSB ch) (2 ^ 37) /\ a_eager ch <= E0_MAX /\ a_abytes ch <= AL0_MAX /\ In (sb_resid ch) (kn ch).
Proof.
  pose proof HT as H. unfold hs_lay_ok in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
  apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2].
  apply expr_eqb_eq in H4. apply Z.leb_le in H5. apply Z.leb_le in H6.
  split; [exact H1|]. split; [exact H2|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
  apply existsb_exists in H3 as (K & HK & HKe). apply APS.kentry_eqb_eq in HKe. subst K. exact HK.
Qed.

Lemma ri_facts : Forall (kentry_ok asegs E M) (lay_facts ch).
Proof.
  apply Forall_forall. intros K HK. apply (APS.fact_ok_sound asegs E M (kn ch) K ri_know).
  exact (proj1 (forallb_forall _ _) (proj1 (proj2 ri_test)) K HK).
Qed.

Lemma ri_sp0 : sp0 = uE E e_sp0 /\ sp_window_lo <= sp0 <= sp_window_hi.
Proof. pose proof (APS.cs_isp _ _ _ _ _ _ _ _ _ _ _ _ HC) as X. unfold APS.uE in X. exact X. Qed.

Lemma ri_band : uE E e_band = sp0 - 0x800000.
Proof.
  pose proof (APS.band_alloc_top _ _ _ _ _ _ _ _ _ _ _ _ HC) as X. unfold APS.uE in X. unfold uE. rewrite X.
  unfold alloc_top, stack_max_size. lia.
Qed.

Lemma ri_grant : forall e n, 0 < n < 2 ^ 40 -> Forall (kentry_ok asegs E M) (grant_facts e n) -> grant_ok L (uE E e) n.
Proof.
  intros e n Hn HF. unfold grant_facts in HF.
  apply Forall_cons_iff in HF as [F1 HF]. apply Forall_cons_iff in HF as [F2 HF]. apply Forall_cons_iff in HF as [F3 HF].
  apply Forall_cons_iff in HF as [F4 HF]. apply Forall_cons_iff in HF as [F5 _].
  cbn [kentry_ok] in F1, F2, F3, F4, F5. unfold estart in F3, F4, F5. cbn [a_base a_off edenot] in F3, F4, F5.
  rewrite !APS.elenZ_lit in F3, F4, F5 by (unfold BANDLEN, K_HIGH_SHADOW_hi, K_LOW_SHADOW_lo, SEGTOP_A; lia).
  rewrite u_lit64 in F4, F5. unfold two64 in F4, F5. change (0 mod 2 ^ 64) with 0 in F4, F5.
  pose proof ri_band as Hb. pose proof ri_sp0 as [_ [Hlo Hhi]].
  unfold grant_ok, l_ACEIL, STACK_WIN. cbn [l_sp0 lay0]. unfold uE in *. unfold sp_window_lo, sp_window_hi, BANDLEN in *.
  unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  destruct F2 as [_ F2]. split; [lia|]. split; [exact F2|]. split; [lia|]. split; lia.
Qed.

Lemma ri_apart : forall e1 n1 e2 n2, 0 <= n1 < 2 ^ 64 -> 0 <= n2 < 2 ^ 64 -> kentry_ok asegs E M (kapart e1 n1 e2 n2) ->
  apart (uE E e1) n1 (uE E e2) n2.
Proof.
  intros e1 n1 e2 n2 H1 H2 K. unfold kapart in K. cbn [kentry_ok] in K. unfold estart in K. cbn [a_base a_off] in K.
  rewrite !APS.elenZ_lit in K by lia. unfold apart, uE. lia.
Qed.

Lemma ri_diff : forall a b z lo hi, 0 <= lo -> hi < 2 ^ 40 -> 0 <= z < 2 ^ 40 -> z <= uE E b -> uE E b < 2 ^ 48 ->
  kentry_ok asegs E M (KRange (esub a (eaddz b (- z))) lo hi) -> uE E b - z + lo <= uE E a <= uE E b - z + hi.
Proof.
  intros a b z lo hi Hlo Hhi Hz Hzb Hb K. cbn [kentry_ok] in K. unfold esub, eaddz in K. rewrite !mkAlu_denot in K.
  rewrite u_sub64, u_add64 in K. cbn [edenot] in K. rewrite u_lit64 in K. unfold two64 in K. unfold uE in *.
  pose proof (u64_range (edenot E a)) as Ra. pose proof (u64_range (edenot E b)) as Rb.
  set (uA := bv_unsigned (edenot E a)) in *. set (uB := bv_unsigned (edenot E b)) in *.
  assert (E1 : (uB + - z mod 2 ^ 64) mod 2 ^ 64 = uB - z).
  { rewrite Z.add_mod_idemp_r by lia. apply Z.mod_small. lia. }
  rewrite E1 in K.
  destruct (Z_le_dec 0 (uA - (uB - z))) as [D|D].
  - rewrite Z.mod_small in K by lia. lia.
  - exfalso. assert (E2 : (uA - (uB - z)) mod 2 ^ 64 = uA - (uB - z) + 2 ^ 64).
    { rewrite <- (Z.mod_small (uA - (uB - z) + 2 ^ 64) (2 ^ 64)) by lia.
      rewrite Z.add_mod by lia. rewrite Z_mod_same_full, Z.add_0_r, Z.mod_mod by lia. reflexivity. }
    rewrite E2 in K. lia.
Qed.

Lemma ri_test_maps0 : hs_maps0_ok ch = true.
Proof. pose proof HT as H. unfold hs_lay_ok in H. apply andb_prop in H as [H _]. apply andb_prop in H as [_ H]. exact H. Qed.

Lemma ri_test_shlazy : hs_shlazy_ok ch = true.
Proof. pose proof HT as H. unfold hs_lay_ok in H. apply andb_prop in H as [_ H]. exact H. Qed.

Lemma ri_shadow_lazy : shadow_lazy model.
Proof.
  pose proof ri_test_shlazy as H. unfold hs_shlazy_ok in H. apply andb_prop in H as [H2 H4].
  assert (K : forall b l, existsb (amap_rwlazy b l) (a_maps ch) = true -> 0 <= b -> 0 <= l -> b + l < 2 ^ 64 ->
            forall a : word, b <= bv_unsigned a < b + l ->
              page_in_ranges (page_base a) (m_vm_lazy model) = true
              /\ BackingAlgebra.covered (vm_noaccess (m_vmmaps model)) (bv_unsigned a) = false).
  { intros b l Hx Hb Hl Hbl a Ha. apply existsb_exists in Hx as (mp & Hmp & Hok). unfold amap_rwlazy in Hok.
    apply andb_prop in Hok as [Hok Hk]. apply andb_prop in Hok as [Hb' Hl'].
    apply expr_eqb_eq in Hb'. apply expr_eqb_eq in Hl'. apply APS.mkind_eqb_eq in Hk.
    destruct (proj1 (Forall_forall _ _) (APS.co_kinds _ _ _ _ _ _ _ _ _ _ _ _ HC) mp Hmp Hk a) as [Hna Hlz].
    { rewrite Hb', Hl'. cbn [edenot]. rewrite !unsigned_lit by lia. lia. }
    split; [exact Hlz|]. unfold BackingAlgebra.covered, BackingAlgebra.in_iv, BackingAlgebra.in_rng, BackingAlgebra.B, BackingAlgebra.S.
    unfold APS.in_ivs in Hna. exact Hna. }
  intros a Ha. unfold shreg in Ha. destruct Ha as [Ha|Ha].
  - apply (K _ _ H2); unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi in *; lia.
  - apply (K _ _ H4); unfold K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *; lia.
Qed.

Lemma maps_match_length : forall E0 ms l, APS.maps_match E0 ms l -> (length l <= length ms)%nat.
Proof.
  intros E0 ms. induction ms as [|m ms IH]; intros l H; cbn [APS.maps_match] in H.
  - subst l. cbn. lia.
  - destruct (is_fog m).
    + destruct H as [H | (iv & l' & -> & _ & H)]; [pose proof (IH l H); cbn; lia | pose proof (IH l' H); cbn; lia].
    + destruct H as (l' & -> & H). pose proof (IH l' H). cbn. lia.
Qed.

Lemma live_bytes_sum_sizes : forall l, live_bytes l = APS.sum_sizes l.
Proof. induction l as [|[a sz] l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma sum_sizes_app : forall l1 l2, APS.sum_sizes (l1 ++ l2) = APS.sum_sizes l1 + APS.sum_sizes l2.
Proof. induction l1 as [|iv l1 IH]; intros l2; cbn; [reflexivity| rewrite IH; lia]. Qed.

Lemma sum_sizes_nonneg : forall l, 0 <= APS.sum_sizes l.
Proof. induction l as [|iv l IH]; cbn; [lia| pose proof (u64_range (snd iv)); lia]. Qed.

Lemma filter_length_le' : forall {T : Type} (f : T -> bool) (l : list T), (length (List.filter f l) <= length l)%nat.
Proof. intros T f l. induction l as [|x l IH]; cbn [List.filter length]; [lia|]. destruct (f x); cbn [length]; lia. Qed.

Lemma sum_sizes_filter_le : forall (f : word * word -> bool) l, APS.sum_sizes (List.filter f l) <= APS.sum_sizes l.
Proof.
  intros f l. induction l as [|iv l IH]; cbn [List.filter]; [lia|]. pose proof (u64_range (snd iv)).
  destruct (f iv); cbn [APS.sum_sizes]; lia.
Qed.

Lemma ri_maps0 : maps0_ok L.
Proof.
  pose proof ri_test_maps0 as H. unfold hs_maps0_ok in H. apply andb_prop in H as [H _].
  apply andb_prop in H as [H Htot]. apply andb_prop in H as [Hall Hlen].
  apply Nat.leb_le in Hlen. apply Z.leb_le in Htot.
  pose proof (APS.co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) as HM.
  unfold maps0_ok. cbn [l_maps0 lay0]. split; [|split; [|split]].
  - assert (EG : startup_grants L ++ shadow_res = map (fun ge => (uE E (fst ge), snd ge)) (maps0_exprs ch)) by reflexivity.
    rewrite EG, Forall_map. apply Forall_forall. intros ge Hge.
    assert (Hpos : 0 < snd ge < 2 ^ 64).
    { unfold maps0_exprs, grant_exprs, shadow_res in Hge. cbn [app map] in Hge.
      repeat (destruct Hge as [<-|Hge]; [cbn [snd]; lia|]). destruct Hge. }
    pose proof (proj1 (forallb_forall _ _) Hall ge Hge) as Hex. apply existsb_exists in Hex as (m & Hm & Hok).
    unfold amap_is in Hok. apply andb_prop in Hok as [Hok Hl]. apply andb_prop in Hok as [Hf Hb].
    apply negb_true_iff in Hf. apply expr_eqb_eq in Hb. apply expr_eqb_eq in Hl.
    pose proof (APS.maps_match_In _ _ _ m HM Hm Hf) as Hin. unfold APS.amap_den in Hin. rewrite Hb, Hl in Hin.
    cbn [fst snd]. unfold uE. rewrite Z_to_bv_bv_unsigned. apply List.filter_In. split; [exact Hin|].
    unfold vpos. cbn [snd]. apply Z.ltb_lt. rewrite unsigned_lit by lia. lia.
  - pose proof (maps_match_length _ _ _ HM). pose proof (filter_length_le' vpos (vm_maps (m_vmmaps model))). lia.
  - pose proof (APS.co_totsz _ _ _ _ _ _ _ _ _ _ _ _ HC) as Ht. rewrite sum_sizes_app in Ht.
    pose proof (sum_sizes_nonneg (vm_reserved (m_vmmaps model))). pose proof (sum_sizes_filter_le vpos (vm_maps (m_vmmaps model))).
    rewrite live_bytes_sum_sizes. lia.
  - exact (filter_vpos_pos _).
Qed.

Lemma maps_match_len_pos : forall (ms : list amap) (l : list (word * word)), APS.maps_match E ms l ->
  (forall m, In m ms -> is_fog m = false -> 0 < uE E (am_len m)) ->
  Z.of_nat (length l) <= Z.of_nat (length (List.filter vpos l)) + Z.of_nat (length (List.filter is_fog ms)).
Proof.
  induction ms as [|m ms IH]; intros l HM Hpos; cbn [APS.maps_match] in HM.
  - subst l. cbn [length List.filter]. lia.
  - assert (Hpos' : forall m', In m' ms -> is_fog m' = false -> 0 < uE E (am_len m')) by (intros m' Hm' Hf'; apply Hpos; [right; exact Hm' | exact Hf']).
    destruct (is_fog m) eqn:Ef.
    + cbn [List.filter]. rewrite Ef. cbn [length]. destruct HM as [HM | (iv & l' & -> & _ & HM)].
      * specialize (IH l HM Hpos'). lia.
      * specialize (IH l' HM Hpos'). cbn [List.filter]. destruct (vpos iv); cbn [length]; lia.
    + cbn [List.filter]. rewrite Ef. destruct HM as (l' & -> & HM). specialize (IH l' HM Hpos').
      pose proof (Hpos m (or_introl eq_refl) Ef) as Hm. cbn [List.filter].
      assert (Ev : vpos (APS.amap_den E m) = true) by (unfold vpos, APS.amap_den; cbn [snd]; apply Z.ltb_lt; exact Hm).
      rewrite Ev. cbn [length]. lia.
Qed.

Lemma ri_zbound : maps_zbound model.
Proof.
  pose proof ri_test_maps0 as H. unfold hs_maps0_ok in H. apply andb_prop in H as [_ H]. unfold hs_fog1_ok in H.
  apply andb_prop in H as [Hall H1]. apply Nat.leb_le in H1.
  pose proof (APS.co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) as HM. unfold maps_zbound.
  pose proof (maps_match_len_pos (a_maps ch) (vm_maps (m_vmmaps model)) HM) as X.
  assert (Hpos : forall m, In m (a_maps ch) -> is_fog m = false -> 0 < uE E (am_len m)).
  { intros m Hm Hf. assert (Hx : (is_fog m || am_lit_pos m)%bool = true) by exact (proj1 (forallb_forall _ _) Hall m Hm).
    rewrite Hf in Hx. cbn [orb] in Hx.
    unfold am_lit_pos in Hx. destruct (am_len m) eqn:En; try discriminate. rename z into n.
    apply andb_prop in Hx as [X1 X2]. apply Z.ltb_lt in X1. apply Z.ltb_lt in X2. unfold uE. cbn [edenot].
    rewrite unsigned_lit by lia. exact X1. }
  specialize (X Hpos). lia.
Qed.

Lemma ri_noaccess_pos : NodesA_madv.noaccess_pos model.
Proof.
  pose proof (APS.co_naal _ _ _ _ _ _ _ _ _ _ _ _ HC) as NA. unfold NodesA_madv.noaccess_pos.
  eapply Forall_impl; [|exact NA]. intros iv (_ & _ & H). exact H.
Qed.

Lemma ri_layout_ok : layout_ok L.
Proof.
  pose proof ri_facts as HF. unfold lay_facts in HF. rewrite !Forall_app in HF.
  destruct HF as (HF0 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & HA & HP).
  apply Forall_cons_iff in HF0 as [Fsp HF0]. apply Forall_cons_iff in HF0 as [Ft1 HF0]. apply Forall_cons_iff in HF0 as [Ft2 HF0].
  apply Forall_cons_iff in HF0 as [Fs2 HF0]. apply Forall_cons_iff in HF0 as [Ff0 HF0].
  apply Forall_cons_iff in HF0 as [Ftid _].
  apply ri_grant in G1; [|lia]. apply ri_grant in G2; [|lia]. apply ri_grant in G3; [|lia]. apply ri_grant in G4; [|lia].
  apply ri_grant in G5; [|lia]. apply ri_grant in G6; [|lia]. apply ri_grant in G7; [|lia]. apply ri_grant in G8; [|lia].
  rename G1 into W1.
  repeat match type of HA with Forall _ (_ :: _) => let X := fresh "X" in apply Forall_cons_iff in HA as [X HA] end.
  repeat match goal with X : kentry_ok _ _ _ (kapart _ _ _ _) |- _ => apply ri_apart in X; [| lia | lia] end.
  destruct ri_sp0 as [Hsp [Hlo Hhi]].
  pose proof ri_test as (_ & _ & _ & _ & Hab & Hres).
  cbn [kentry_ok] in Fsp, Ft1, Ff0, Ftid. destruct Fsp as [_ Fsp]. destruct Ft1 as [_ Ft1].
  unfold grant_ok in W1. destruct W1 as (W1a & W1b & W1c & W1d & W1e).
  unfold l_ACEIL, STACK_WIN in W1c. cbn [l_sp0 lay0] in W1c.
  unfold sp_window_lo, sp_window_hi in *.
  assert (Htop : sp0 - 0xa0 <= uE E (eTop ch) <= sp0 - 0xa0 + 4095).
  { pose proof (ri_diff (eTop ch) e_sp0 0xa0 0 4095 ltac:(lia) ltac:(lia) ltac:(lia)) as D. rewrite <- Hsp in D.
    specialize (D ltac:(lia) ltac:(lia) Ft2). lia. }
  assert (Hsb : uE E (ePRB ch) <= uE E (eSB ch) <= uE E (ePRB ch) + 0x10000).
  { pose proof (ri_diff (eSB ch) (ePRB ch) 0 0 0x10000 ltac:(lia) ltac:(lia) ltac:(lia)) as D.
    replace (- 0) with 0 in D by reflexivity.
    specialize (D ltac:(unfold uE; pose proof (u64_range (edenot E (ePRB ch))); lia) ltac:(lia) Fs2). lia. }
  assert (Fs1 : uE E (eSB ch) mod 2 ^ 16 = 0).
  { pose proof (proj1 (Forall_forall _ _) ri_know _ Hres) as K. unfold sb_resid in K. cbn [kentry_ok] in K.
    unfold eadd, esub, eaddz in K. rewrite !mkAlu_denot in K. rewrite u_add64, u_sub64, u_add64, u_and64 in K. cbn [edenot] in K.
    rewrite !u_lit64 in K. unfold two64 in K. replace (65535 mod 2 ^ 64) with (Z.ones 16) in K by reflexivity. rewrite Z.land_ones in K by lia.
    unfold uE in *. pose proof (u64_range (edenot E (ePRB ch))). pose proof (u64_range (edenot E (eSB ch))).
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  unfold layout_ok. cbn [l_sp0 l_top l_PRB l_SB l_PAB l_T l_TCX l_DTV l_FSB l_DNB l_SSB l_f0 l_tid l_al0 lay0].
  unfold sp_window_lo, sp_window_hi.
  split; [lia|]. split; [rewrite Hsp; exact Fsp|]. split; [lia|]. split; [exact Ft1|].
  split; [unfold grant_ok; repeat split; assumption|]. split; [exact Fs1|]. split; [lia|].
  repeat (split; [assumption|]).
  split; [unfold uE in *; lia|]. split; [unfold uE in *; lia|]. split; [exact (APS.A_wf_allowA A (fun _ => None) (fun _ _ _ => None) (fun _ _ _ => None) (fun _ _ _ => None) O E ch)|].
  split; [pose proof (APS.co_abytes _ _ _ _ _ _ _ _ _ _ _ _ HC); lia|].
  split; [assumption|].
  split; [exact ri_maps0|].
  (* all pairs of start-up grants *)
  intros i j g1 g2 Hij H1 H2.
  assert (HG : startup_grants L = map (fun ge => (uE E (fst ge), snd ge)) (grant_exprs ch)) by reflexivity.
  rewrite HG in H1, H2. apply nth_error_map_inv in H1 as (e1 & H1 & ->). apply nth_error_map_inv in H2 as (e2 & H2 & ->).
  pose proof (pairs_of_In _ _ _ _ _ Hij H1 H2) as Hin.
  unfold apart_facts in HP. rewrite Forall_map in HP. pose proof (proj1 (Forall_forall _ _) HP _ Hin) as K. cbn beta in K.
  assert (GB : Forall (fun ge => 0 <= snd ge < 2 ^ 64) (grant_exprs ch)) by (unfold grant_exprs; repeat constructor; cbn [snd]; lia).
  pose proof (proj1 (Forall_forall _ _) GB _ (nth_error_In _ _ H1)) as B1.
  pose proof (proj1 (Forall_forall _ _) GB _ (nth_error_In _ _ H2)) as B2.
  exact (ri_apart _ _ _ _ B1 B2 K).
Qed.

Lemma ri_depot_ok : depot_ok (dep0 E ch) (l_DNB L) (l_SSB L) (l_ACEIL L).
Proof.
  pose proof ri_layout_ok as HL. unfold layout_ok in HL.
  destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GD & GS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf0 & _ & _ & _ & HDS).
  unfold grant_ok in GD, GS. unfold depot_ok, dep0, d_n. cbn [d_hs d_tot length].
  split; [constructor; [unfold uE; apply u64_range| constructor]|]. split; [lia|]. split; [cbn [lay0 l_f0] in Hf0; lia|].
  unfold apart in HDS. unfold SEGTOP_A in *. lia.
Qed.

Lemma ri_rt_wf : rt_wf (sigma0 A E ch model).
Proof.
  pose proof ri_layout_ok as HL. unfold layout_ok in HL.
  destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf0 & _).
  cbn [lay0 l_f0] in Hf0.
  apply rt_wf_init; [exact ri_layout_ok | exact ri_depot_ok | unfold dep0, d_n; cbn; lia | unfold dep0; cbn [d_tot]; lia |].
  unfold dep_inv, dep0, d_n. cbn [d_hs d_tot length]. split; [constructor; [intros []| constructor]|].
  split; [intros h [<-|[]]; left; reflexivity|]. split; [lia | cbn; lia].
Qed.

Lemma seps_FOP : forall l, APS.seps l -> ForallOrdPairs iv_apart l.
Proof. intros l H. induction H as [|p l Hf Hs IH]; constructor; [exact Hf | exact IH]. Qed.

Lemma ri_artm : LIMIT = VMLIMIT -> img_hi A = SEGTOP_A -> (n_resx A <= 2)%nat -> resx_bytes A <= 81920 ->
  ARTM_A (sigma0 A E ch model) model.
Proof.
  intros Hlim Himg Hnx Hbx. unfold ARTM_A. split; [exact (Permutation_refl _)|].
  split.
  { (* In the linux-process-semantics model, the launch's reservation tail, from the certificate's co_res and co_vdso *)
    destruct (APS.co_res _ _ _ _ _ _ _ _ _ _ _ _ HC) as (rx & Hres & Hrx & Hlen & Hsum & _).
    exists rx. split; [exact Hres|].
    split.
    { eapply Forall_impl; [|exact Hrx]. intros iv (R1 & R2 & R3 & R4 & R5 & R6). rewrite Himg in R4.
      exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))). }
    split; [lia|]. split; [rewrite live_bytes_sum_sizes; lia|].
    split; [exact (APS.co_vdso _ _ _ _ _ _ _ _ _ _ _ _ HC)|].
    exact (APS.co_mres _ _ _ _ _ _ _ _ _ _ _ _ HC). }
  split; [rewrite <- Hlim; exact (APS.co_limit _ _ _ _ _ _ _ _ _ _ _ _ HC)|].
  split.
  { pose proof (APS.co_eager _ _ _ _ _ _ _ _ _ _ _ _ HC) as He. pose proof ri_test as (_ & _ & _ & Hea & _).
    unfold rt_eager, sigma0, sigma_init. cbn [pr sec sec_nres r_muser r_mfa reg0 fold_right]. rewrite sum_cls_0. lia. }

  unfold artm_sys. split; [exact (APS.co_wf _ _ _ _ _ _ _ _ _ _ _ _ HC)|].
  split; [exact (APS.co_lazyin _ _ _ _ _ _ _ _ _ _ _ _ HC)|].
  split; [exact (seps_FOP _ (APS.co_seps _ _ _ _ _ _ _ _ _ _ _ _ HC))|].
  split; [reflexivity|].
  split; [|split; [exact ri_shadow_lazy | split; [exact ri_zbound | exact ri_noaccess_pos]]].

  intros z Hz. cbn [l_maps0 lay sigma0 sigma_init lay0]. rewrite covered_filter_vpos.
  rewrite BackingAlgebra.covered_app in Hz. apply orb_true_iff in Hz as [Hz|Hz].
  - exact (APS.co_nasub _ _ _ _ _ _ _ _ _ _ _ _ HC z Hz).
  - unfold BackingAlgebra.covered in Hz. apply existsb_exists in Hz as (iv & Hiv & Hin).
    unfold BackingAlgebra.in_iv, BackingAlgebra.in_rng, BackingAlgebra.B, BackingAlgebra.S in Hin.
    apply andb_prop in Hin as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    destruct (APS.co_lazyin _ _ _ _ _ _ _ _ _ _ _ _ HC iv Hiv ltac:(lia)) as (e & He & E1 & E2).
    unfold BackingAlgebra.covered. apply existsb_exists. exists e. split; [exact He|].
    unfold BackingAlgebra.in_iv, BackingAlgebra.in_rng, BackingAlgebra.B, BackingAlgebra.S.
    apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
Qed.

Lemma ri_allow : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb (rtA_allow (sigma0 A E ch model)) p = true.
Proof. intros p Hp. unfold rtA_allow, sigma0, sigma_init. cbn [aw lay l_al0 lay0 app]. apply APS.page_allowedb_app_l. exact Hp. Qed.

Lemma ri_awf : A_wf (rtA_allow (sigma0 A E ch model)).
Proof.
  unfold rtA_allow, sigma0, sigma_init. cbn [aw lay app]. apply A_wf_app'.
  - exact (APS.A_wf_allowA A (fun _ => None) (fun _ _ _ => None) (fun _ _ _ => None) (fun _ _ _ => None) O E ch).
  - exact (A_wf_allow_main _ ri_layout_ok).
Qed.

Lemma ri_minv : LIMIT = VMLIMIT -> MInv (rtA_allow (sigma0 A E ch model)) model.
Proof.
  intros Hlim. unfold rtA_allow, sigma0, sigma_init. cbn [aw lay app l_al0 lay0].
  apply APS.MInv_app_r; [exact (APS.co_minv _ _ _ _ _ _ _ _ _ _ _ _ HC)|].
  rewrite APS.A_bytes_app. pose proof (APS.co_limit _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hl. rewrite Hlim in Hl.
  pose proof (APS.co_eager _ _ _ _ _ _ _ _ _ _ _ _ HC) as He. pose proof (APS.co_abytes _ _ _ _ _ _ _ _ _ _ _ _ HC) as Ha.
  pose proof ri_test as (_ & _ & _ & Hea & Hab). pose proof (A_bytes_allow_main _ ri_layout_ok) as Hm.
  unfold E0_MAX, VMLIMIT, AMAIN_MAX, AL0_MAX, PRIMWIN in *. lia.
Qed.

Lemma ri_sig : sigma0_ok RTA (sigma0 A E ch model) (sp0 - USP_OFF).
Proof.
  unfold sigma0_ok. cbn [rt_live rt_frames rt_credit rt_sp0 RTA]. unfold rtA_live, rtA_frames, rtA_credit, rtA_sp0, sigma0, sigma_init.
  cbn [live frames credit lay l_sp0 lay0]. pose proof ri_sp0 as (_ & Hlo & _). unfold sp_window_lo, USP_OFF, CREDIT_DRV, CREDIT0 in *.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|reflexivity].
Qed.

End Pure.
