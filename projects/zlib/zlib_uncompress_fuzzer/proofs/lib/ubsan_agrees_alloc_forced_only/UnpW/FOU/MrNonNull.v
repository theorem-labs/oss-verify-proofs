(** * FOU.MrNonNull — under memory forced-only, malloc never returns NULL where the model has room

    The bundle's malloc rules realize an alternative: [t_alt2 A Bs], the NULL continuation [A] (out of
    memory) beside the block continuation [Bs], with both made feasible by one path each ([MrFeasLift]:
    refuse every allocation; [MrFeasLift2] / [MrFeasFirst]: grant them).  Under [FOCore.alloc_forced_cfg]
    an allocation that the model can grant is never refused (the refusal is spurious), so where the
    budget leaves room EVERY filtered path through [raw_malloc] returns a block.  This file proves that
    ([raw_malloc_nonnull_gone] for the metadata-ready case of [MrFeasSome1.cmalloc_gone],
    [raw_malloc_nonnull_gall] for the general case of [FOU.MrGall.cmalloc_gall] under the [ucbg] budget),
    stated over [tpath]: every path, not one.  [twf_tpaths] then adds it to the rules' well-formedness. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require MmapSim RefNodes AllocSim.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.Prelim. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.MSafe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. Import SM01.KStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import KEv. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM06. Import SM06. Import SM06.MI_Contracts.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr Require Import MrBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrNodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr Require Import MrFeasSome1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrKGrant MrFeasLift MrFeasLift2 MrRoom. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr Require Import MrAccSpec. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrAcc MrAccNodes MrAccPath MrKGrant2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr Require Import MrUcb. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrGen MrFeasFirst.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.FOU Require Import MrGall.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MrNonNull () := KReplay.lz_vm "##olI47Corelib7Numbers7BinNums1Z00I4ELinuxProcessSemantics?!s<25State5Model00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5ITree4resp!u',4Init9Datatypes4list!u,Tevent00C56Stdlib6ZArith6BinInt1Z2ltK!vE?1!s`<3add!v+u4Spec6M!s>$4PGSZ!tN=pow!u1@2!sD=8positive!sKI3!w[25Logic2eq!vw>6modulo!yFzNodes5nstepK!t0~4node0<!xU~loc7PROT_RW!{`<6option00I!uax6Decode9range_ans!~D{!t7&<dec_mprotec!}3-!uk:1K!uk~!uk/1!{K83and00I6!#3{H6Checks3Sys7Prelude<check_result00C7!spT2Mm8M!vM&>!st%!v\'C45stdpp9bitvector;definitions7Z_to_bv!#3+=N02K!uRk1C!v_8notC!#7ZI3RunDspurious_refusal_cfg!zNu2FO6FOCore@!sB0!t;x!#3W+:pure_input!#6wF1K!#;T@2I!xo@2bv00!siB1!ue~sBnstep!zm+_iff!#=v<bool00C!zM^errno_ret_in!snK!|p3?!t{+!st$sC!#?VO7eff_re!#5,<!u\%1!#@TP=SyscallEffect00!vb=prod!#AZR7MemCopy!s~>3nat00K!u'_!{13!#?&+1!vKB2!#3^79False_ind!sE86eq!sB%!|-?;bv_unsigne!sl3!tS-negb!#Bd<eqb!y9Q9page_size!{Q^!#8V%ret!}$$!tPR!|6+!s^Q6EINVALC5!|hM7!xs&5w_is!#D[<3le!vdR:two_pow_64!s_Q?!wE$round_up_Z!uySNOMEM!#3cZB!#3c'modeled_b!#<mk3!u@Q;region_free!s`Q=vdso_reserved!sbQ8m_kernel!s]R!tA$top!t<Tvmmaps!~;=and!z8R<map_contain!#8lQ;vm_noacces!#9NRvm_maps!yDl2!{%ebudget_ok!#4v]:listNN_eqbK!#:s@1!u#[C!}&1_next!#LNyM!y7%!#9I&_lit!#5I;>pow_pos_nonneg!#WG=e!#K_74True!#T-=:pow!t&'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&!#>F;:comparison!tI>7!sL%eI!tF5:ZM!s1';!s\%!wD$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#B[<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op205!spE7K!v`A1!#UjC2!vbF5!t~I3!x\<8B!sq&!sH6!{,-CZ!sT$Checker_sound!sXA=!sX0!sR6!{A&4findC:!#\iw4SM015KStep<!#Ef'_eq!}=@1!#H8;sym!#a?<leb_gt!t$@3!t$88!#I:$_r!#5W75False00!#=r;9andb_prop!#:?]=!#:?+_eq!#=K:5Riscv!sZ'6bv_!#J5M2Fs9!sX%_eq!#_`~e8mmap_len!#_:~!#_:-2K!#:Y<1!ua~de8!#LR$of".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

(* -------------------------------------------------------------------------
   Every path of an itree, and the rules' well-formedness with it
   ------------------------------------------------------------------------- *)

Definition tpaths {R} (t : itree node R) (mo : Model) (Phi : R -> Prop) : Prop :=
  forall tr r mo', tpath nstep t mo tr r mo' -> Phi r.

Lemma twf_tpaths : forall {R} (t : itree node R) mo (P : R -> Model -> Prop) (Phi : R -> Prop),
  B.twf node nstep nsafe t mo P -> tpaths t mo Phi ->
  B.twf node nstep nsafe t mo (fun r mo' => P r mo' /\ Phi r).
Proof.
  intros R t. induction t as [r | n k IH]; intros mo P Phi H Hp; cbn in *.
  - split; [exact H|]. apply (Hp [] r mo). cbn. repeat split.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH; [eapply Hk; exact Hst|].
    intros tr r mo'' Hp'. apply (Hp (evs ++ tr) r mo''). exists rsp, mo', evs, tr. auto.
Qed.

(* -------------------------------------------------------------------------
   Beside a grant, a filtered allocation step is not a refusal
   ------------------------------------------------------------------------- *)

Lemma nstep_mmap_nonrefusal : forall addr len prot flags mo rsp mo1 evs rsp2 mo2 evs2,
  nstep (NMmap addr len prot flags) mo rsp mo1 evs ->
  nstep (NMmap addr len prot flags) mo rsp2 mo2 evs2 ->
  errno_ret_in mmap_errnos (eff_ret rsp2) = false ->
  errno_ret_in mmap_errnos (eff_ret rsp) = false.
Proof.
  intros addr len prot flags mo rsp mo1 evs rsp2 mo2 evs2 H1 H2 Hnr.
  destruct (errno_ret_in mmap_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso.
  cbn [nstep node_input] in H1, H2. destruct H1 as (_ & _ & _ & Hns). destruct H2 as (_ & _ & Hs2 & _).
  apply Hns. split; [reflexivity|]. split; [rewrite refusal_b_pure_mmap; exact Er|].
  exists rsp2, mo2, evs2. split; [exact Hs2 | rewrite refusal_b_pure_mmap; exact Hnr].
Qed.

Lemma nstep_mprotect_nonrefusal : forall addr len prot mo rsp mo1 evs rsp2 mo2 evs2,
  nstep (NMprotect addr len prot) mo rsp mo1 evs ->
  nstep (NMprotect addr len prot) mo rsp2 mo2 evs2 ->
  errno_ret_in mprotect_errnos (eff_ret rsp2) = false ->
  errno_ret_in mprotect_errnos (eff_ret rsp) = false.
Proof.
  intros addr len prot mo rsp mo1 evs rsp2 mo2 evs2 H1 H2 Hnr.
  destruct (errno_ret_in mprotect_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso.
  cbn [nstep node_input] in H1, H2. destruct H1 as (_ & _ & Hns). destruct H2 as (_ & Hs2 & _).
  apply Hns. split; [reflexivity|]. split; [rewrite refusal_b_pure_mprotect; exact Er|].
  exists rsp2, mo2, evs2. split; [exact Hs2 | rewrite refusal_b_pure_mprotect; exact Hnr].
Qed.

(** A decoded mmap error carries an errno return. *)
Lemma dec_mmap_err_ret : forall atop len avoid rsp e,
  dec_mmap atop len avoid rsp = Some (MmErr e) -> eff_ret rsp = errno_ret e.
Proof.
  intros atop len avoid [r ws zs us cs ci] e H. unfold dec_mmap in H.
  destruct ws; [|discriminate]. destruct zs as [|z1 zs].
  - destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct (errno_of r) eqn:Ee; [|discriminate]. injection H as <-. cbn [eff_ret].
    exact (proj1 (errno_of_Some _ _ Ee)).
  - destruct z1 as [a n]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct (_ && _ && _); discriminate.
Qed.

Lemma dec_mmap_none_err_ret : forall atop len avoid rsp e,
  dec_mmap_none atop len avoid rsp = Some (MmErr e) -> eff_ret rsp = errno_ret e.
Proof.
  intros atop len avoid [r ws zs us cs ci] e H. unfold dec_mmap_none in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us as [|u1 us].
  - destruct cs; [|discriminate].
    destruct (errno_of r) eqn:Ee; [|discriminate]. injection H as <-. cbn [eff_ret].
    exact (proj1 (errno_of_Some _ _ Ee)).
  - destruct u1 as [a n]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct (_ && _ && _); discriminate.
Qed.

Lemma errno_ret_ENOMEM_mmap : errno_ret_in mmap_errnos (errno_ret ENOMEM) = true.
Proof. apply errno_ret_in_intro. left. reflexivity. Qed.

Section NN.
Context {rc : runConstT}.

Lemma tpath_mbind_inv : forall {A C} (m : Monad.M PState A) (f : A -> Monad.M PState C) s mo tr r mo',
  tpath nstep (Monad.mbind m f s) mo tr r mo' ->
  (tpath nstep (m s) mo tr Unr mo' /\ r = Unr)
  \/ exists tr1 a s1 mo1 tr2, tpath nstep (m s) mo tr1 (Ok (a, s1)) mo1 /\ tpath nstep (f a s1) mo1 tr2 r mo'
                              /\ tr = tr1 ++ tr2.
Proof.
  intros A C m f s mo tr r mo' H. unfold Monad.mbind in H. apply tpath_ebind in H.
  destruct H as [H | (tr1 & [a s1] & mo1 & tr2 & H1 & H2 & ->)]; [left; exact H|].
  right. exists tr1, a, s1, mo1, tr2. auto.
Qed.

Lemma tpath_mret_inv : forall {A} (a : A) (s : PState) mo tr r mo',
  tpath nstep (Monad.mret a s) mo tr r mo' -> r = Ok (a, s) /\ mo' = mo /\ tr = [].
Proof. intros A a s mo tr r mo' H. cbn in H. destruct H as (H1 & H2 & H3). subst. auto. Qed.

Lemma tpath_msys_inv : forall {A} n (dec : resp -> option A) (s : PState) mo tr r mo',
  tpath nstep (Monad.msys n dec s) mo tr r mo' ->
  exists rsp, nstep n mo rsp mo' tr /\ r = match dec rsp with Some a => Ok (a, s) | None => Unr end.
Proof.
  intros A n dec s mo tr r mo' H. unfold Monad.msys in H. apply tpath_enode in H as (rsp & Hst & ->).
  exists rsp. split; [exact Hst|]. destruct (dec rsp); reflexivity.
Qed.

(** The anonymous read-write mmap event: beside a grant every filtered answer is an address. *)
Lemma ev_mmap_rw_nonerr : forall L s0 mo len tr z s1 mo1,
  KL L (ps_brk s0) mo -> 0 < len < 2^63 ->
  (exists a : word, MmapSim.grant_ok (Z_to_bv 64 0) mo a (page_round_up_Z len) = true) ->
  tpath nstep (ev_step (ld_atop L) (EMmap 0 len PROT_RW MAPF) s0) mo tr (Ok (z, s1)) mo1 ->
  is_err z = false.
Proof.
  intros L s0 mo len tr z s1 mo1 HK Hlen [a Hg] Hp.
  unfold ev_step in Hp. change (negb (Z.land MAPF MAP_FIXED_Z =? 0)) with false in Hp.
  change (PROT_RW =? 0) with false in Hp. cbv iota in Hp.
  apply tpath_mbind_inv in Hp as [[_ Hu] | (tr1 & x & s2 & mo2 & tr2 & H1 & H2 & _)]; [discriminate|].
  apply tpath_msys_inv in H1 as (rsp & Hst & Hr).
  destruct (dec_mmap (ld_atop L) len [] rsp) as [x'|] eqn:Ed; [|discriminate]. injection Hr as <- <-.
  apply tpath_mret_inv in H2 as (Hz & _ & _). inversion Hz; subst.
  destruct (nstep_mmap_grant len mo a Hlen Hg) as [mo' Hgs].
  assert (Hne : errno_ret_in mmap_errnos (eff_ret rsp) = false).
  { apply (nstep_mmap_nonrefusal _ _ _ _ _ _ _ _ _ _ _ Hst Hgs). cbn [eff_ret].
    apply (MmapSim.grant_not_errno (Z_to_bv 64 0) mo a (page_round_up_Z len)); [|exact Hg].
    apply page_round_up_Z_nonneg; lia. }
  pose proof (kl_atop _ _ _ HK) as Hat. pose proof (alloc_top_lt64 (m_vmmaps mo)) as Hcl.
  destruct (nstep_dec_mmap (ld_atop L) len [] mo rsp _ _ ltac:(lia) ltac:(unfold mmap_len; pose proof (AllocSim.page_round_up_Z_bounds len ltac:(lia)); unfold page_size in *; lia)
              (Forall_nil _) ltac:(cbv zeta; rewrite Hat; lia) Hst) as (_ & _ & x'' & Ed' & Hx).
  rewrite Ed in Ed'. injection Ed' as <-.
  destruct x as [e|xa].
  - exfalso. destruct Hx as [-> _]. rewrite (dec_mmap_err_ret _ _ _ _ _ Ed), errno_ret_ENOMEM_mmap in Hne. discriminate.
  - destruct Hx as (Hok & _). unfold mmap_addr_ok in Hok.
    apply andb_prop in Hok as [Hok _]. apply andb_prop in Hok as [_ Htop]. apply Z.leb_le in Htop.
    pose proof (page_round_up_Z_nonneg len ltac:(lia)) as Hn0. unfold mmap_len in Htop.
    unfold is_err, TWO64. apply Z.ltb_ge. lia.
Qed.

(** The anonymous PROT_NONE mmap event (metadata areas). *)
Lemma ev_mmap_none_nonerr : forall L s0 mo len tr z s1 mo1,
  KL L (ps_brk s0) mo -> 0 < len < 2^63 ->
  (exists a : word, RefNodes.grant_ok_na (Z_to_bv 64 0) mo a (page_round_up_Z len) = true) ->
  tpath nstep (ev_step (ld_atop L) (EMmap 0 len PROT_NONE MAPF) s0) mo tr (Ok (z, s1)) mo1 ->
  is_err z = false.
Proof.
  intros L s0 mo len tr z s1 mo1 HK Hlen [a Hg] Hp.
  unfold ev_step in Hp. change (negb (Z.land MAPF MAP_FIXED_Z =? 0)) with false in Hp.
  change (PROT_NONE =? 0) with true in Hp. cbv iota in Hp.
  apply tpath_mbind_inv in Hp as [[_ Hu] | (tr1 & x & s2 & mo2 & tr2 & H1 & H2 & _)]; [discriminate|].
  apply tpath_msys_inv in H1 as (rsp & Hst & Hr).
  destruct (dec_mmap_none (ld_atop L) len [] rsp) as [x'|] eqn:Ed; [|discriminate]. injection Hr as <- <-.
  apply tpath_mret_inv in H2 as (Hz & _ & _). inversion Hz; subst.
  pose proof (nstep_mmap_none_grant len mo a Hlen Hg) as Hgs. cbv zeta in Hgs.
  assert (Hne : errno_ret_in mmap_errnos (eff_ret rsp) = false).
  { apply (nstep_mmap_nonrefusal _ _ _ _ _ _ _ _ _ _ _ Hst Hgs). cbn [eff_ret].
    apply (RefNodes.grant_na_not_errno (Z_to_bv 64 0) mo a (page_round_up_Z len)); [|exact Hg].
    apply page_round_up_Z_nonneg; lia. }
  pose proof (kl_atop _ _ _ HK) as Hat. pose proof (alloc_top_lt64 (m_vmmaps mo)) as Hcl.
  destruct (nstep_dec_mmap_none (ld_atop L) len [] mo rsp _ _ ltac:(lia)
              ltac:(unfold mmap_len; pose proof (AllocSim.page_round_up_Z_bounds len ltac:(lia)); unfold page_size in *; lia)
              (Forall_nil _) ltac:(cbv zeta; rewrite Hat; lia) Hst) as (_ & _ & x'' & Ed' & Hx).
  rewrite Ed in Ed'. injection Ed' as <-.
  destruct x as [e|xa].
  - exfalso. destruct Hx as [-> _]. rewrite (dec_mmap_none_err_ret _ _ _ _ _ Ed), errno_ret_ENOMEM_mmap in Hne. discriminate.
  - destruct Hx as (Hok & _). unfold mmap_addr_ok in Hok.
    apply andb_prop in Hok as [Hok _]. apply andb_prop in Hok as [_ Htop]. apply Z.leb_le in Htop.
    pose proof (page_round_up_Z_nonneg len ltac:(lia)) as Hn0. unfold mmap_len in Htop.
    unfold is_err, TWO64. apply Z.ltb_ge. lia.
Qed.

(** The metadata-page mprotect: page-aligned, so its only errno is the refusal ENOMEM. *)
Lemma nstep_mprotect_rgerr_refusal : forall addr mo rsp mo' evs e,
  0 < addr -> addr + PGSZ < 2^64 -> addr mod 4096 = 0 ->
  nstep (NMprotect addr PGSZ PROT_RW) mo rsp mo' evs ->
  dec_mprotect addr PGSZ rsp = Some (RgErr e) ->
  errno_ret_in mprotect_errnos (eff_ret rsp) = true.
Proof.
  ltac2:(KReplay.run1z (kr_t_MrNonNull ()) [] "#&Dtp%1p%2p%3p%4p%5p'2g0000S10g000NS11g001DS12Q!s1$2eS13g003ES14O1Q!sN$4;S15g004WS16f5O2Q!s5$55S17f6g005RS18O2g0075g007RS19g0080S1:g008US1;O1O1S1<Q19Q1:!s%4!sE$O1S1=!s/'>O1S1?O2S1@!t$$9:S1A!t^%9TS1Bf7!sq:>!sh%!s$'S1CO2Q16O3g00:4S1Dg00;VS1Ef8Q18g00=9S1FO3f7f6f5f4O5Q1Ag00>_S1Gg00?AS1HO1g00@jS1If9Q18f7!su$BTS1JQ1Hg00C6S1Kf4O1O2O3Q10!s%'1Q!vy$Q13Q14!sl$D_S1LQ1DQ1E!t?&3f3f2f1f0O5Q1L!tL%E:S1Mg00FDS1Ng00GRS1Og00H8S1P!u[$S1Qf7O2S1RQ1OQ1Qf6O2S1S!s3&5O2S1Tf3f4O5g00HVS1Uf2f!tm$g00I`S1Vg00J9S1Wg00K:S1Xg00LgS1Y!vw%g00NNS1Z!vy-Z!s%$;!w#1O1S1[g00O3S1\g00OSS1]Q1QO1S1^Q1RQ1\Q1^Q1S!s/'Tg00P6S1_Q1^O1S1`O3!s$$2f4f3O!va$pB1!zd$a!v-%Q1MQ1N!si$T!uV&4O2S1bf2f3O5Q1U!v\$!w@$VQ1WQ1XQ1YQ1[!tJ5!s/'bQ!tF-3f2!tF%!w]&!xx$O3f4!w_%O5S1c!ta%Q1c!ta1!t[$8O2S1d!ub$Sf4f5!ta%3f2!ta>d!s/'!v?/!ta,5f4!v%/g00PV!yE%!yC+7f1n2111000010120!s#%i203evspB0120i213mo'!s3$1i223eff!s3$2i232mo!s2$3i244prot!s4$4i253len!s3$5i264addr!s4$6!{?=Q1apB1120!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6f0f;Q18Q1Ff:f9f8f7f2O8!vw6;O2S1e!s3%Q1!w,$f!s4'FO2S1gf9f:!w5%8f7!w5>e!s/'f!s/'g!w5&S1h!w8$:f9!xs'!tV4<O2S1i!sc$gf:f;!t@%9f8!t@>iQ!t#&;f:O!v@$Ag00RES1jg00ReS1kg00SmS1lg00U5S1mf;O1O2g00UkS1nO3f0!tW3>O2!tT&<f=!tT%;f:!tT>!s\$?O2!t['>f=O!#46$VK!t'3A!t'+0f@!t'%>f=!t'%AQ1GQ1HO1Q1IfBQ18f1O3Q1JQ1HQ1Kf=!#5O&AQ1jQ1kQ1lQ1mf2!vn%nO3i272Hd!xm$7i281H!s1$8f>!tt$3g00WIS1o!s4%Q1]Q1PQ!#8[&O2S1pO1S1q!sB$!sK%^O2S1rO1S1sQ1s!si&iS1tO1!sL+g00XaO2S1uO1S1v!uf3L!uf'g00Y@S1w!|m06fK!uz%IfH!uz6M!{#$w!}J/O6!v1/H!v1'kQ1lf7O2Q!xg$Z>S1xQ1jf0O2S1y!vP/f8O2f0O3!s7$!s=-:O2S1z!s@%AQ1jf1!vq&94Herr!vh$9f1!sZ09O2S1{!sN$Q!t>$Q1nO2S1|!~#$9!sR'{g00ZXS1}O3g00[8S1~!sA'}!sc$g00[WS20!#<h$\3S21!}4$!v_$QO2S22O2!~o$!vz%jQ1Mg00\]S23g00];S24Q1Bf0g00]XS25!#<{$2!zA$^PS26Q1wf;!~f+6O6S27g00_ZS28g00`RS29O1fQQ1_Q14O1O4S2:!t7+aGS2;Q1fO1S2<Q26Q27!#3#&6O2S2=!s_1>!s_+bAS2?g00b^S2@Q17!tp$cWS2AQ!uY&fO2S2BO1S2CO2O2!t'&!tc$dUS2D!tc3E!t&%Q!uo$eJQ1gO1O1S2Fg00fUS2G!sF/g_S2Hg00hYS2Ig00iUS2JfQ!v5$jLS2Kg00kCS2LfQ!{i%!w9&RO2S2M!uY&2CO2S2NO3O1Q!t,'g00l:S2Og00lXS2Pg00mSS2QQ!sq'S2RQ2MQ2NO3Q!sE$nMS2S!sE+!sB'S2TO2!|X$pQ1Mf:!s1$rQ1Mf8!s1$tQ1Mf7!s1$uQ1Mf6!uT&!z=%;!sb&!sW$9Q1U!vI-2S2Ug00oCS2Vi2:2zsi2;1pi2<1ln10112:0002002012;12<!vV'OQ2Og010MS2WfQ!u;,;!#66&11XS2Xf9Q1\Q1rg012^S2Y!#35$!sU&4!tU$rO1S2ZO3!xF$1Ug013>S2[!s{-!t{+Q2Vn01!#<I$20100!s4-001Q2Vi2=;eff_copyins!u9%=!sU%!u9+2Vi2>:!sM&iesi2?2m0!sR%>!sR,?!sR'@!sR$unmap!sx&@!sx6A!sL$write!sL&A!sL2!vY,TQ2HQ!xj,!xK:9!xVK!w<%Q2U!v?1000Q2V!uz/!x5,!s>'>!s>,?!s>/@!sV4i2B9eff_zero!uW&B!u}4!uo92G!w}<101!x31!s41S2\!sE?!xn21UfOfNO2S2]O3i2C1zpB012Cf4fQg014JS2^!s0$64Q1<Q1?O2S2_Q15Q16Q1<O2S2`g016\S2a!s9$?O2!sD'@!#G0'2b!s/'cQ!sN&!sa$dg0178S2eg017T!t/%f1O3pB0000i2D2Ha!t^$DS2fQ2dQ2e!sf'!t'+pB1!sF$gg0188S2hfSQ1CO2!sO%fS!s0'!s;$S2i!s4'BfU!s9$!sn-000f2Q1xg018ig019O!ty'O2Q2`eO1S2jQ2bQ10Q1_g01:0S2k!#=H$2kO1g01:\S2lQ10f!~0%;:S2mQ10!sB$;XS2ng01<<S2o!s;'<gS2pg01=FS2qQ2qg01=fS2rg01>FS2sQ!sQ&Q2pQ!sG$Q!sB%jS2tQ10g01?US2u!s1%@8S2v!tl$;O2S2wg01@[S2x!s9$!uu$yO3g01A>S2zg01AeQ10Q!sF&<O2Q1QO3S2{O4g01BHS2|O7g01BhS2}Q2qO1Q2n!t_7Q!tv9Q!tq$!t-'6O2S2~Q2zQ2wO4Q2|O7Q!s}&g01CJS30!t&V~g01CnS31!s|/!sX@w!tQ${!sS&O7O8O8g01DU!s[,rO2S32g01E7f!y%$|!#?=$g01Eif0f2!#DE%dg01FU!uT%f1O3O4S33i2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x1!{N$H!sr$5Q17f!wx%!{O$!|_%f!#IS%!{>%!tQ$5f!sG%!{&1!{x$Hf0fVfOfPO3i2I7__arith!tA$Ii2J6__sat2!s6$Ji2K!s6%0!s6$Ki2L!s6%1!s6$L!sL%!tJ,Q!tJ%Q!tJ&eO2O6!#Ax-Q23Q!#An$QQ!#Ai,Q!#Ad$!#Ab'f5O6S34Q28Q29O1fP!#?u+!sn'<Q26Q34Q2=!sD7?Q!#A2$!#?1$!#@r$!sv&D!sv9FQ!#@V,Q2HQ2IQ2JfPO1Q2KQ2LfP!#@=%22Q!#@$1Q2OQ2PQ!#?q$!sM$S35!sN'!s@$S!s@+!s='S36!#:G-!#:<,7!#:<+6!#:<+5!#?l&z!#:f/U!uA-2S37!#9+'!#?P=Q2WfP!tm,;f:!uN%Xf8!#?F$Q!#?A+!sK$4Q!#?9,Q2[!sd-!#?4M!#>}:!#>i:!#>[:!#>MA36Q2HQ!wF,!w+:8!w7K!v>%Q!vy%!#>Mz!#>@~!#>@-!#>=PNfMO2O3Q20Q10Q25!#L|1!~&,Sf0!~%3<!#Li+O6S38!~%+R!#Jx,39!~+18Q2=!sG/!~+3S!~+/8!~++R!~+LR!~++R!#KC/SO2S3:!~6@!sW$S3;Q!sN&!~6,!s@$!s='S3<!z0/;!#EW2t!z;,u!z;&!~6%kQ1lf!sb'!sW$:Q1U!uR-2S3=!~=KR!tt,;f<!~=':!~=3!sK%!~=4!sd,!~=~!~=[<!~=$!wM+!w3::!w>K!v>%Q!vy%!~=~!~=~!~=IS3>!~@5PfOO2S3?O3!#IR%0Q1Cg01G4!#=M:R!#?b%!~J&:!}w->!}e3R!}e+EQ!#KAO2]!#3|'1B!#I'&!#4'6f0!#3|0=!#3~+O6S3@!#3|'S!#?#:@Q2=!sD7!u:'T!#3y-@!#3y'!sX-S3A!#3|AS!#3|'S!#a+%3B!#4#%TO2S3C!#4#?!sZ$S3DQ!sN&!#4#+!s@&E!s@'S3F!{u/<!{u3t!{u,u!{u&!#4&,=O2S3G!sZ,;Q1U!u^-2S3H!#4,:S3I!#402S!t},;!#ds$Q2Xf;!#403C!#407!sd,!#40~!#40YFQ2HQ!wV,!w9:;!wDK!v>%Q!v|%!#40~!#40KS3J!#?J~!#?J/QfPO2S3K!#40-6fK!#4,86!~L'39Q!#4}33?!#@9+B!#343!~-'UQ2Af0O1!~2'1wf>!#3=+O6!~@+T!#?;KT!~=+T!#?;/UO2S3L!#cX&!tD&S3M!~I=!sf$S3NQ3LQ3M!~I/!s@$!s='S3O!z3/=!z33t!z3,u!z3&!~F->!#?J-<Q1U!ua-2S3P!~C;!~@3T!tt,;f>!~@'<!~@4!sK$!~@4!sd,!~@:0!~@~!~@CO!~@$!wM+!w3:<!w>K!v>%Q!vy%!~@~!~@M!~=lQ1UfRfQO2!}v/8Q2^!s+$_Q2cQ2fQ2gQ2hfV!#_c-VO2Q!#_X-X!#_X5Q!#_9%_Q!#_11HcS3Q!#Z/%!#_&$Q!#[hXQ31Q2y!#[cHy!#[c1Q32Q33!#Zi$!#Z]$!#ZT$Q1LQ2iQ15Q1C!#XU%f!#Y4$I!#X|$!#Y@$!#Y67Q18O!#Zr$8!#Y8<!#@%,AQ18!#4z%!#?l=3BQ3C!#46'!sY&S3R!#476!#:v$3R!#4'$!#?B$3RO3S3S!#?BW3GQ!#>[9!t2%!#>[A3R!#>[9!sd$!#3A~!#3AYS!#>[+!w#$2Q!#<;mQ3KO3g01I!xZ$!#:r,18O2O2S3TQ1}Q!$-F%!$'r$jQ2?!$2b$Q1}O3Q15f1f!sR$U!$1o&5f0!#aw$!sU'2!s5%}O3!#kb%3VQ3U!sF,3!#bA$!sF+g01I]!t3%f0n20!u&'!$10,M1y!~~$Mi2N1x!s1$N!tw&3VpB112M!s+$Nf0!uK&V!$/=$3W!#3M2X!#3M-X!#3M1Z!#3M=!v5%!#3S3J=!~=$lQ10f2O2f1Q!#3b%O4!#3d'!#iRWuQ!#gz%!#k>$!$=c%2O3!#3O/S3X!#ib&Q3XO8!#3]:!#g'$i2O4__x2!s4$O!uJ'!#g<$!w|%!#g;&7!xV%!#ou2!$,u$Of0Q18f[fTO3!#4IB5Q3WQ2@O2eO3i2P2H!#4{$PO4!$&/+3T!zV$J[S3Y!zY,3WO2!sG$!#4l+f0!#BS%@f?!#BW&!#BS,V!#BSKV!#BS'V!#BS/WO2S3ZQ1fO3S3[!#BG:!sZ$S3\Q!sQ&!#BG+!s@$!s='S3]!#5K-?!#5K+=!#5K+<!#5K+;!t9&!#BG$@!#BG->Q1U!uU-2S3^Q!#BGIV!tt,;f@!#6+&>!#6+3!sK$!#6+3!sd,!#6+~!#6+Y]Q2HQ!wM,!w3:>!w>K!v>%Q!vy%!uX0Q!#BG~!#BG~!#BG-TfSO2O3i2Q1b!~_$Qf1Q1}f0!#>`2!|B:U!|B+U!|B0VO2S3_!wH%!|?:!sW$S3`Q!sN&!|?,!s@$!s='S3a!x2/!x#-<!x#,;!x#,:!|?0?!|?/=Q1UfU!|?/b!|?KU!tt,;f?!|?'=!|?4_!|?8!sd,!|?~!|?[a!|?$!wM+!w3:=!w>K!v>%Q!vy%!|?~!|?~!|?,Q1UfSfRO2O3Q3[!uX$j!#VD1f0!{G;X!{G%c!{y&YO2S3d!{Q2!sJ$Q!s=&S3eO2S3f!wG,A!w<,?!w<,>!w<,=!{T0B!{T/@Q1UfX!{T/g!{TKX!t`'Q2;fB!{T'@!{T4d!{T8!sd,!{T~!{T[e!{T$c!tq'!{T/A!vZ0!w>I!v>%Q!vy%!{T~!{TzQ1UfV!#\D$hO3g01K9S3i!$JM%!#j;31n!{Q;W!{Q%j!{Q&XO2S3k!{Q2!sJ$Q!s=&S3l!wA/!w6->!w6,=!w6,<!{N0A!{N/?Q1UfW!{N/m!{NKW!t]'Q2;fA!{N'?!{N4k!{N8!sd,!{N~!{N[l!{N$j!tq'!w3:?!w>K!v>%Q!vy%!{N~!{NlS3n!{Q5U!#p'$oO3Q3f!#7t4f0!vC,C!v8,A!v8,@!v8,?!zP0D!zP/BQ1UfZ!zP/p!zPKZ!|P&[O2S3q!zZ+D!zZ'B!zZ4q!zZ8Z!s?&!zZ~!zZ:S3r!z]E!~s+Z!~s%!u`'H!#3V%!s=0O2S3s!w`8B!wkK!va%Q!wN%!z}~!z}lQ1UfX!#Q0$tO3Q!#7:4!v+'!uy-@!uy,?!uy,>!zf0C!zf/AQ1UfY!zf/u!zfKY!zf&ZO2S3v!zf+C!zf'A!zf4v!zf8Y!s?&!#6B~!#6BRUfW!#L-$wO3!w/'!w;10!zA3t!zA,u!wQ&!w;-E!w;/CQ1Uf[!w;/x!w;K[!w;&\O2S3y!w;+E!w;'C!w;4y!w;8[!s?&!w;~!w;VY!#>u$zO!$a42]!$a4%Ff1fDfCfBfA!$a40XO!#^B$!|4&7!|:&C!w}&3rQ!|S$!s|1\!s|&E!u{$pO1S3{!t'%f@!t,1W!t,&!x1&!xy+r!xy,t!#4G+u!y+&!xn-G!xn/EQ1Uf]!xn/|!xnK]!xn&^O2S3}!xn+G!xn'E!xn4}!xn8]!s?&!xn~!xn;1Uf[!#3;$~!wX4_!wX&HQ3{!x['!wP1Z!vO$40!xZ=!wS+B!wS,A!wS0F!wS/DQ1Uf\!wS-41!wSK\!wS&]O2S42!wS+F!wS'D!wS3!sK%!wS4\!s?&!wS~1UfZfYO2S43!w;4^!w;&GQ3{fEQ2ZfCfB!w<1Y!v8%4!{i&t!w130!w1,D!w10I!w1/GQ1Uf_!w1/5!w1K_!w1&`O2S46!w1+I!w1'G!w146!w18_!s?&!w1~1Uf]f\O2S47!w14a!w1&JQ3{fHQ2Zf1fE!w11\!v8%8!{G5D!w<-u!#3t%!w1-H!w1/FQ1Uf^!w1/9!w1K!$tt&_O2S4:!w1+H!w1'F!w14:!w18!s?'!w1f1Uf\f[O2S4;!vq4`!vq&IQ3{fGQ2!#HC$tO1fD!vw1[!u~%<!{&&u!vl30!vl0K!vl/IQ1Ufa!vl/!$FrKa!vl&bO2S4>!vl+K!vl'I!vl4>!vl8a!s?&!vli_f^O2S4?!vl4c!vl&LQ3{fJ!vl/!$vm1^!u~%@!ze5E!#Mf-!vl&J!vl/HQ1Uf`!vl/A!vlK`!vl&aO2S4B!vl+J!vl'H!vl4B!vl8`!s?&!vlN1Uf^!#88$C!vT4b!vT&KQ3{fI!vT-!s-$uO1S4!zK2]!uo%EO!$8k$!$y=&LO!#u15!vW+KQ1Ufc!vW/F!vWK!#b`&dO2S4G!vW+M!vW'K!vW4G!vW1S4H!vZ&c!sB&!vZQa!#7a$I!$1H%!#mz%B!#mz2!t~'b!t~&cO2S4J!t~+L!t~'J!t~4J!xW8b!s?&!t{?!zM$!#5E$KO3Q4H!t[$!$~i&!ta+d!ta&eO2S4L!ta+N!ta'L!ta4L!ta1!%#R0!s~+!%00%fgO2S4M!s~+P!s~'N!s~4M!s~7!yI-1!us&g!t$&hO2S4N!u}Ge!y7%O!#P~,i2R1E!s1$R!%%&'!u2+!%2J%ffO2S4P!u2+O!u2'M!u24P!ym3Q!%%k%!u6%!u-$f!uY&!t|/1Ufd!x|%R!#c+$VS4S!tT&gQ!uT'2;fQ!|$%TQ2XfO!tM4N!tM/S4U!%/}$!$-S&4T!t[,jQ4U!s4$O2!$-t,!t>$h!ul&iO2S4V!tH+R!tw%!sg,2XfP!tP4V!tP/!sT%3i!#U'%!t/'!#ds&kO!#E++T!t+6S!t+3!s]%lO2!t354SQ2Wfl!sI&m!t$&S4WQ2;fVO1!v$2W!t90!sH$!v+5Wfm!sv&n!tx'!s\1W!s\&!uY0Wfo!s\&p!s\9Z!s\'!%32%!t>+X!$3:&!sU'sf2!$v}$1000S4X!s;&1!%13+Q2X!$3@&nO3S4Y!$14%4Y!sR&3f2!$38,L9!$38%1!$388S2l!$/L$Si2T2l!$ok$T!tw&4X!|6$S!s+$Tf0fZ!wf9s!wf/S4Zf6!uE+ZQ4ZO3Q3Y!sy$!sc7t!sc1[!sO$!#:+/u!#:+%^Q3{f0!#:+-!#9|2pO!#S<2012:!su2t!su&]Q3{Q4[!sv?o!sv&!t~&!w~&g01MBS4\Q1Q!w`'!x-'^!x-1]!s;&!x-/!s^%!sM$!x1&^!x1'^!sU&!x11Mo!t7+!x49!#9w$i2U1!$}B$US4_!}T']!v#$Q!s+$US4`f0f_Q2=f4!u#+_Q2=!wh&^Q2=!s_$!vN0x!vN&0Q3{!x19x!x1/!vn?sO!%==3!$;K'!w{'9S4!%CQ$7i2V1!%D#$V!ta2w!ta%Q2=!tb<w!tbKr!tb5Q2=!tc&S4b!#8k&4!%7>%!sB%6O2S4c!x;%!t@&yO2S4dQ4dO3O2!s@'!#;S%g01Nd!$Dt&3O!#AK$j!uL0j!s1'f0!tk%g01PJS4eQ1n!#8Q$fQ2}!sH$!#;-2!uA'v!sN%g!{h-!#4T%!t3&4f!sS,u!sS%h!#C8%!sH-!t`'GQ1Hp-0f0!s-+3iQ2ei2W1ei2X7changedn0112V00021012W1012XQ3ii2Y1o!#CR$Y!sC'V00i2Z2e!zq%ZS4ig01R3S4jQ4gf0O6Q3iQ1~Q3if0O2S4k!$;J$!sT$7!u?/!v#&Q!u53!s>'!u:6!u2$!t^0!|K,ZS4lQ!tS0!tI1!uY$Q!w7'f2O!$}-$Q!sD$9!sJ%f`f0f2fVO8i2[2E!sH%[!sl/f[f0fAO7i2\2E!$~8$\!sF-[i2]2_H!s2$!$Cn%!~L0!u#+212R!sL$\!s+$R!sR+1!sR>8!sR%!#43&Q!$E~%AQ1MQ2VQ4RO3S4m!vj$!s7$1MQ1M!vX-!x@$^1ci2_1m!v-$^00032012_!#48%!vi'n!vi$O!vi8!tU&!vo&1020101!%'W$!t{'!vw%2!sR'!#7k$8Q1uQ!%Gi'2VQ1Ufb!#MM$oO3S4p!#3$1f!#4c%OQ3{fM!#L0/\Q1u!#6~$S4q!~j1a!{z%r!yk&!v8%!uE%Rf1!y07!tk%i2`2ci!s2$`!s+$;!wZ&!z,$<!u^%21!#L9$!sA%!uR1t!#\i$O1!wX-KO3S4!#;R2d!uN&MQ3{fK!uN$\Q1t!uF'tfH!uH1_!uH%u!uH6o!uH3S4v!uK1a2c!%Tv$!#9N$_!uK:_!uK:r!#=a&!tD%CO3S4w!uF2!#Px11\Q1r!uC'xfGfF!uE$!#Pf'!u6/K!wXAb2u!u3%b!wXXpQ1q!u3-!#ZF>1\Q1p!u''yfGfFfE!#ZK%4<!#4N0!#^q/!s^%3f2O3S4zfH!s`%!s^%!#4=$8!#4=8!uY'c2w!uY%c!uYE0f=!uY&8!uM&!#QX+!#zX&Y!#zA$!#uR&!#zX&!s=0O!$&T,!#zJ3!#wZE!#vP$Q!#w=$!#:f0!#Z~00!#bw902!#zU~0100Q3wO3Q3s!#=;,!$&+5E!uh,D!s1,C!us,!#ku5!#jk$Q!#kX$!us~!us5S4{!uvM43!#}6?!ue4!#y+E!#wz$Q!#xg$!xe~!xeN!#w=$!#{RA!xT4!#um:!#tc$Q!#uP$!uW~!uWO!#t>=f1!#4T$!#t=%!#t-6!#c~&4{Q!#psC!#zc$!sq%!#pc&!#yN9!#l=&!vj'E!vj,D!vj,IO1Q!#p\$!vj~!vj6!#oJB1!#7K-!#o:5F!uk3E!u`,D!u`,C!u`,HO1Q!#o3$!u`y!#myAQ2Z!#:N2!x'>!u>$G!u>,F!u>,KO1Q4!%1V}!#lKA!#t&$HfG!u>%!#l65G!uI-t!zC,u!wl&!u>'JO1Q!#l/$!u>a!#juAQ2ZQ2Z!#@p01!#z%AH!tt,MO1Q!#jL$!ttbI!tt4e!tt&N!tt,1fI!#E,0`O!$,u7H!u3-u!yA&!u$'LO1Q1Ufb!#f0>!u4;4K!tt4!#G/-!tt%!#r8'!#G%$4uO!#uoA!#fW$Q1Ufe!tcW1Ufcfb!%ka5g!ti&P!ti5!#s{1b!#Hl$|!vh5I!u''!tx'N!tx%d!tx?4o!tZ4!#Lv-!tZ1!#XW&!#L\$;fPO!#W'$!#m>';fQO1!#lR1;fSO1!#kf7fj!#kQAh!#m#$}!#kQ/d2E!$jO$d!#kR+;fRO1!#_9+MQ1Ufi!#jX0g!#kg$~O3Q4_Q4`f0fUQ2=f!wR'^!s5$!#]l?n!v7&0!v7<!wl+i!{S&!#]-&pB!#]%5m!sv%!#]%%!swAh!sw'b!#J:/GQ1!s4+g01ROQ2=O1!s],0!uu%!#[o'Q4c!sC&4eQ1}!w@%!#[h6!z~%N0!#ZA&00Q4iQ4j!t%,jO1O2!#Mf7!#X+&Vf0f6fLO8!sB$d!#U%3d!x,2!#V\0~!#N~5}!#Uw=d!#Yh,100f0f3!#Uw%d!#Uw&!#Uq?ffe!}O6j!xb&S!wi6!#U`1e!wi&!u'5!#Q'=!s+$!#UWb4m!u+2h!u+&Q!u+,4tfL!t~1c!t~-!sa,i!sa&R!ug-\Q1t!#Q'$fM!#Pz,!sp+d!xy$0!u\B!#Uh]!#ZJ?!uT$xfKfJ!#4K,0!#6\>!#V1$!uG%LfK!uI-4|!u=D!#UrX!u=%!#Z9>Q4xfJfI!#:%-!#YS0!s+$:!tLXpQ1qQ!#Y?=4yfI!#VK$!#?@+!va1!#An+4z!tu%!#Am&!vV%@!vVD!#VoG?!#Vo12G!#N2$!|b&GQ!#bB0!#ew$0!#b8=50!tm$3!#3?8!#b2/0f1!#e{/!sD11!sD3!#:m-Q23Q1}!$`e$!$Y$33o!u7/!t_%3h!t_F!tA0!#cc$!sP%!s2+!s+0!vY&9!#hH/1f0!sj&9!sp%!#6r%!#ns$1mQ1w!&>D&!{w$6O!#xv&e!x04!#4U$!}}%!{l%:!xH-V!&,a0i2e1si2f7eff_ret!td$e01016112f12A12B12@12>12=f1f6!u6&]!t@%!y>&!&8<&!#hp28!y|5i2g3Hal!s3$gi2h3Hh!#e6$h!s+$D!s+$W!s+$!y4%1i2i3rsp!s3$!sQ%!$0h$6o").
Qed.

(** The metadata-page mprotect event: beside the success every filtered answer is 0. *)
Lemma ev_mprotect_zero : forall L s0 mo a C U tr z s1 mo1,
  KL L (ps_brk s0) mo -> event_pre L (EMprotect a PGSZ PROT_RW) -> acc C U mo -> U <= vm_limit (m_vmmaps mo) ->
  tpath nstep (ev_step (ld_atop L) (EMprotect a PGSZ PROT_RW) s0) mo tr (Ok (z, s1)) mo1 ->
  z = 0.
Proof.
  intros L s0 mo a0 C U tr z s1 mo1 HK Hpre HA HU Hp.
  cbn [event_pre] in Hpre. destruct Hpre as (Hq & _ & _ & b & l & k & Hin & -> & Hk2).
  pose proof (KL_atop_lt _ _ _ HK) as HKat.
  rewrite round_up_pg_eq in Hk2. fold (mmap_len l) in Hk2.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & Ak & Ak1 & A5 & A6 & Ana).
  pose proof (went_In_bounds _ _ _ b l HK (or_intror (ex_intro _ k Hin))) as (_ & B2 & _ & _ & B5 & B6).
  set (a := b + (1 + k) * PGSZ) in *. set (nb := mmap_len l) in *. set (h := m_vmmaps mo) in *.
  set (aw := Z_to_bv 64 a). set (nw := Z_to_bv 64 PGSZ).
  assert (Hab : b + PGSZ <= a /\ a + PGSZ <= b + nb) by (subst a; unfold PGSZ in *; nia).
  assert (Ua : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; unfold PGSZ in *; lia).
  assert (Un : bv_unsigned nw = PGSZ) by (subst nw; apply unsigned_lit; unfold PGSZ; lia).
  assert (Hamod : a mod 4096 = 0). { subst a. unfold PGSZ in *. rewrite Z.add_mod, A3, Z.mod_mul by lia. reflexivity. }
  assert (Hcn : map_contains (vm_noaccess h) aw nw = true).
  { destruct (Ana (1 + k) ltac:(lia) ltac:(lia)) as (e & He & Hel & Heh). unfold map_contains. apply existsb_exists. exists e. split; [exact He|].
    rewrite Ua, Un. unfold elo, ehi in Hel, Heh. subst a. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
  assert (Hcm : map_contains (vm_maps h) aw nw = true).
  { unfold map_contains. apply existsb_exists. exists (went b nb). split; [exact A5|]. rewrite Ua, Un. unfold elo, ehi in B5, B6. rewrite B5.
    replace (bv_unsigned (fst (went b nb)) + bv_unsigned (snd (went b nb))) with (b + nb) by (symmetry; exact B6).
    rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
  assert (Hrng : 0 < a < 2 ^ 63) by (unfold PGSZ in *; lia).
  (* a worker port727 (): nstep_mprotect_rw_grant's vDSO premise, proved as Mr/MrFeasFirst's
     ev_grant_mprotect_path (its twin here) proves it: the page lies in a mapped entry, every mapped entry is free of
     the reserved ledger (kl_mres), and the pair is in that ledger (kl_vin). *)
  assert (Hvd : region_free (vdso_reserved (m_kernel mo) (vdso_top h)) aw nw = true).
  { apply region_free_sep. intros y Hy.
    pose proof (region_free_disj _ _ _ y (kl_mres _ _ _ HK _ A5) (kl_vin _ _ _ HK _ Hy)) as D.
    unfold elo, ehi in B5, B6, D |- *. rewrite Ua, Un. lia. }
  pose proof (nstep_mprotect_rw_grant a mo Hrng Hamod Hcn Hcm (mapped_le_of_acc C U mo HA HU) Hvd) as Hgs.
  unfold ev_step in Hp.
  apply tpath_mbind_inv in Hp as [[_ Hu] | (tr1 & x & s2 & mo2 & tr2 & H1 & H2 & _)]; [discriminate|].
  apply tpath_msys_inv in H1 as (rsp & Hst & Hr).
  destruct (dec_mprotect_rw a PGSZ rsp) as [x'|] eqn:Ed; [|discriminate]. injection Hr as <- <-.
  apply tpath_mret_inv in H2 as (Hz & _ & _). inversion Hz; subst.
  assert (Hne : errno_ret_in mprotect_errnos (eff_ret rsp) = false).
  { apply (nstep_mprotect_nonrefusal _ _ _ _ _ _ _ _ _ _ Hst Hgs). reflexivity. }
  unfold dec_mprotect_rw in Ed. revert Ed.
  destruct (dec_mprotect a PGSZ rsp) as [[e|[|]]|] eqn:Ed2; intros Ed; try discriminate.
  - exfalso.
    rewrite (nstep_mprotect_rgerr_refusal a mo rsp _ _ e ltac:(lia) ltac:(unfold PGSZ in *; lia) Hamod Hst Ed2) in Hne.
    discriminate.
  - injection Ed as <-. reflexivity.
Qed.

(* -------------------------------------------------------------------------
   The tree walks: every filtered path through the embedded malloc tree
   ------------------------------------------------------------------------- *)

Definition okres {R} (P : R -> Prop) (r : exc (R * PState)) : Prop :=
  match r with Ok (x, _) => P x | Unr => True end.

(** Metadata ready ([gone]): one anonymous read-write mmap, granted where [grantable] holds. *)
Lemma membed_gone_tpaths : forall {R} (t : stree ev Z R) (Post : mled -> R -> Prop) (P : R -> Prop)
    (G : PState -> Model -> Prop) B al L s0 mo,
  frame_ok G -> ctree_ok L t Post -> KL L (ps_brk s0) mo -> G s0 mo -> gone B al P t ->
  (al = true -> grantable B mo) -> B < 2^63 ->
  tpaths (membed (ld_atop L) t s0) mo (okres P).
Proof.
  intros R t. induction t as [r|e k IH]; intros Post P G B al L s0 mo HG Hok HK HGs Hgo Hgr HB tr r' mo' Hp.
  - cbn [membed] in Hp. apply tpath_mret_inv in Hp as (-> & _ & _). exact Hgo.
  - cbn [membed] in Hp. apply tpath_mbind_inv in Hp as [[_ ->] | (tr1 & z & s1 & mo1 & tr2 & H1 & H2 & _)]; [exact I|].
    cbn [ctree_ok] in Hok. destruct Hok as [Hpre Hk].
    destruct e as [req|addr len prot flags|addr len|addr len prot|? ? ?|?]; cbn [gone] in Hgo; try contradiction.
    + destruct Hgo as (-> & -> & -> & -> & Hlen & Hkz).
      pose proof (ev_mmap_rw_nonerr L s0 mo len tr1 z s1 mo1 HK ltac:(lia) (Hgr eq_refl len Hlen) H1) as Hz.
      pose proof (ev_step_spec L _ G s0 HG Hpre s0 mo (conj eq_refl (conj HK HGs))) as Hspec.
      unfold etwf in Hspec. pose proof (twf_tpath _ _ _ _ _ _ Hspec H1) as Hpost. cbn [fst snd] in Hpost.
      destruct Hpost as (Hans & HK1 & HG1 & _).
      rewrite <- (event_post_atop L (EMmap 0 len PROT_RW (MAP_PRIVATE + MAP_ANON)) z) in H2.
      exact (IH z Post P G B false (event_post L _ z) s1 mo1 HG (Hk z Hans) HK1 HG1 (Hkz z Hz) ltac:(discriminate) HB
               tr2 r' mo' H2).
Qed.

(** General ([gall]): every allocation granted where the [ucbg] budget leaves room. *)
Lemma membed_gall_tpaths : forall {R} (t : stree ev Z R) (Post : mled -> R -> Prop) (P : R -> Prop)
    (Q : R -> Z -> Z -> Prop) (G : PState -> Model -> Prop) lim L s0 mo kb C U,
  frame_ok G -> ctree_ok L t Post -> KL L (ps_brk s0) mo -> G s0 mo -> gall P t ->
  ucbg (budget lim) t kb C U Q -> J (limok lim) kb C U mo ->
  tpaths (membed (ld_atop L) t s0) mo (okres P).
Proof.
  intros R t. induction t as [r|e k IH]; intros Post P Q G lim L s0 mo kb C U HG Hok HK HGs Hga Hu HJ tr r' mo' Hp.
  - cbn [membed] in Hp. apply tpath_mret_inv in Hp as (-> & _ & _). exact Hga.
  - cbn [membed] in Hp. apply tpath_mbind_inv in Hp as [[_ ->] | (tr1 & z & s1 & mo1 & tr2 & H1 & H2 & _)]; [exact I|].
    cbn [ctree_ok] in Hok. destruct Hok as [Hpre Hk].
    assert (HX : ev_ok e kb /\ budget lim (C + ev_dc e) (U + ev_du e kb) /\
                 (forall z, ev_ans e kb z -> ucbg (budget lim) (k z) (ev_kb e kb) (C + ev_dc e) (U + ev_du e kb) Q)).
    { destruct e; cbn [event_pre] in Hpre; try contradiction; cbn [ucbg] in Hu; exact Hu. }
    destruct HX as (Hevok & HBud & Huz).
    pose proof HJ as (HA & HL & HKB).
    pose proof (ev_step_spec L e G s0 HG Hpre s0 mo (conj eq_refl (conj HK HGs))) as Hspec.
    unfold etwf in Hspec. pose proof (twf_tpath _ _ _ _ _ _ Hspec H1) as Hpost. cbn [fst snd] in Hpost.
    destruct Hpost as (Hans & HK1 & HG1 & _).
    pose proof (ev_step_J (limok lim) (limok_mm lim) (ld_atop L) e s0 kb C U Hevok) as HT. unfold tgenM in HT.
    pose proof (tgen_tpath _ _ _ _ _ _ _ HT HJ H1) as HJ1. cbv beta iota in HJ1. destruct HJ1 as [Hez HJ1].
    assert (Hgk : gall P (k z)).
    { destruct e as [req|addr len prot flags|addr len|addr len prot|? ? ?|?]; cbn [gall] in Hga.
      - exact (Hga z).
      - pose proof Hpre as Hpre0. cbn [event_pre] in Hpre0.
        destruct Hpre0 as [(Hq & -> & -> & Hprot & Hlen)|(cur & Hph & -> & -> & -> & ->)].
        + change (Z.land MAPF MAP_FIXED =? 0) with true in Hga. apply Hga.
          cbn [ev_ok ev_dc ev_du budget] in Hevok, HBud. destruct HBud as [HBc HBu]. unfold limok in HL. unfold LEN_MAX in Hlen.
          assert (HR : room len mo) by (eapply acc_room; [exact HA | lia | lia]).
          assert (Hr : 0 <= page_round_up_Z len <= len + 4095).
          { pose proof (AllocSim.page_round_up_Z_bounds len ltac:(lia)). unfold page_size in *. lia. }
          destruct Hprot as [-> | ->].
          * eapply ev_mmap_none_nonerr; [exact HK | | | exact H1]; [lia |].
            apply (mmap_none_grant_exists len len mo HR); lia.
          * eapply ev_mmap_rw_nonerr; [exact HK | | | exact H1]; [lia |].
            exact (room_grantable len mo ltac:(lia) ltac:(lia) HR len ltac:(lia)).
        + change (Z.land MAPFX MAP_FIXED =? 0) with false in Hga. exact (Hga z).
      - destruct Hga.
      - cbn [ev_dc ev_du budget] in HBud. destruct HBud as [HBc HBu]. unfold limok in HL.
        pose proof Hpre as Hpre0. cbn [event_pre] in Hpre0. destruct Hpre0 as (_ & -> & -> & _).
        rewrite (ev_mprotect_zero L s0 mo addr C U tr1 z s1 mo1 HK Hpre HA ltac:(lia) H1). exact Hga.
      - cbn [event_pre] in Hpre. contradiction.
      - cbn [event_pre] in Hpre. contradiction. }
    rewrite <- (event_post_atop L e z) in H2.
    exact (IH z Post P Q G lim (event_post L e z) s1 mo1 (ev_kb e kb) _ _ HG (Hk z Hans) HK1 HG1 Hgk (Huz z Hez) HJ1
             tr2 r' mo' H2).
Qed.

(* -------------------------------------------------------------------------
   raw_malloc: every filtered path returns a block
   ------------------------------------------------------------------------- *)

Lemma raw_malloc_tpaths : forall n s mo (Pm : mstate * option cptr -> Prop),
  (forall r, Pm r -> snd r <> None) ->
  tpaths (membed (s_atop (ps_m s)) (cmalloc (ps_m s) n) s) mo (okres Pm) ->
  tpaths (raw_malloc n s) mo (fun r => is_null r = false).
Proof.
  intros n s mo Pm HPm Hall tr r mo' Hp. unfold raw_malloc in Hp.
  apply tpath_mbind_inv in Hp as [[_ ->] | (tr1 & s0 & s1 & mo1 & tr2 & H1 & H2 & _)]; [reflexivity|].
  destruct (tpath_mret_inv s s mo _ _ _ H1) as (Hr & -> & ->). injection Hr as -> ->.
  cbv beta in H2.
  apply tpath_mbind_inv in H2 as [[_ ->] | (tr3 & [st' p] & s2 & mo2 & tr4 & H3 & H4 & _)]; [reflexivity|].
  pose proof (HPm _ (Hall tr3 (Ok ((st', p), s2)) mo2 H3)) as Hp3. cbn [snd] in Hp3.
  cbv beta iota in H4.
  apply tpath_mbind_inv in H4 as [[_ ->] | (tr5 & u & s3 & mo3 & tr6 & H5 & H6 & _)]; [reflexivity|].
  cbv beta in H6.
  apply tpath_mret_inv in H6 as (-> & _ & _). cbn. destruct p; [reflexivity | contradiction].
Qed.

Theorem raw_malloc_nonnull_gone : forall X (G : PState -> Model -> Prop) B n s mo,
  frame_ok G -> OWN X G s mo -> metaok_ps s -> grantable B mo ->
  0 <= n -> n + 20 <= B -> 2^24 <= B -> B < 2^62 ->
  tpaths (raw_malloc n s) mo (fun r => is_null r = false).
Proof.
  intros X G B n s mo HG [(L & Hcr & HK & _) [_ HGs]] Hmeta Hgr Hn HnB HB HB2.
  pose proof (cmalloc_contract_proof _ _ n Hcr Hn) as Hok.
  assert (Hov : size_overflows n = false) by (unfold size_overflows; apply Z.leb_gt; lia).
  apply (raw_malloc_tpaths n s mo (fun r => snd r <> None) (fun r H => H)).
  rewrite (creach_atop _ _ Hcr).
  exact (membed_gone_tpaths (cmalloc (ps_m s) n) _ (fun r => snd r <> None) G B true L s mo HG Hok HK HGs
           (cmalloc_gone B (ps_m s) n (Z.of_nat FUEL) Hmeta ltac:(lia) Hov Hn HnB HB) (fun _ => Hgr) ltac:(lia)).
Qed.

Theorem raw_malloc_nonnull_gall : forall X (G : PState -> Model -> Prop) lim n s mo kb C U
    (Q : mstate * option cptr -> Z -> Z -> Prop),
  frame_ok G -> OWN X G s mo -> 0 <= n -> size_overflows n = false ->
  ucbg (budget lim) (cmalloc (ps_m s) n) kb C U Q -> J (limok lim) kb C U mo ->
  tpaths (raw_malloc n s) mo (fun r => is_null r = false).
Proof.
  intros X G lim n s mo kb C U Q HG [(L & Hcr & HK & _) [_ HGs]] Hn Hov Hu HJ.
  pose proof (cmalloc_contract_proof _ _ n Hcr Hn) as Hok.
  apply (raw_malloc_tpaths n s mo (fun r => snd r <> None) (fun r H => H)).
  rewrite (creach_atop _ _ Hcr).
  exact (membed_gall_tpaths (cmalloc (ps_m s) n) _ (fun r => snd r <> None) Q G lim L s mo kb C U HG Hok HK HGs
           (cmalloc_gall (ps_m s) n Hov) Hu HJ).
Qed.

End NN.
