(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_facts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 6 of its 223 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc MallocCtrl KInv Monad Prog
  MI_Tree MI_Inv MI_Kit MI_Geom MI_WSlot MI_Sim MI_Contracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep MallocBlocks MallocTree MallocHINV Malloc_iface MallocFacts_inv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Drv_facts () := KReplay.lz_vm "#$+uI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!tY@Dbv_unsigned_in_rangeI!s~+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!uH>Z01!tVA;!tV-!t2>t!slA:bv_modulus!sk<3ad!t0=3mul!sC=pow!uZ@!wWH1I!si?!y,-!wB-2ex!s^/!s@0q00!s@29Datatypes4list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem3le4K!tAA2!sFB!x|B7Z_to_bvC!ui78eq_ind_r!sjBbv_wrapC4ELinuxProcessSemantics?!s<26BvBase=!tI$le_bytes!u=<3na!u\?!sE$1!y`<>pow_pos_nonneg!xH84True!}#>:pow!sf+!sJ&9micromega:ZM!s1';!s_%!xf$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!tLN2!s{K5!sOK7!tLN1!sR66VarMap1t!v88!sD,2!sD@1I!sD?!wf75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#3@<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#4u=!v>$!t8J5!t8E7!t8<6option!yl8!sk2!uHF5!y#<8B!w%&!sH6!|4-CZ!sT$Checker_sound!#:R9q!#:R3!v^-bool!#;43!sF31!tZA=!tZ0!sR6!|f&4fin!#>2<6modulo!sF<4of_N!sD<9mod_small!#:K76!#:K$!tK=shiftr!#?Z<div!#>o=N00!#;L@5bv_eq!t,<7div_mod!u283not!s`<=mod_pos_bou!uV>!sM$neg!sM25!we$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!}1D!#8D%4!{{>3Pol01!#CZ?3!#4mE7!~eI!#CH85False!x6C@!#AH%!#GK'K!|$@!#:j/!uxD2!sGC!u{G3!xr<?!{J%_div_pow2!yC=!sO&!s,%I!#F4h4Spec4Prog6PState!#G6k6M!s9$<!s,%Blocks5block!t/q:!s,%Tree3mem!t'j7!s|%P=R!s/%_iface5RHEAP!#K19x00!w[o!uU&6ms!w]%!#@e'7Sorting;Permutation!s2/!x0l!tU/5stripC!z3s4ps_!wys:!wy&Rep5rmrep!z-xHINV9HINV_fro!u9~<ref_reserved!wFt6ps_brk!#Ram4Step8rw_cells!t#n5Image5psegsI!s}nCells4cell00K!s~y4!s~z2!z5};rregions_wf!t4}9!}V$_ctx!t2}=!t2%globa!zOl!vP8!t6$area!t4~<!uD&roup!t5~!t5&shadow!t5}6RMLOCK!#7Gp9!t,+2wz!x^~RNEED_LOCKS!u7|b8!u7}:RPAGE_SIZE!#4Ny1!u3}8RGOT_SSP!v>~RSSP_GUARD!t3j1P3Rnd8rr_guardC:!s|j9Drv_facts<WithCeiling0>libc_head_byteI!#Y:B!#j$smrd!syr2wa!#[QC1!#iJJ>Riscv!sE+5wview!w[~!w[$<le4_of!#j_$C!}-s8cells_at!w>r5wr_a!#X=<6of_n!tCp!uE%:!uE%size!vI{!#@mk!vI'8!xH$_!v+v;!u$%!yP%!#X{7proj2C!|/<length!~f<3nat00!t$3Peano2lt!#aw'5Lists4List9nth_erro!#b=6;ZifyClasses;rew_iff_rev!sQB5mkre!#y]34Znat5Nat2Z6inj_!t^-!sm99and_morph!sOB6eq_iff!#vK8!u%%fl!u&Eapp!#fg73a!#lx$!sA6!#tr$1!wv<3app!u3C!tG$2!sLB3inj!sI68ZifyInst7Inj_Z_Z!smB7!x3&!wb>8inj_succ!sJ>9i!#x$&!#^vE6!#Yc8or00".
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Fixpoint tleaf {R} (t : itree node R) (r : R) : Prop :=
  match t with
  | ITree.Ret r' => r' = r
  | ITree.Vis n k => exists rsp, tleaf (k rsp) r
  | ITree.Pick k => exists bs, tleaf (k bs) r   (* gzio: some choice *)
  end.

Definition mleaf {A} (c : M PState A) (s : PState) (a : A) (s' : PState) : Prop := tleaf (c s) (Ok (a, s')).

Lemma impl_leaves : forall {R} (t : itree node R) (Q : R -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) t Q ms -> impl psegs (at_node psegs) t (fun r ms' => Q r ms' /\ tleaf t r) ms.
Proof.
  induction t as [r|n k IH|k IH]; intros Q ms H; cbn in *.
  - eapply evt_mono; [exact H|]. intros ms' HQ. split; [exact HQ| reflexivity].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp.
    eapply impl_mono; [apply IH; apply Hk|]. intros r ms' [HQ HL]. split; [exact HQ|]. exists rsp. exact HL.
  - destruct H as [bs H]. exists bs.
    eapply impl_mono; [apply IH; exact H|]. intros r ms' [HQ HL]. split; [exact HQ|]. exists bs. exact HL.
Qed.

Lemma implM_leaves : forall {A} (c : M PState A) s (Q : A -> PState -> machine_state -> Prop) ms,
  implM psegs c s Q ms -> implM psegs c s (fun a s' ms' => Q a s' ms' /\ mleaf c s a s') ms.
Proof.
  intros A c s Q ms H. unfold implM, mleaf in *. eapply impl_mono; [apply impl_leaves; exact H|].
  intros [|[a s']] ms' [HQ HL]; cbn in *; [exact HQ|]. split; assumption.
Qed.

Definition rfree_keeps_ptr_stmt : Prop :=
  forall (s s' : PState) (LB : list block) (m : mem) (p : bptr) (A n : Z) (b : block),
    RHEAP s LB m -> In (p, A, n) LB -> mleaf (raw_free p) s tt s' ->
    In b (lb_remove p LB) -> ptr_addr s' (blk_id b) = ptr_addr s (blk_id b).

Lemma tleaf_bind {A B} (t : itree node A) (f : A -> itree node B) r :
  tleaf (ITree.bind _ t f) r -> exists x, tleaf t x /\ tleaf (f x) r.
Proof.
  induction t as [a|n k IH|k IH]; cbn; intros H.
  - exists a. split; [reflexivity| exact H].
  - destruct H as [rsp H]. destruct (IH rsp H) as (x & Hx & Hf). exists x. split; [exists rsp; exact Hx| exact Hf].
  - destruct H as [bs H]. destruct (IH bs H) as (x & Hx & Hf). exists x. split; [exists bs; exact Hx| exact Hf].
Qed.

Lemma tleaf_ebind {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) r :
  tleaf (ebind t f) (Ok r) -> exists a, tleaf t (Ok a) /\ tleaf (f a) (Ok r).
Proof.
  unfold ebind. intros H. destruct (tleaf_bind _ _ _ H) as (x & Hx & Hf).
  destruct x as [|a]; [cbn in Hf; discriminate Hf|]. exists a. split; assumption.
Qed.

Lemma mleaf_bind {A B} (c : Monad.M PState A) (f : A -> Monad.M PState B) s b s' :
  mleaf (mbind c f) s b s' -> exists a s1, mleaf c s a s1 /\ mleaf (f a) s1 b s'.
Proof.
  unfold mleaf, mbind. intros H. destruct (tleaf_ebind _ _ _ H) as ([a s1] & H1 & H2). exists a, s1. split; assumption.
Qed.

Lemma mleaf_ret {A} (a : A) s b s' : mleaf (mret a) s b s' -> b = a /\ s' = s.
Proof. unfold mleaf, mret. cbn. intros H. inversion H. auto. Qed.

Lemma mleaf_msys {A} n (dec : resp -> option A) s a s' : mleaf (msys n dec) s a s' -> s' = s.
Proof.
  unfold mleaf, msys, enode. cbn. intros [rsp H]. destruct (dec rsp); cbn in H; [| discriminate H]. inversion H. reflexivity.
Qed.

Lemma ev_step_leaf e s z s1 : mleaf (ev_step e) s z s1 ->
  ps_m s1 = ps_m s /\ match e with EPeek _ _ _ | EUndef _ => False | _ => True end.
Proof.
  destruct e as [rq|a len prot flags|a len|a len prot|p c h|w]; cbn [ev_step]; intros H.
  - destruct (rq =? 0).
    + apply mleaf_bind in H as (r & s2 & H1 & H2). apply mleaf_msys in H1. subst s2.
      apply mleaf_bind in H2 as (u & s3 & H2 & H3). unfold mleaf, mupd in H2. cbn in H2. inversion H2. subst.
      apply mleaf_ret in H3 as [_ ->]. split; [reflexivity| exact I].
    + apply mleaf_bind in H as (s0 & s2 & H1 & H2). unfold mleaf, mget in H1. cbn in H1. inversion H1. subst.
      apply mleaf_bind in H2 as (aa & s3 & H2 & H3). apply mleaf_msys in H2. subst s3.
      destruct aa.
      * apply mleaf_bind in H3 as (u & s4 & H3 & H4). unfold mleaf, mupd in H3. cbn in H3. inversion H3. subst.
        apply mleaf_ret in H4 as [_ ->]. split; [reflexivity| exact I].
      * apply mleaf_ret in H3 as [_ ->]. split; [reflexivity| exact I].
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [| destruct (prot =? 0)].
    all: apply mleaf_bind in H as (aa & s2 & H1 & H2); apply mleaf_msys in H1; subst s2; apply mleaf_ret in H2 as [_ ->]; split; [reflexivity| exact I].
  - apply mleaf_bind in H as (aa & s2 & H1 & H2); apply mleaf_msys in H1; subst s2; apply mleaf_ret in H2 as [_ ->]; split; [reflexivity| exact I].
  - apply mleaf_bind in H as (aa & s2 & H1 & H2); apply mleaf_msys in H1; subst s2; apply mleaf_ret in H2 as [_ ->]; split; [reflexivity| exact I].
  - unfold mleaf, munr in H. cbn in H. discriminate H.
  - unfold mleaf, munr in H. cbn in H. discriminate H.
Qed.

Lemma membed_leaf {R} (t : stree ev Z R) : forall s r s',
  mleaf (membed t) s r s' -> ps_m s' = ps_m s /\ exists ans, follow t ans = Some r.
Proof.
  induction t as [r0|e k IH]; intros s r s' H; cbn [membed] in H.
  - apply mleaf_ret in H as [-> ->]. split; [reflexivity|]. exists []. reflexivity.
  - apply mleaf_bind in H as (z & s1 & H1 & H2). destruct (ev_step_leaf e s z s1 H1) as [E1 NE].
    destruct (IH z s1 r s' H2) as [E2 [ans Hf]]. split; [rewrite E2; exact E1|].
    exists (z :: ans). destruct e; try exact Hf; destruct NE.
Qed.

Lemma raw_free_leaf p s s' : mleaf (raw_free p) s tt s' ->
  exists ans, follow (cfree (ps_m s) (Some (fst p))) ans = Some (ps_m s').
Proof.
  unfold raw_free. intros H.
  apply mleaf_bind in H as (s0 & s1 & H1 & H2). unfold mleaf, mget in H1. cbn in H1. inversion H1. subst s0 s1.
  apply mleaf_bind in H2 as (cs' & s2 & H2 & H3). destruct (membed_leaf _ _ _ _ H2) as [E [ans Hf]].
  unfold mleaf, mupd in H3. cbn in H3. inversion H3. subst s'. exists ans. cbn. exact Hf.
Qed.

Lemma conc_strip_eq st q : conc (strip st) q = conc st q.
Proof. reflexivity. Qed.

Theorem rfree_keeps_ptr_proof : rfree_keeps_ptr_stmt.
Proof.
  intros s s' LB m p A n b (st & LB0 & PERM & STRIP & MREP & [_ AR]) Hp FL Hb.
  destruct (areach_inv _ st LB0 AR) as (L & LS & BL & INV & LIVE & _ & _ & CR).

  assert (Hp0 : In (p, A, n) LB0) by (eapply Permutation_in; [apply Permutation_sym; exact PERM| exact Hp]).
  unfold lb_remove in Hb. apply list_elem_of_In in Hb. apply list_elem_of_filter in Hb as [NEQ Hb]. apply list_elem_of_In in Hb.
  assert (Hb0 : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact PERM| exact Hb]).
  destruct (Forall2_In_l _ _ _ _ CR Hp0) as (k & Hk & (C1 & C2 & C3)). cbn [blk_slot blk_size blk_addr fst snd] in C1, C2, C3.
  destruct k as [[c off] nn]. cbn [bslot boff bsize fst snd] in C1, C2, C3, Hk. subst nn.
  destruct (Forall2_In_l _ _ _ _ CR Hb0) as (kk & Hkk & (D1 & D2 & D3)).

  assert (NE : bslot kk <> c).
  { intros E.
    assert (EM : map blk_slot LB0 = map bslot BL) by (apply (Forall2_map_eq _ _ _ _ _ CR); intros ? ? (X1 & _); exact X1).
    pose proof (is_nodup _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))))) as ND. rewrite <- EM in ND. apply NoDup_ListNoDup in ND.
    assert (SS : blk_slot b = blk_slot (p, A, n)) by (rewrite D1, E, C1; reflexivity).
    assert (EQ : forall l (x y : block), List.NoDup (map blk_slot l) -> In x l -> In y l -> blk_slot x = blk_slot y -> x = y).
    { clear. induction l as [|z l IH]; intros x y ND Hx Hy Es; [destruct Hx|]. cbn in ND. inversion ND; subst.
      destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
      - reflexivity.
      - exfalso. apply H1. rewrite Es. apply in_map. exact Hy.
      - exfalso. apply H1. rewrite <- Es. apply in_map. exact Hx.
      - exact (IH x y ltac:(assumption) Hx Hy Es). }
    pose proof (EQ LB0 b (p, A, n) ND Hb0 Hp0 SS) as Eb. subst b.
    unfold bptr_eqb in NEQ. cbn [blk_id fst snd] in NEQ. rewrite aptr_eqb_refl, Z.eqb_refl in NEQ. exact NEQ. }

  destruct (raw_free_leaf p s s' FL) as [ans Hf]. rewrite <- STRIP in Hf. change (fst p) with (blk_slot (p, A, n)) in Hf. rewrite C1 in Hf.
  pose proof (strel_follow (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)) ans) as SF.
  rewrite Hf in SF.
  destruct (follow (prun pans0 pupd0 tt (free st (Some (aadd c (UNIT * off))))) ans) as [[o1 st1]|] eqn:FF; [| destruct SF].
  unfold FREL in SF. cbn [snd] in SF.
  destruct (free_leaf_facts pans0 pupd0 st L BL LS c off n tt ans o1 st1 INV Hk FF) as [SUB _].
  destruct (free_sim pans0 pupd0 pans0_range st L BL LS c off n tt ans o1 st1 INV Hk FF) as (_ & _ & _ & LS1 & INV1).

  assert (Hk2 : In kk (bl_remove c BL)).
  { rewrite (bl_remove_filter c BL (is_nodup _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))))).
    apply list_elem_of_In. apply list_elem_of_filter. split; [| apply list_elem_of_In; exact Hkk].
    rewrite (MI_Kit.aptr_eqb_neq _ _ NE). exact I. }
  destruct (blk_region _ _ _ _ _ kk INV1 Hk2) as (r1 & Hr1 & _).
  unfold ptr_addr. change (fst (blk_id b)) with (blk_slot b). rewrite D1, <- SF, <- STRIP, !conc_strip_eq.
  rewrite (conc_same st st1 (bslot kk)); [reflexivity|]. exists r1. split; [exact (SUB _ _ Hr1)| exact Hr1].
Qed.

Lemma le4_of_bytes : forall b0 b1 b2 b3 : byte, exists w : word, le4 w = [b0; b1; b2; b3].
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_facts ()) [] "#%o}p%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000SS11g0011S12Q!s%$g001VS13O1O1S14O1S15O1S16O1S17Q!s%'g002;Q16f3O2S18g002nS19g003IS1:g003eS1;g004CS1<!sP+=O2g004mS1>Q1=g005IQ16O1O2O2S1?Q18Q!s+1g0062S1@Q!s%&!sq$7O2S1Ag006OS1Bg006lS1Cg007IS1D!u?$!u7&EQ1DQ!u8%FO2S1G!sh&6O2S1HO2O2Q1BQ1CQ!sP&2!sS&IO1S1JO2S1K!sX&5O2!sU8!vS&7gS1L!tE+M!s,%NO1S1OO2S1P!sl&4!sl%g008LS1Qg008jQ10Q11!ss'!tH$RO1S1SO1S1TO1S1UQ1Ug009DS1Vg009^S1WQ17O1S1Xg00:>S1Yf0O1g00;QS1ZQ17f9Q!s-%8!s-&7!s-&6g00<1S1[!sg&\O3!s$%S1]O3i201wpB0120g00<QS1^Q1Tf0O2S1_g00=7S1`Q!u/$=US1a!sC&Q1QQ1VQ!t\$>;S1bg00?8S1cQ!s%'g00?WS1d!v7%eO1S1fO1S1g!t&%hQ!tL%11z!tL$1g00@6S1i!w0$!x%$jQ1>Q1;Q1EO2S1kQ1:!s4$!sB$l!sB'GO2S1mpB1000!s+%S1n!sQ'!s_$og00@^S1pg00A:S1q!t0%f1O3pB0000i222Ha!tT$2S1rQ1oQ1p!si'GO2!t'+!sF$sQ!tr&DQ!w|%tO2S1uQ!to,tO2!tl'!yN%!sH$v!so-!tt$w!t7'!t_%t!t_,!tY'x!tY1v!tY3y!tY'!zv$z!tQ-J!tQ,KO2S1{!tI1|!tI1J!tI5}!tI1K!tI3~!tI'OO2S20!tI-O!tI,PO2S21!tI022!tI1O!tI423!tI1P!tI224!z:$!s%+Zg00A^S25g00BJS26g00C6S27!zs%C_S28!sO$eO2S29Q!s4&dO2S2:O3g00DHS2;Q!sW$Q2:Q!s`'E4S2<!s1&]S2=!s]$!~a,!s%:SO1S2>O1S2?O1!s$'S2@!s,%AO1S2BO1S2CO2S2D!t\'c!s%1gO1S2EO1S2FO1S2GO1S2HO1S2IO2S2JO3!t|'<!s+$!ti'2?O1S2KO2S2L!t$&2GO2S2MO3!s6'EO2S2NO3S2OO3!uu$FFS2P!#5@$ZQ25Q!v&,!t+1!ui;2B!u_,!ug,QO2S2RQ!tI%!su/DQ2N!s:3!t|'1fO2S2S!sE,!v<+dO1O2S2TQ2:!#4m&Q2PO2Q1[Q25O1!s7$1W!s2$g00G2S2U!sh$U!x0%GPS2VQ1Qf4O2S2Wf2g00GnS2XQ1QO1O4f1Q!sF%3O2O4g00HLS2Y!sC$g00HjS2Zg00INS2[!s;'J9S2\g00JXS2]Q2]g00K8S2^g00KXS2_Q!sQ&Q2\Q!sG$Q!sB$L<S2`!sB;`S2a!u#%MKS2b!ut$;O2S2cg00MnS2dg00NUS2e!sA$!uC$f!t~$O8S2gO7Q!t&9Q!s}$Q2fg00OXS2hg00P?S2i!s<$!t6%!y0$jQ16O3S2kO4Q2gO7O7S2lg00PbS2mQ2]O1Q2Z!t09!ug8!t^BcQ2dQ!uC&!#<;%2S2n!tK&!scBnQ2hQ!tx0oQ!ts~!ts$2!ts+p!tF&S2q!sfBp!tv4r!tv~!tv%3O2S2s!tq+t!saBs!tq4u!tq,!tZ[g00QDS2v!s7$!s+/sg00QgS2w!s4$kQ2pO3S2xO3Q!s9&!zU%jQ11Q1IO1O3S2yQ2n!~T%!sI5N!sI%zQ2fO3O3S2{!yWI{!ul$!sp/R!sp%|!v#+O8!s$%g00RJ!sr,^O2S2}g00Rlf0f2g00S^S2~g00T8S30g00TXS31O2Q1VQ!s6$U8f0f2O2Q31O3dg00Ud!wo$;f1O3O4S32i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9!tD$!s%+9!#<U$f3O2Q1>f3Q1GO2O2S33Q!s%+!sK'!#H`&@f4Q1BQ1Gf5O2S34O2S35!s8$Kf6!sd%6!s5$Pf7O2S3!s'$8!#>U$38Q1vO2!#AB0!s+2126!s+$7!s+$8!s+$9f0!#Gw%>O2S39!s3&?O2S3:!s3&@O2S3;!s3&AO2S3<f:f;f<f=O8i2:7__arith!v^$:i2;6__sat4!s6$;i2<!s6%5!s6$<i2=!s6%6!s6$=i2>!s6%7!s6$>i2?!s6%8!s6$?i2@!s6%9!s6$@i2A7!s6$10!s7$Ai2B!s7&1!s7$B!wD,0!wD%0!v:&S3=Q1`Q1Qf1!wk$VQ1Qf2f0O!x?%1Q2~!sC$O2g00VCS3>f1!#EB$g00VcS3?Q1TO1O2S3@!sJ$WAf1Q3@!s^%Q!#Mr19O2S3A!x@%!s9&8O2S3B!#Ll'KQ1A!s3+PQ!#M]$S3C!{E%!tu$3CO3S3DeQ3DQ1jQ1nQ1rQ1sQ1uQ1wQ1xQ!#F'+D!#A[$3EO2!#De+!s4%!#G[,3EO2S3F!y?1!#Dj/3E!#Dj2!#Dg/!sb0!sC$zQ1|Q1}Q1~Q20Q22Q23Q!#D|%!#?'$!#?#&!#>I%1O2Q!#>B%!#7NR!#6nH!#3m+!#6kC!swI!#4y'TO3!#4q,Q2}Q32!#3^$!#3R$!#3I$!#3A$Q1QQ3=!zK,!yN$GQ1>f1!vc$!ve06f0f=f<O!st%:!|I%!|?%!|5%!|'%!{y%!{o%!{d%!{Y%i2C!{j&!sg%Ci2D!s7&!th%Di2E5heq_v!s5$EQ19Q!t[+@O2O2eO3O6!z6+!#QG$1O2O3S3HeQ3Hg00Wd!|?$!|J'XQ1h!#Rj%;!s-&:Q!#S:3!#Ru+3I!|w+!#RY&X@S3Jf2!|C$F!#Q9$3KO2S3L!t3-ZQ17Q1^!#XI&3M!s9/Q3Jf3!s`$O2S3N!sT00O2S3O!sT30!sT&!ti-Q!ti3Q!td'3K!td&PO2S3Q!td3!tZ+!tH1!tc%3K!tc%R!sJ'O!tA$S3S!tD:g00X`S3Tf2!#T-$3U!t>=!uM'!t++!tG/P!uV+S3V!uY<!t6$!~s%!w:$WO2!t><!t+&T!#:h,!sJ+OQ!t3I!va$Y!t3>3X!t<53W!uB$!vR6g00Y=S3ZQ10f0O1Q10f1O1!|~$VQ10f2O1f1f0O3!{;%Q1<f3f!v6$<f3!{A'[!#5W&!sI'2f1!sI%2f0O2!sc&0f3O1!sA$3!#Sv%3\Q3[!sB&4O1!t$$!sB&g00Y[f2!tJ%f0n20010!s#$12!s-%0i2F2b!#?:$Fi2G2b!#?T$Gi2H1n!s1$HS3]Q!uR43\pB112F!s+$G!s+$HS3^f0!vM$Mf;!w<&1a!|;+_!w4'Q!#>$'<O2S3`!ve'S3ag00Z?S3b!#:`2;O2S3c!#:`/:O2S3d!#:`,3!#:`-!#:z&GO2g00Z`S3e!vx'GQ1;O3S3fO1S3g!s<'!t>'3`!t4&3c!t&/d!t&/!t7$S3h!sY$!sS%TQ3h!zN&Q3>!s3,!wQ-[9S3i!s@'Q1m!#BT+3>!uf3=O2S3j!t''`!tX/c!tX/!te$S3k!}\&l!#<Q$3l!tL&!tJ,`S3mQ!sN&Q1>!u|&2S3n!tU$!s7$!tU/39!tK'j!tK/`!tK/!tX$S3o!tK&pO2Q1:Q3p!t$$!tK-\GS3qQ!sN&Q3f!w9&3T!t=-:!t='9!t=/j!t=/!tJ$S3r!u:&;!vy-\mS3sQ!sA'!t0,!uG/;!t0':!t0/9!t0/!t=$S3t!sm&t!t0'!xM$!s<%S3u!t$4<!t$';!t$/:!t$/!t5$S3v!sj&w!z1$!#A{:!#@T=!s%2!#Zl$6!#]g']SS3x!s1%^<S3y!s1&]S3z!#R4&3{Q!#Yu$:O3!#[O3L!s=$S3|!s='N!#ZE0gO2S3}!sg$O!#Z>&O2!tV2Q2S!t+2!sv,!#]8$FO2S3~!sC'x!s+${Q3}O3Q29!t%2!#[C4Q!#[>,Q2Wf2!#CS%6O2S40!#[/$!sB%!s=$5O2S41f3Q!#[P'O4!#C{CZ!#RoX!#Sh,S42!#Cy+uO8S43!#UiC!s=8g00_;S44!t`Vkg00__S45Q2c!#D[&6S46!tW,!se@!#U,4pQ!#U$+!#TZ/yQ2fO3S47!s9,z!#[<,!#qs'48O2S49O3S4:O3Q45!t$'!s}+!sZ%MO2S4;O3S4<Q2s!#Fi+8!vbDr!uSJs!tK$!#[%'4=!#U\$!#Go@!s+$7!s+$8!s+$9i2I4__x!sF%Ii2J4__x!sN%JQ!}h6m!#Fm-!#7K-S4>Q3fg00`FS4?!s:'@!#:=1f3!#3r$!#s{$!#3q$!#tu$!#3p$!{k%AO!#FF$!sP$7O2f!#:#,Q3!#?l%f3f4!s;'!s+2!#TM7!s+$I!s+$Jf0f!#TA&HO2S4B!s3&IO2S4C!s3&JO2S4D!s3&KO2S4Ef9f>f?fGO9!#J{ZK1r!s1$Ki2L1q!s1$Li2M2H!wt%Mi2N2H!x-%Ni2O2H!#T8$Oi2P2H!#TU$Pi2Q1H!s1$Q!#8w'f3!#DJ&?!#z[%S4FO2Q3cO!#>x'3_!s5'<!#@t$O2g00`cS4G!#@s%O6O4!t#-!#It&2O2S4Hf:O3Q3]Q!#A\&!#E1'4!#8d$4!v\$J!#Aq0Q!s<%KQ3aQ3b!#>|'!#@F'3kQ!#?k/k!#?k'l!xb/i!#>:+!#?^-pO!#>n$p!zI0Q3m!#=D+!#>^0!#<Q%S4L!#>'$4L!#>'/Q3q!#<t5u!#=C,Q3s!#<9&!sH-wQ3v!#<[/!#;o$Q!#<X1!ya%BO2S4M!uj'<!#<b-;!#<b-:O!w>$N!sq,b!}&&S4O!v`+f!|9,Q3UO2Q3>!#Lc%!v^,S4PQ3i!#Lz&4Q!#CC1!#KP%S4R!vm%4R!~82SQ3m!sK+T!vr2!xm+U!vq&U!vq0S4VQ3q!sK+W!#Av-f5!uR&!v}+S4XQ3s!s>&S4Y!#AB-f6!s<$f6!sS,ZQ3T!s=&S4[!sM&7!s6&\!zC$!#@3d!#@95Q!#><'2N!#>1%!sB$:!#?',J!#>^22MO3S4]!#?d%!sP-:!#sR3cQ2IO1S4^O1S4_O2S4`!s]/!t5/!sZ'4_O1S4aO2S4b!tH4!sK$4^O2S4cO3Q3~!tP5T!t&5!u[,!#xQ7cQ4aO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO2S4j!t[:gO2S4kO3S4lQ4`!#Ak&!uS74hO2S4m!sn:fO2S4nO3S4o!sn&!uN1S!vR>1cQ4iO1S4pO1S4qO2S4r!t534jO3S4s!t='eO2S4t!t543}O3S4u!t8'!#z>7tO2!#E-%!sB%SQ!so'P!}c$!s$@!#Ez3M!v-4NO3!x5$!yr8!sM,J!sM1!t|5D!tt0!#H#&4b!s:6`!s:,J!v{02HO2S4vQ!#}Y$O3!u^2!#G=D!#G#,8O2f4!#F|+S4wf2Q!#GO/!#GE$!sS$7O2S4x!#GJF!#FNZQ!#EVJ4;!#DN<5O2O3!#DH0S4y!t_[2!#u`d!#Fk,!$8A'4zO2S4!#tX&S4|!ufB{!#wI1!#FlE!w$a!#IX5nQ2xO3Q47O3Q!#Hq04<Q4{!#HXY!sH:!#}c+4=O8S4}!#w2&!#HVT!#HN$!#HF$i2R4__x!sF%Ri2S4__x!sN%SQ!#:?:4>Q!#H<&f7!#Gd+9O2S4~!#Gg/!#>;,f9O2Q1>f9!#>//Q!#I,46Q34!#H~'7O2S50!#I%'8!~0%@Q4~f:!t6/!t3'5!t3%!#=k$O2!s?,7!s?%!#=G$O2S51!u7&6f7!#IQ9!#IcU!s+$R!s+$Sf0f:f@fA!#Bi%PO2S52!s3&QO2S53!s3&SO2S54!s3&RO2S55!#Is%EfFfNfOO!#I[$:!#I[4!s+$C!s+$Di2T!#mS%!xn%Ti2U!s7&!#wk$Ui2V!s7&!#wl$Vi2W2r!#I`$Wi2X2q!s2%Xi2Y2H!#wp$Yi2Z2H!#x4$Zi2[2H!sb%[i2\2H!t#%\i2]2H!tD%]!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!#Jo+Q4IQ!#J`34K!#J`/4JO2Q4G!#I]&!#J\33X!#JR;5!$=M$56O2S57!#JR1!s<%8!#JR&k!sR$Q!#d0+K!#d0$59O1S5:!u%'o!{\'KQ3T!s5$K!z,$3>!s3,!#Jp/!s;%Q1{!#cP/3r!ti&;!#G4$5!$>[$!#J{/!sI%Q1>!tZ&2S5<!#G:&K!sk$t!sk&=!#G;$5=!#K-4!sI%Q59!#G6'Q3v!t#&!#K60v!sP3>Q4N!s:%4N!#K>-!s<'1!#K>6CO2S5>!#JI%4MO!#K>,!#KK+P!#KK%S5?!sq+4OQ4PQ4QQ4SQ4TQ4VQ4WQ4XQ4YQ4ZQ!#HF$!#H<$!#io-4E!t9'D!t9-4C!t9-4!#i[+Q!#i@4!u+%LO2S5!#LO&4E!sq/D!sq/!s~$S5A!#L|,TQ5A!#3z&3>!s3,!xs/!s;&!#iEAMO2S5B!s~&5@!tS/E!tS/!t`$S5C!#KH$5D!yX&D!#6]03mQ!sI&Q!#i5:!tE%NO2S5!ve'5!$$|-!tR-P!tR&S5F!tE&!uF$:Q5G!z24!sI&!#i:8!tB%OO2S5H!tB'!w6/!tO-P!tO&S5I!v]&!zo0!s<'!#i?752!t''H!t'/!vf/!t8%S5J!sm%5J!{J/!s<'!s}3!#\H%Q52!s}/H!s}/!vF&K!sg+!#P+k!#P26!#G9'4]!#H?,!#JC+!sN'!#LI'4kQ2N!#Lv79!sH-!s/%n!#MK5!t%5!#Nw44qO1S5LO1S5MO1S5NO1S5!xb$P!#JH3!sc$5!{b$Q!#I_'4mQ4k!tH-!t615OO1S5RO2S5S!sv:!{;$TO3S5U!#No4T!s/':Q4n!v%74c!s/&5U!#NQ&dO2S5V!#L?=!$J['@O1!#NB19!sP:>!sP$3~O3Q4c!#L,3!s$;!xp34t!t{'V!#U|9!xj,o!uW-J!v~4:!v?-M!y98!sH'4n!y[:!yR+!#R9+tO3Q4v!sS%!$P,2!#Ot,!ws$W!s=1LQ4r!ve+!sx&y!s+$zQ2?O1O2S5X!#SC$5Y!sa35VO3S5Z!{%+!v}<!#P6C4wf2!#P;/:O2f6!#p9-f1!#Pa59O2f5!sL,f3Q!#PB$S5[!#piY!#NBn2Q48!v`%\!#N:&5]!sfA5\!#N:~!#N:L!#RE'!$E}$5^!#po,p!x4$4:O3S5_!#Ry<LQ14!ut%`O3Q5\!#NqM!#U%D!#Sj[!#v9Fy!wt+a!x{C!#SRIy!x>f!#vwVyQ!#vr15b!y+I!xG6yQ4;O3!#T&sl!#T&+}O8S5c!#T&+!#T-b!#S~$!#Sv$i2^4__x!sF%^i2_5__x1!$Bl$!$2/$!s%>!#So,:O2S5dQ1>f:!#RL'e!#@c%!#Su1!$K0'3O2O2Q!#ud0:O2f;!#T{03!#j,&5f!#UY+9!sY,;O2f4!#l{,5g!#La-f;O2S5hQ1>f!#LW159Q!#wo'5i!#Uh28Q4~O2S5jQ!#Ua,!$+b%!#NE%!tH$<!t{-51Q5eQ5!#O-%f9f:!#U<K!#UNa!s+$^!s+$_f0f9f:fAfGfH!#Fs%XO2S5k!s3&ZO!#Uh&[!s0+YO2S5lf@!#UX'LfMfUfVfWO!#U@$!#U^$T!s+$U!s+$Vi2`!#U0%!#TX$`i2a!s7&!#Tu$ai2b!s7&!#yF$bi2c!s7%2!#UK$ci2d!s7&!#xV$di2e2r!s2%ei2f2q!s2%fi2g3H!$E8%gi2h3H!$EV%hi2i3H!$NO%ii2j3H!$Nm%ji2k2H!tH%k!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#VJW56!#VJ458!#VJ/57!#VJ'56!#z$:!#yd%!zd$!#VY;6!$k]$5mO2S5n!#VY2!s<$o!#VY&o!sR$!#VY,P!#VY%pO!#\z%Q3r!{7'PQ3T!s5$!$1Q$!#V&%!#@E$!#VV-!s;%Q21!#VV0t!tf&qO!#O|$q!sb&!s`'m!sI'Q1>!tW&2!#P+&P!sh$v!sh&rO!#OG$r!#VS4!sI%Q5p!#OG+4N!s|&!#Nb/!s<'!sP,>Q5?!s:&?!#N//!s<&1!#VS6DO!#O5'>O!#Ru,!#V]+P!#V]'!sk&!#VMO5A!#XJ%!#[,&5C!#3f'!tk$C!#[,,!s3+!#U8/C!#[,75F!#Z@%s!wU&s!#[,3!sI&Q!#Zz15I!s`&t!wM&t!#Sn4I!#Zz45J!#Zz6!s<'!#Zz-5K!s:&K!wM0K!#Zz755!wF'3!wF-!#Rc,P!#Rc'!sd'!#ZC,5!$]~%Q55!sd/3!sd/!sq&!#ZC>TO2S5u!sq'!$1R,!s~/P!s~&S5v!x1'!#ZC$v!#ZC-v!#ZC6v!#ZCFUO2S5w!tS'u!tS/4!tS/!t`$S5x!#X|%y!xn&y!#ZC4x!#ZCFVO2S5z!tE'w!tE/u!tE/!tR$S5{!tE&|O!yS%|!yS5{!#ZCCWO2S5}!tB'z!tB/w!tB/!tO$S5~!#ZC7~!#ZC>k!t''}!t'/z!t'/!t8$S60!sm%60!zk/!s<'!s}3l!s}'k!s}/}!s}/!t2&!#Z@Xp-0Q!#BsA!#TQ1!$$-&4l!#ZC5g00aRS61g00b>S6!t`%5g00b_S63Q!#RS'2KO2S64Q13!#Rd+!$>6%!s%8L!s%,4z!$yH'65!$y]56!%2h$4!#Ue-5Q!#Ty3!#T;+4nQ4tO3S67!#VB:!${;1!tU$65O1S68O1S69O1O2S6:Q29!s{+!#Tr16:Q4cO3!$G],N!#Tx-6Q2:Q61Q!vO%4zQ!vJ0CO2!vG,1DQ!uX8!#\+&!#],'4rQ4s!t/';!uJC!w<7!uO$!s$12!$-v%!sj%9!vt1!x7'68!sP$!#^B$!t61!sA&!#ZO&!#Wn,!w>-!#^Z'R!sS%!x$15PO!$~J04pO2S6;Q4j!ud<!#Z'+N!uv1LQ5T!w]/5Q!tg4O3!s+$2!wf6!{#/1D!$MG%!z8:!#`[%L!uG+4mQ4o!u$F!w'15XQ6;!y|,Z!u1,!$3j$!vt<4kQ67!xy?L!#]N$6<!sW'r!t8$!v$1!v&'!~s3`!s/'c!#`F0!{:<Q!{:/!~[%2A!yy%!v_14n!uv03{Q5VO3!#d7'!uD4!u6+6;!~L-m!v64!#cy1R!#cl/T!sC1DQ4kO!%,v4!%0C,M!#a4,S!wN5!#>]%!#`&5!#^~[!#Y%D!#^AI!#Y%e!#X;J!#^;-!#^$-4!yI&!$On'pO3O3S6=!#Xj5!#]{~!#]{wz!tw&!#]xiz!#]x~!#]x=z!#]x1!x`I!x16z!#]uV!#gH[6=!wE+!tvB!$v|:!t`Qqg00c@!sB7f<O6!s~]!u`E49!u`H49!#io1!t`+!#aH2!#aLn!#aD$!#a;$i2l4__p!$mN$l!#EWE{Q19Q!#aB'!#_X/!#_L,!%,7'!#6k%!#_:&:O2S6>!#a:/5fQ5g!#Vm%!#`X'!#VY-5p!#`X'!#N~/5jQ6>O2Q37O2S6?!t3'P!#`G3!#N4'6?O2Q1>Q6?!%'O%!#a~+8O2fA!s7/<!sQ$f<!#cv&6@Q!s%%!#a4$;f<!#a4]!#a@g!s+$lf0Q1>!#Mo%`O2S6!$+A$f@fAfHfNfO!sB&aO!#aD&b!s0+cO2Q6AfG!#aJ'SfTfZf\f]f^f_OF!yu$!#aR$b!s+$c!s+$di2m!#`f%!zL%mi2n!s7&!zW%ni2o!s7&!zb%oi2p!s7&!$7G$pi2q!s7&!$7d$qi2r2r!sv%ri2s2q!s2%si2t3H!#bR%ti2u3H!#bp%ui2v3H!$9/%vi2w3H!$9M%wi2x3H!$9k%x!s+$e!s+$!%6z$g!s+$!%3,$i!s+$j!s+$!#a}~3>Q5m!#a}5o!#a}0n!#a}+m!#a}>5!|1&f:O3Q1`Q17f>!sG$!${U+f0!${K2!$?P&!s>5!${c%!s>5Y!s>%\O3S6BO3S6C!#Ag$!t/$?!s-&>!s-&=!s-&<!%'3-6DO3i2y1bpB012y!t{&=!t{3!sr'0Q!t1&6DO3!sY0<!sY;>!sa,B!#Cn%!sc4;!scC=!vS,!%'T+!sm-2~!sb,!uf6Z!t3&!sb+O2Q5nf0O!#fX0!#fy$1!s<+4[O2f2!s5'f6O2f3O6i2z2E!|W%zi2{2E!{p%{i2|2E!#j%$|i2}2E!#j$$}Q3Qg00cdS6Ef2Q3P!%8U23d!#W^%!$|R,KQ!%8N,P!%8N%S6FO!%8A&2Q6FO3S6GeS6HQ6G!$34T!%6r2!$$>$!#H0+!#<4D!#}6/!%L3$FO2S6IQ6IO3S6J!s-$!#<X'!#;d8!#_X&PO2f!vO%!$i/S!s+$EO3O6Q3LQ!w+%KQ!v5~!v5A6J!uiJK!uiiJf2!w?&K!us%1F!us~!usCI!usDl!ukaS6L!%9y'!%2g&4H!s/&!}n%6K!#6+2L!s73QO!%8#/!#3$$!%:55!s-$7!#60/MO3eQ3JQ3L!w=$g00dMS6N!z4%1FQ6LO4!w^$Q6!%8d$Q!sC$1F!sC-!u3&bQ1gf2O2Q!s{%!%<<$2O2f0O!#;~$Qi2~2HV!s2$~Q1<Q1TQ1_!#9|%Tf0O2!ss,YQ1_O1!u15!s-$6!s-&5!#5[-3eO4i301vpB2130i312R!ws$31i322R!x,$32i332R1!s2$3i342R!x-$34i352b3pB013!#Fc$F!s+$Gi362b0!s>$6o").
Qed.

Lemma libc_head_byte : forall (m : mem) (a : Z), 0x5ed58 <= a < 0x5ed60 ->
  exists b : byte, mrd psegs m (wa a) = Some b /\ wview psegs m (wa a) <> None.
Proof.
  intros m a Ha.
  assert (IMG : exists b0, seg_rom psegs (wa a) = Some b0 /\ wview psegs (fun _ => None) (wa a) <> None).
  { assert (E : a = 0x5ed58 \/ a = 0x5ed59 \/ a = 0x5ed5a \/ a = 0x5ed5b \/ a = 0x5ed5c \/ a = 0x5ed5d \/ a = 0x5ed5e \/ a = 0x5ed5f) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (eexists; split; [vm_compute; reflexivity| vm_compute; discriminate]). }
  destruct IMG as (b0 & SR & WV).
  destruct (m (wa a)) as [b|] eqn:E.
  - exists b. split; [unfold mrd; rewrite E; reflexivity|]. unfold wview. rewrite E. discriminate.
  - exists b0. split; [unfold mrd; rewrite E; exact SR|]. unfold wview in *. rewrite E. exact WV.
Qed.

Lemma RHEAP_libc_head : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells psegs m 0x5ed58 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_facts ()) [] "#&1;p%1p%2p%3p%4p'2g00e4g009^S10g00fNS11O1g00gog00iLp,4CE__p,4RN__f2f1f0O5g00joS12g00kIS13Q13Q12Q10Q11O1!s-'g002nS14g00leS15Q11f0f4O3Q!s:$9DS16Q13g00mPS17f!sY%niS18f5O1!sN&10?S19!tV21f3O4g011_S1:g013BS1;f1g014iS1<f5O1f0O4O2O2O2i203LB0pB0120O2i212st!s4$1Q!u:$00S1=g000SS1>g0011S1?Q!s%$g001VS1@O1O1S1AO1S1BO1S1CO1S1DQ1D!un$!s/5=Q1>Q!sk'Q1BO1!sh%EO1S1FO1S1GQ1Gg016AS1Hg017ZS1If6g007IS1JQ!tO-7gS1KQ1K!s7$!s+2!s//!s5+!t|&L!tC%!s$1S1M!s/'NO1S1OO1S1P!s7%Qg00;QS1Rg0191S1Sg01:IS1Tf3O1Q1RQ1SQ1Tf2!s3/1!s3-g00<QQ1Cg003eS1UO2S1VO1S1W!sI%g01;aS1Xf0!xX$<1S1YQ1SO1O3O3S1ZO3S1[O3S1\O3S1]O4i223tm1!wr$!x7$33sec!s5$3O2i243thr!s5$4O2i253cd!xG%5O2f0!zT9Q14Q!zJ'6!yz$Q!zE$Q!z@%Q18f7!z;&Q!z665O4Q1:Q1;f1Q1<f7!z#/!yx'!tDB7!tD2!vn$8f8!tD<2f6!tD+2Q1<f8!tD5!zF:!s/+G!s%$HQ1If:Q1QQ1]O4!vv'!vo'!vh'!va/!u559!u524!u5%:!u5<4f8!u5+4Q1<f:!u5/!t%,1f:!t%25!t%%;!t%<5f9!t%+5Q1<f;O1f1!t%%!v0N>!v0O!tz$3f<!tz28!tz%>!tz<8f<!tz+8Q1<f>O1f4!tz'!sp-9!sp%?!sp<9f=!sp+9Q1<f?O!zW$!ujPB!ujO!ti';!ti%A!ti<<f@!ti+<Q1<fBO1f8!ti%!sU6=fA!sU+=Q1<fCO1!xA%!u>LF!u>O!tN3?fC!tN+@Q1<fFO1!wm%4g01=9S1^!sX&fA!u9$g01>_S1!sg+AfE!#:F&@CS1`!s>'E!sT'AkS1a!sT6CQS1b!s7$2g01E8S1c!s4%!s$'!uyNJ!uyL1Q!uG,C!wZ&!uB+DfH!xD&!u=+H!sJ&a!sJ5b!s2$2Q1c!s/%!u-,!sz/EfI!sz3I!sz3!sJ,b!s2$!sz$!s/$!v$TN!x{O!ts+GfK!ts3L!ts3HfL!ts+H!sE%c!s/%!um-!se+M!se3IfM!se+I!sE%c!s/%!uXRR!uXO!t^+O!t^&!si$Pg01F_S1d!#=O&Xg01H@S1eQ1UO1O1Q!#=,'S1f!{s$!s`-I[S1g!#>1,1KA!s]6h!s]3L\S1i!#>E'NAS1jQ1eQ!#@x,!s%-E!#@F4!t'/k!t'3OYS1l!tb'jQ1eg01Q<S1m!s`3nO!s]+Q1m!sX+g01R!wq'!sY3o!#:G/!x?+MfQ!x?+MfQ!x?%!s/$!x?RV!x?KpB1000f0!xw,dQ!we1SQ1gQ!wA1SQ1iQ!vO1SQ1lQ!v$-S!v$$!u]1!s?$T!su5T!su5T!su2T!su/!vR1QfU!vR+QfU!vR%!s/$!vRRZ!vRZV!uH5W!uH5W!uH2W!uH=TfX!uH+TfX!uH%!s/$O2O2g01T7S1pfY!t~$Yg00A^S1q!#DE%qO1g00GnS1rg008LS1s!s8$HLS1tQ!s3&KXS1ug00INS1v!s;'J9S1wg00JXS1xQ1xg00K8S1yg00L<S1zQ!sQ&Q1wQ!sG$Q!sB%`S1{Q1sg00MKS1|Q1sQ1QO2S1}g00MnS1~Q1}O4g00O8S20O7Q!sr9Q!sm$Q!s]$OXS21Q!ss&!~+5KQ!#K7&!s$'S22O2S23O4Q20O7O7g00RJ!t5,yO2S24g00Rlf0f2g00S^S25g00T8S26g00TXS27O2Q16Q!s6$U8f0f2O2Q27O3dg00Ud!t\$Uf1O3O4S28i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!#QW$3IS29!x$$QO2g004mS2:Q1QQ2!xL$f0i297__arith!s^$9O3!zq-4Q16g01UfQ1DO1S2;g01VHS2<!{$$g01W[S2=Q1QO1S2>O3g01XmS2?Q1Df0O2S2@O3g00Z`S2A!ua$;g01YOS2B!{i%!sZ%0PbS2C!t1&DO3O1O2i2:1b!{i$:!|e04!sm%Q!tQ%[!sh$Q2@O3Q!t0'Q!t'%!sA'!sv&!sq%!}VN_!#:CN!tg4]!tg=]!tg1!s`3^!sE&!vb$1O2S2E!sj5^!sj/!uKNc!#GWP!tc+`!tc/3O2S2F!tc5a!tc1pfb!|[$KQ!#TJ%2GQ1YQ!#3A-Q1r!|?&!#32$Q1u!}a9!}xAQ1~!}s&2GO2S2H!}M&!s^A2HQ21Q!}z-Q24Q28!|m%!|a%!|X+Q!|S%2GO2Q2:Q2G!|N+!|C:!vY,cQ2=Q2GO1S2I!y$:cQ!sA%!zi0!{\>dQ!sq<d!sq7!y7Nh!{\`f!tg=f!tg1!s`3g!sE&!{R6g!s`/!uANl!{RZi!t>&!{H6j!tY1pfk!#8}&KQ1OO1S2J!{P%K!{P~!{P&KO2S2L!{PIL!{PUK!{P&K!{PMl!{P$KO1S2M!xt:lQ!sA%!{PKmQ!sq<m!sq7!y5Nq!{P`o!tg=o!tg1!s`3p!sE&!{P6p!s`/!uANu!{PZr!t>&!{P6s!tY1pft!#AO,KQ1NO1S2!s'$O!{X%P!{X~!{X&PO2S2Q!{XIQ!{XUP!{X&P!{XMu!{X$PO1S2R!x|:uQ!sA%!{XKvQ!sq<v!sq7!y=Nz!{X`x!tg=x!tg1!s`3y!sE&!{X6y!s`/!uAN~!{XZ{!t>&!{X6|!tY1pf}!#@L%!{H'S!{H~!{H&SO2S2T!{HIT!{HUS!{H&S!{HM~!{H$SO1S2U!xl:~Q!sA%!{HJp+01@Q!st;!sD/!{NZp+01D!{Q_p+01B!tp@B!tp1!sf6C!sH&E!sf8C!sf/!uPQH!{`Yp+01E!tD&F!tb8F!tb1pp+01G!#@m+!#8;$V!{q%W!{q~!{q&WO2S2X!{qIX!{qUW!{q&W!{qL!wC%2=Q2WO1S2Y!y4=HQ!sD%!{wNIQ!sw?I!sw7!yMQM!{wcK!tp@K!tp1!sf6L!sH&!{w9L!sf/!uPQQ!{w]N!tD&!{w9O!tb1!{w$P!#8b&!{o&Z!{o~!{o&ZO2S2[!{oI[!{oUZ!{o&Z!{oPQ!{o$ZO1S2\!y+=QQ!sD%!{oNRQ!sw?R!sw7!yEQV!{ocT!tp@T!tp1!sf6U!sH&!{o9U!sf/!uPQZ!{o]W!tD&!{o9X!tb/g01ZLfPfGf>!$+v$!tV+6!{j$DO1S2]g00:>S2^f0O!$0%$DfQ!s-&H!s-&?!s-&6!|Q$!s]$_O3!s$'i2;1w!u#$;!yG&!t3'2]Q!s~0R!s-&I!s-&@!s-&7Q!sv/!sq%!voQ!#a8O!tj8T!s-&K!s-&B!s-&9!tj0!#|;$\9S2`!tH&^!#lR&g01]SS2a!s>-g01^hS2bg01_HS2cQ1h!#4:$dO4!uVQ!#aCLvQ!ti+`!#n=,g01`dS2e!tQ$S2fg01b>S2g!sQ&a!t|%cVS2h!sI&iO4Q!uD+bQ1gQ!u,Ug!u,K!#pG'2fQ!tc+d!tC$!tV0e!tV'g01e3S2jQ29g0062S2k!#8>&!#Zv%lQ!w?$eNS2mQ1DQ2iO2S2nO1O2g006l!#Af&!$9t$2o!s6$EO1S2pO2S2qO2S2rg01enS2sg01fMS2tf0Q2n!#ly%!}K-hQ2=Q2kQ!tC$f1O1O2O1O3g01feS2u!tM%f1!{D%1000i2<1ipB112<S2vQ!u>$Q1UQ2lO2S2wQ14Q2rQ2vO2f!sn$0?WS2xg01gCS2yQ2tQ2xg00?8S2zQ2xO1!#8i$1U!u<$@O1O2S2{g01gnS2|Q2sQ1s!s\$bQ2:g01hSS2}Q2x!tB$5Q1sQ1UO2S2~Q!sv&!sn'!sD'!s|+30O<!#<8D!#;y?|!t>+31Q!#r'/!t1&2!#;\%S33!#;];2{!#;E'4!v-%!w`$eO5!wc3f!wc/!vK&S34O1O3Q!wb'Q2x!~=$!wO%!sS&dO2Q!xv$3!uz%!#<w$Uf0O2S36Q2:f0!sK$O2!#705i!tD+f!x|&!#7<%!xo%!xj&37!tA$!x_$35Q37!x_%!w]$y!t@+!vK&8!xQ&2b!wl'O1S39O2S3:!#:^$38Q2{O2S3;g01i5S3<Q38Q3:!s?%g01i^S3=!s:$8Q25p-0Q38O2O3Q2!wJ%s!t1$sf0i2=1x!}T$=!s9%Q1sg01jDS3>Q2:f1f0O2O1i2>1y!sM$>!sS%S3?!u#%Q2~Q39!xD'g01jbS3@!zH&!t9&bQ2b!t<$!t7&!s1-2s!z8&2bf0!#?#'=S3A!z`430O<O<O6!#Cfw31Q1~Q31!#C[&33!#C1=3;!zR-!wU&!wx%!y<$eO5!y?6g!z],!xU%B!yC-g008jS3C!#6rM!#jjIfzQ!s}9!st1k!st$!$Gd&}O1Q1\O3!t';fq!s{1!sr1j!sr0|O!$He,!wC$[O3!t%5fh!sy$!sp1i!sp0{!sp/r!s3/iO1Q1Z!#=S%!t#&f;g01kGS3D!#;p+h!sv0z!si/q!s3/h!s3,!$JB%Q1X!$?L$!$J8+!s$%S3E!#:W-!t0$2bQ2cQ3!$35$4S3FQ3DQ2e!s8$S3G!#;@+!sT%h!sQ%4S3HQ3Dg00@^S3I!yo$!s+73IO2S3JO2S3KO2S3LO2g01kbS3MQ3D!sH$LQ!s2,K!s2-J!s2-I!s2$MO4!s$'Q3Geg00=7S3NQ2]!#AN%_!s-&V!s-&M!s-&D!#Af,S3OQ2]!uM,!w}+Df{!s-&r!s-&!$6j$DQ1Vg01l>S3PQ1Df0!#B[/O4i2?1l!x5$?!vY$!#5s$QO2S3Q!#6+%2k!w0'm!sv$!t+$z!s-&q!s-&h!t<+Q3O!t,+2!#<5$qO2S3RQ2sQ!#>-$!sn-!u+=!s7&`!s-&!y4%DfN!s-&E!u?1!t>'2S3S!#:M2j!~n&!u<$!#?2&S3T!#:L'!sx%|!s-&s!s-&j!tY3a!s-&X!s-&O!s-&F!tY6!#@%-!#:8&UO2!#=~`!#69$1}!#69&!#64;Q!#64&S3V!zD$RQ3UQ2y!x=1z!s%:!#;M%WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O2S3_!xO&`!t+,1JQ1BO1S3aO2S3b!sG&c!#;Z,9!#:9/9!s=&3>Q29!#;P&!sC$!#;K%Q3_Q3bg01l[S3d!#;7+!#;@+k!#;=9!t5/k!sS'5!#<j$mAQ!#<u&mdQ2k!tH&4O2i2@1m!s]$@i2A1n!s1$AS3e!uT$Q!#CJ&QO2Q3^Q3aQ!#<wM3AQ3]Q3a!sk&!vB%fO<S3gOBQ2q!s%$!#=@$qO2O<g00@6Q2oQ2p!#Ej'2oO2!#F_&!s<-q!#In&!s+%!sH'oO2S3hQ3Ig00A:!sq%f1O3pB0000i2B2Ha!tk$BQ!sM$!s^'!su/12B!z{`g00QDS3i!v?$}!#Ex%!ur%jO3Q1~g00P?!sD$!#[A$!u'$kQ1FO3!{VDc!{V'i2C6__sat!sM%Ci2D!s6%9!s6$DO4S3lQ3ReQ2sQ3S!#4A'3]!#KI4lQ!#3%3~!s-&u!s-&l!#3%2c!s-&Z!s-&!#UN+!#3%:i2E2H!#L#$Ef1!#HF%3]O2fy!t_3k!#4v-!#HE%!#HB,!t8%}!s-&t!s-&k!tq3b!s-&Y!s-&P!s-&G!tq6!#I;%e!y3$E!vL$!#Lc$zf0O1!vT8n!ts1zf!$>3$!tw4p+01A!tI&w!s-&n!tz3e!s-&\!s-&S!s-&J!tz8!t:%!#6u$12Ef0!ty%!#FZ$!vq$r!t|3m!t|,39!ts9!#YI&v!s-&m!ts3!$M\$Df[!s-&!#Z2+!ts8!x#%!vt9!vw&O1S3m!v|720!v|2!w#+S3n!w+;C!t^&y!s-&p!u73!$O3$Df^!s-&U!s-&L!u773n!w$33W!v{%k!v{3o!t{03W!to;!#[_&x!s-&o!to3f!s-&!#A`&!#\H+!to7W!v{;3mO1S3o!vw82!vw33nO1S3p!u&;E!tQ&!#@N1!u&,!#@W%!#@N5!u&7p!vs4X!tu$S3qQ2!~g$1sQ34!#<M,K!#Y^&3rO2S3sO3S3t!sO'BQ!s7%u!#<`+!s@$O1!#:2/!s9+!s[$>!s7%f1f0!#S\$!#<m-4!s{$!#<h]3eQ2l!s%$!#:y$lO2!#4t&Q1U!#<-Q!#Y]%~O<OBQ3sQ3!#R:&3s!#;x$1nHS3vQ3qQ2:Q3r!#9_%wQ!#ZX3Q2}!w2$r!sg'!vl$x!#=8%3fO<f0O4Q3w!#C@a!#;>$|!uq+3!#\s$__S3yQ!#;\2!tR$z!#;>Eu!#Cn+{i2F3Hi!s6%FO4Q3tg00WdS3!sz%4!t1$!{[13Q2=f0!{E%?!z|%O2O3i2G1z!w3$Gf;Q3sf0O6i2H1H!t&$H!sl31!~E1X!|A;!#JY9!|A,!#Jb%!#Lw5!|A7X!~E<oO1S3}!~E84!~E4pO1S3~!u&;G!tQ&!#<D1!u&,!#<M%!#<D5!u&7~!~E4Y!#6:$f!wa7!vs-Y!to;F!t>&!#L'1!to,!#L4%!#L'5!to7Y!vs<}O1S4!#A_726!vs4~O1S4!#>5;I!s1,!#<K1!u,,!#<T%!#<K5!u,64!#>433Z!vv%_!tz35!vv1Z!tr;!#q_&!#Cx1!to,!#D%%!#Cx5!vv7Z!vv;40O1S42!vv88!vv341O1S43!u&;K!s1,!#<A1!u,,!#<J%!#<A5!vv73!vv4[!vv%X!tz37!vv1[!tr;J!s1,!#D+1!tr,!#D5%!#D+5!vy7[!vy<2O1S44!vy8:!vy43O1S45!u,;M!s1,!#4u1!u,,!#XY1!#4u,!vy75!vy4\!vy%Q!tz39!vy1\!tr;L!s1,!#Cy1!tr,!#D&%!#Cy5!vy7\!vy3!vv%4!#Iq&3v!s9'5O1S46!s<%2:Q2k!s%:b!%&@$!#nW&!s0j3aO2S47!#=t846!#@4$f0!sX,!#?0$S48Q!s%8!#[l%1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1!#@G%!#@J'2z!#@J%48g01noS4@Q45Q4?!sO>Q4@Q43Q4>!sJC1Q4=!sJB3~Q4<!sJCpQ4;!sJCnQ4:!sJB!#KB$Q49!sNAf1!xf'!#n>'!#8i$<!s$1!#BR247g01oSf2O1!#W7&bf2!x,$-0!t8$!#Bp0g00GPQ1sf1O2S4AQ!$ja+HjS4B!#nhYg00NU!t<$@O2S4C!#vG&4DQ2CQ1xO1Q!t&Xi!s+Q4CQ32O3!s'G21Q3j!#Di'!tr%g00c@!t]7f3O6O8O8!#E::i2I4__x!#J+$Ii2J4__p!s4%J!wM&36!~Q>f!~Lyf3!#]~-pB112I!s+$J!$1V32>!#S:4!s%5f4O1!s$4!#6e-2_f4O3O3Q2bf4O1f1f2O4!#\c&K4cstr!s4$K!#HO$!tS3;!tS046O!#7k9N!s1,!#Pq1!#7k+!#jJ1!#Pq,!#9_66!#7k,!s+$<f0O1n0112A0102011112A!sA$A!sA~!sA~!s;$!uX/O4O4!#rZ1!vA%!#nu>PQ1DQ3!#G>14eQ2^f;O1f:O6Q3HeO4Q3DQ!#p'$3`!~w$4Q!$$J&3^O2O2S4E!#z45!#nD+!$$M$S4FO!$$P74GO2Q!#k~%`Q4GQ3l!~`$EQ3v!$%i+1O2S4HQ2:f1!tE$S4!%/}%!s;+a!tZ%JQ3<Q4HQ4I!sA+!#SS-aO1S4KO2Q3=!sL$H!$$T%4HO2Q16!s1%Q4HO3eO!$$c4!sl&2:Q3?f1f!#81%f!}]$^Q4KQ3gO<O6!#7v$JQ!#7[4Q!#7O+!#6F;!$#K84D!#6`@4C!#5`/!#5b-208S4L!#7[T4CQ3y!$$I,!sj^2!sjfk!sjfz!sje!$33+AO1S4MO2!szoLO1S4N!szq?!#^}+O1S4O!t+,!smPK!sm1P!sm+!s$2!#<K;!#<C$Q!#3J1!}n$g020\S4Q!#_z&Q1UO3Q!s6/!#;V%!s;02o!s613r!s614M!s62N!s62OO3!s3,P!#|@$!s$,S4R!#<_-f0f3f1O2!#;L$!#;>%4R!sw,2!u+22!u+72!u+22!u+22!u+22!u+22!u+/2!u+4!#705l!#70+3!#<t&DO3O1!#>z$1sf3!u/%3N!wb$U!xk$!#7z6oQ!#7k0!#9w'!$3r/!#8d$f{!sg6!#p<,1U!tZ0!#=H%f4f0f3O7!s4$Hf0O1!up,3!vm73!vm23!vm23!vm23!vm23!vm/3!vm5!sO+4!tL74!tL24!tL24!tL24!tL24!tL/4!tL2!v^@f5!x995!tu-!x>&!s6%!xC;21!xC?!$/G%!#Ec'2:!sv+!xU&t!sy6!#qm,!sa+!xZ66f0f5!xZ95!vw25!vw25!vw25!vw25!vw/5!vw3!sM+6!t526!t526!t526!t526!t5/6!t50!v5@f7!x+97!t^%!x#%2o!wz<3!}?@hQ2:Q2o!wh'm!sg6!#r^-o!wc88f0f7!wc97!vD27!vD27!vD27!vD/7!vD1!sK+8!s{28!s{28!s{28!s{/8!s{-!ud@f9!w?99!tL%!w?%3r!w?<5!|;E3rO2S4S!#q@&^O2S4TO2S4UQ3vQ4UQ14Q4SQ3wO2S4VQ3<Q4SQ4TQ!sY+!#Eu'S!s:$!#Eu$S!#Eu+SQ4S!#EuD!tK$rQ3x!#Ep5VQ3{!#:^%3uQ!#p@%B!so$!uh46!#pC,D!#v#'Gf=!#p8%!#p3%!s_54Q2=Q3s!yq6:f0f9!yq99!xd29!xd29!xd/9!xd/!sI+:!si2:!si2:!si/:!si+!u8;!yM%;!yM9;!t:%!yM%4M!yM<7!yME4M!#6]$4M!}n'h!wT:!}n&4M!}n8<f0f;!v{9;!v$2;!v$/;!v$,!sG+<!sW2<!sW/<!sW&!tt@f=!vW9=!t$%!vW&N!vW<9!vWFN!vW&N!vW'a!so6!#ms,4N!vW8>f0f=!vW9=!un/=!un'!sE+>!sE/>!sE$!tP@f?!v39?!sn%!v3&O!v3<;!v3;S4W!v6-O!v6&O!v6'Z!sr6!#m0,4O!v68@f0f?!v60!t|+P!t|,PQ!tJ0!%/F%4P!tJ'Q!tJBP!tJIn2001000010211000!s'$!sF~!sFU1!sFUi2L1EpB212L!uo%!x=%!$Lj$Fe!$Lx+i2M2W3!sP$Mi2N2R!s2%Ni2O3NLW!s]$Oi2P3NLB!s3$Pi2Q2_H!s2$Q!$C6$!u9-12!s/$!to+!sF<i2R3Ht!$Ch$R!s+$2!sS+1!sS,12=!sS$S1e!tf$Si2T2W!x,%Ti2U2R!s2%U!sc'11!tX9i2V2b!sR%V!t7=!t2'W2W6!sR$Wi2X2R!s2%X!t2EY2b!sR%Y!t2EZ2W5!sR$Zi2[2R!s2%[!t2E\2b!sR%\!t2E]2W!$Uy$]i2^2R!s2%^!t2E_2b!sR%_!t2E`2W!#rm$`i2a2R!s2%a!t2Eb2b!sR%b!t2Ec2W!#>d$ci2d2R!s2%d!t2Ee2b!sR%e!t2Ef2W!s^%fi2g2R!s2%g!t2Eh2b!s2%h!t2Ei3_H!$rk$ii2j3_H!ux%ji2k2N!}`%k!sl7!t@1l3_H!uM%l!sSC!sF+!}W:i2m3_H!s3%m!sSC!s+$!~RCli2n4MREP!s4$n!szH!tHi!sL%0!sL7!wL'!sL+1!sLH@i2o2!#5N%oi2p1s!s1$po").
Qed.
End WithCeiling0.
