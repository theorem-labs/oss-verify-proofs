(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16 H_bounded H_take H_fill H_hget H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_model A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_stageSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma fill_bytes_fb : forall k x acc, fill_bytes k x acc = (rev acc ++ fb_list k x, fb_last k x).
Proof.
  induction k as [|k IH]; intros x acc; cbn [fill_bytes fb_list fb_last].
  - unfold rev'. rewrite <- rev_alt, app_nil_r. reflexivity.
  - rewrite IH. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma fill_bytes_post : forall n r, fill_bytes n r [] = (fb_list n r, fb_last n r).
Proof. intros n r. rewrite fill_bytes_fb. reflexivity. Qed.

 

 
Definition pword (slot : N) (cs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) cs (0, 0, 0))).

Section Sim.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

   
  Lemma hscan_sim : forall (k : nat) (i : N) (b kind : Z) (hs : list (handle DslZlibS.zobj)) (cs : list (Z * Z * Z)),
    hs_rel hp hs cs -> length hs = 16%nat -> 0 <= b ->
    match hscan Lz k i (Z.to_N b mod 16)%N kind hs with
    | Some slot => exists p, hget_scan cs (b + Z.of_N i) k kind = Some (kind, p, h_n (nthN slot hs h_empty))
                             /\ hp (h_p (nthN slot hs h_empty)) p /\ 0 <= p < 2^64 /\ (slot < 16)%N
                             /\ p = pword slot cs /\ h_kind (nthN slot hs h_empty) = kind
    | None => hget_scan cs (b + Z.of_N i) k kind = None
    end.
  Proof.
    induction k as [|k IH]; intros i b kind hs cs HR LEN B0; cbn [hscan hget_scan]; [reflexivity|].
    change (DslState.DSL_HANDLES Lz) with 16%N.
    pose proof (hs_rel_length hp hs cs HR) as LC.
    set (slot := ((Z.to_N b mod 16 + i) mod 16)%N).
    assert (SLT : (slot < 16)%N) by (subst slot; apply N.mod_upper_bound; lia).
    assert (ES : Z.to_nat ((b + Z.of_N i) mod 16) = N.to_nat slot).
    { subst slot.
      replace (N.to_nat ((Z.to_N b mod 16 + i) mod 16)) with (Z.to_nat (Z.of_N ((Z.to_N b mod 16 + i) mod 16)%N)) by lia.
      f_equal. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, Z2N.id by lia. cbn [Z.of_N].
      rewrite Zplus_mod_idemp_l. reflexivity. }
    rewrite ES.
    destruct (nth_error cs (N.to_nat slot)) as [[[k0 p0] n0]|] eqn:E.
    2:{ exfalso. apply nth_error_None in E. lia. }
    pose proof (hs_rel_nth hp hs cs (N.to_nat slot) h_empty (0, 0, 0) HR ltac:(lia)) as HRn.
    rewrite (nth_error_nth _ _ _ E) in HRn. rewrite <- nthN_nth in HRn. destruct HRn as (Hk & Hp & Pr & Hn).
    subst k0 n0.
    destruct (Z.eqb_spec (h_kind (nthN slot hs h_empty)) kind) as [EK|NK].
    - rewrite EK. exists p0. split; [reflexivity|]. split; [exact Hp|]. split; [exact Pr|]. split; [exact SLT|].
      split; [| reflexivity]. unfold pword. rewrite (nth_error_nth _ _ _ E). reflexivity.
    - replace (b + Z.of_N i + 1) with (b + Z.of_N (N.succ i)) by lia. apply IH; assumption.
  Qed.

  Lemma hget_sim : forall (kind : Z) (d : DS) c, REL d c -> vm_wf d ->
    let '(g, d1) := hgetD kind d in
    REL d1 (set_pc c (u8_pc c)) /\ vm_wf d1 /\ dkeep d d1
    /\ match g with
       | Some (slot, e) => e = nthN slot (d_h d) h_empty /\ (slot < 16)%N /\ h_kind e = kind /\
                          exists p, hget_res c (to_bytes (d_prog d)) kind = Some (kind, p, h_n e) /\ hp (h_p e) p /\ 0 <= p < 2^64
                                    /\ p = pword slot (mv_h c)
       | None => hget_res c (to_bytes (d_prog d)) kind = None
       end.
  Proof.
    intros kind d c R WF. unfold hgetD, choiceD, hget_res.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A & R1 & W1 & K1). destruct (u8D d) as [b d1]. cbn [fst snd] in *.
    change (DslState.DSL_HANDLES Lz) with 16%N. change (N.to_nat 16) with 16%nat. cbn [N.eqb].
    assert (EH : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & ? & _); assumption).
    rewrite EH.
    pose proof R as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A in BR.
    pose proof (hscan_sim 16 0 b kind (d_h d) (mv_h c) HSR (vw_h_len _ WF) ltac:(lia)) as S. rewrite Z.add_0_r in S. rewrite <- A.
    split; [exact R1|]. split; [exact W1|]. split; [exact K1|].
    destruct (hscan Lz 16 0 (Z.to_N b mod 16) kind (d_h d)) as [slot|]; [| exact S].
    destruct S as (p & HS & Hp & Pr & SLT & PW & HK). split; [reflexivity|]. split; [exact SLT|]. split; [exact HK|].
    exists p. split; [exact HS|]. split; [exact Hp|]. split; [exact Pr| exact PW].
  Qed.
End Sim.

 
Implicit Types (d : DS).
Lemma choiceD_prstep : forall n d, prstep d (snd (choiceD n d)).
Proof. intros n d. unfold choiceD. pose proof (u8D_prstep d). destruct (u8D d); exact H. Qed.
Lemma fillD_prstep : forall n d, prstep d (snd (fillD n d)).
Proof.
  intros n d. unfold fillD. rewrite fill_bytes_post. cbn [snd].
  exists (d_pc d), (fb_last (N.to_nat n) (d_rng d)). split; [destruct d; reflexivity|]. split; [lia|]. intros R. apply fb_last_range. exact R.
Qed.
Lemma hgetD_prstep : forall kind d, prstep d (snd (hgetD kind d)).
Proof.
  intros kind d. unfold hgetD. pose proof (choiceD_prstep (DSL_HANDLES Lz) d) as A. destruct (choiceD (DSL_HANDLES Lz) d) as [start d1].
  cbn [snd] in *. first [exact A| destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)); exact A].
Qed.
Lemma upd_pr_h : forall d p r, d_h (upd_pr d p r) = d_h d. Proof. intros; destruct d; reflexivity. Qed.

 
Lemma prstep_steps : forall d d', prstep d d' -> d_steps d' = d_steps d.
Proof. intros d d' (p & r & -> & _ & _). destruct d; reflexivity. Qed.

 
Lemma pws_pword : forall c slot, (N.to_nat slot < length (mv_h c))%nat -> nthN slot (pws c) 0 = pword slot (mv_h c).
Proof.
  intros c slot LT. unfold pws, pword. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.

Section Hit.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsUS m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).

   
  Definition hsrc_of (kind : Z) (d : DS) : list byte :=
    match fst (hgetD kind (snd (choiceD 3 d))) with
    | Some (_, e) => match h_p e with Some o => to_bytes (zobj_bytes o) | None => [] end
    | None => []
    end.

  Lemma stage_hit : forall m (d : DS) c LA LBL PAY CFG kind,
    (kind = K_RAW \/ kind = K_ZBUF) ->
    librep m d (pws c) LA LBL -> vm_rel hp PAY CFG d c -> vm_wf d ->
    forall slot e o, fst (hgetD kind (snd (choiceD 3 d))) = Some (slot, e) -> h_p e = Some o ->
      exists bs p A t, (o = ZO_raw bs \/ o = ZO_zbuf bs) /\ zobj_bytes o = bs /\ h_n e = zlength bs
        /\ pword slot (mv_h c) = A + 16 /\ In (p, A, t) (lib_arena LA) /\ 16 + zlength bs <= t
        /\ bytes_at psegsUS m (A + 16) (to_bytes bs) /\ hsrc_of kind d = to_bytes bs.
  Proof.
    intros m d c LA LBL PAY CFG kind HK LR REL WF slot e o HG EO.
    pose proof (u8_sim hp PAY CFG d c REL WF) as (_ & R1 & W1 & K1). unfold choiceD in HG |- *.
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in *.
    pose proof (hget_sim hp PAY CFG kind d1 _ R1 W1) as HS.
    destruct (hgetD kind d1) as [g d2] eqn:EG. cbn [fst snd] in HG. subst g.
    destruct HS as (_ & _ & _ & Ee & SLT & HKe & p & _ & _ & _ & PW). vmcbn_in PW.
    assert (EH : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & ? & _); assumption).
    rewrite EH in Ee.
    assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). Lia.lia. }
    pose proof (LR_KINDS m d (pws c) LA LBL e LR INe) as (_ & _ & _ & _ & KR & KZ).
    assert (OB : exists bs, o = ZO_raw bs \/ o = ZO_zbuf bs).
    { destruct HK as [-> | ->].
      - destruct (proj1 KR HKe) as [bs Hbs]. exists bs. left. congruence.
      - destruct (proj1 KZ HKe) as [bs Hbs]. exists bs. right. congruence. }
    destruct OB as [bs Ho].
    pose proof (LR_BYTES m d (pws c) LA LBL slot o bs LR SLT ltac:(rewrite <- Ee; exact EO) Ho) as (EN & BA & pA & A & t & INA & EA & SZ).
    assert (PWE : nthN slot (pws c) 0 = pword slot (mv_h c)).
    { apply pws_pword.
      pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
      rewrite <- (hs_rel_length hp _ _ HSR), (vw_h_len _ WF). Lia.lia. }
    rewrite PWE in BA, EA.
    exists bs, pA, A, t. split; [exact Ho|]. split; [destruct Ho as [-> | ->]; reflexivity|]. split; [rewrite Ee; exact EN|].
    split; [exact EA|]. split; [exact INA|]. split; [exact SZ|]. split; [rewrite <- EA; exact BA|].
    unfold hsrc_of, choiceD. rewrite EU. cbn [fst snd]. rewrite EG. cbn [fst]. rewrite EO. destruct Ho as [-> | ->]; reflexivity.
  Qed.
End Hit.

 
Section SimS.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

   
  Lemma fillpath_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d -> (Z.of_N cap <= 65535) ->
    let r := (let '(n, d3) := boundedD cap d in if (n =? 0)%N then ([], d3) else fillD n d3) in
    to_bytes (fst r) = fst (fill_src c (to_bytes (d_prog d)) (Z.of_N cap))
    /\ REL (snd r) (snd (fill_src c (to_bytes (d_prog d)) (Z.of_N cap))) /\ vm_wf (snd r) /\ dkeep d (snd r).
  Proof.
    intros cap d c R WF HC. cbv zeta.
    pose proof (bounded_sim hp PAY CFG cap d c R WF) as (A & R1 & W1 & K1). destruct (boundedD cap d) as [n d3]. cbn [fst snd] in *.
    unfold fill_src. unfold bounded_val, cap_clamp, DSL_BUF_MAX in A.
    replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
    rewrite <- A.
    destruct (N.eqb_spec n 0) as [->|NZ].
    - cbn [Z.of_N Z.eqb fst snd]. split; [reflexivity|]. split; [exact R1|]. split; [exact W1| exact K1].
    - replace (Z.of_N n =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd].
      unfold fillD. rewrite fill_bytes_post. cbn [fst snd].
      pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
      assert (ERNG : mv_rng c = d_rng d3) by (decompose [and] ER; congruence).
      replace (N.to_nat n) with (Z.to_nat (Z.of_N n)) by lia. vmcbn. rewrite ERNG.
      split; [reflexivity|]. split; [vm_rel_from R1|].
      split; [| eapply dkeep_trans; [exact K1| repeat split; reflexivity]].
      destruct W1; constructor; dvcbn; try assumption. apply fb_last_range. assumption.
  Qed.

   
  Lemma stage_sim : forall (cap : N) (kind : Z) (d : DS) c (hsrc : list byte),
    REL d c -> vm_wf d -> Z.of_N cap <= 65535 -> kind <> 0 ->
    (forall pv, hp None pv -> pv = 0) ->
    (forall slot e o, fst (hgetD kind (snd (choiceD 3 d))) = Some (slot, e) -> h_p e = Some o ->
        pword slot (mv_h c) <> 0 /\ h_n e = zlength (zobj_bytes o) /\ hsrc = to_bytes (zobj_bytes o)) ->
    to_bytes (fst (stageDf cap kind d)) = fst (stage_res c (to_bytes (d_prog d)) (Z.of_N cap) kind hsrc)
    /\ REL (snd (stageDf cap kind d)) (snd (stage_res c (to_bytes (d_prog d)) (Z.of_N cap) kind hsrc))
    /\ vm_wf (snd (stageDf cap kind d)) /\ dkeep d (snd (stageDf cap kind d)).
  Proof.
    intros cap kind d c hsrc R WF HC KNZ HPN HIT.
    unfold stageDf, stage_res. unfold choiceD in *.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A & R1 & W1 & K1). destruct (u8D d) as [b d1]. cbn [fst snd] in *.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A in BR. rewrite <- A.
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    change (3 =? 0)%N with false. cbn [andb].
    replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ). cbn [negb andb].
    pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as M3.
    assert (EM : (Z.to_N b mod 3)%N = Z.to_N (b mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite EM in *.
    destruct (Z.eq_dec (b mod 3) 1) as [P1|N1].
    { rewrite P1 in *. cbn [Z.to_N N.eqb Pos.eqb Z.eqb].
      pose proof (take_sim hp PAY CFG cap d1 _ R1 W1 HC) as (T1 & T2 & T3 & T4). rewrite EPG in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| exact T4]]. }
    destruct (Z.eq_dec (b mod 3) 2) as [P2|N2].
    { rewrite P2 in *. cbn [Z.to_N N.eqb Pos.eqb Z.eqb].
      pose proof (fillpath_sim cap d1 _ R1 W1 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| exact T4]]. }
    assert (P0 : b mod 3 = 0) by lia. rewrite P0 in *. cbn [Z.to_N N.eqb Z.eqb andb negb].
    pose proof (hget_sim hp PAY CFG kind d1 _ R1 W1) as HG. rewrite EPG in HG.
    destruct (hgetD kind d1) as [g d2] eqn:EG. cbn [fst snd] in *. destruct HG as (R2 & W2 & K2 & HG).
    assert (EPG2 : d_prog d2 = d_prog d) by (destruct K2 as [? _]; congruence).
    destruct g as [[slot e]|].
    - destruct HG as (Ee & SLT & HK & p & HRES & Hp & Pr & PW). rewrite HRES.
      destruct (h_p e) as [o|] eqn:EO.
      + destruct (HIT slot e o eq_refl EO) as (PNZ & EN & EH). vmcbn_in PW. rewrite <- PW in PNZ.
        replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; exact PNZ). cbn [fst snd].
        split. { rewrite EH, EN. unfold zfirstn, to_bytes. rewrite firstn_map. f_equal. f_equal. unfold zlength.
                 destruct (Z.ltb_spec (Z.of_N cap) (Z.of_nat (length (zobj_bytes o)))); lia. }
        split; [exact R2|]. split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]].
      + rewrite (HPN p Hp). cbn [Z.eqb fst snd].
        pose proof (fillpath_sim cap d2 _ R2 W2 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG2 in *.
        split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| exact T4]]].
    - rewrite HG. cbn [fst snd].
      pose proof (fillpath_sim cap d2 _ R2 W2 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG2 in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| exact T4]]].
  Qed.
End SimS.

Lemma stageDf_prstep : forall cap kind d, prstep d (snd (stageDf cap kind d)).
Proof.
  intros cap kind d. unfold stageDf.
  pose proof (choiceD_prstep 3 d) as A. destruct (choiceD 3 d) as [pick d1]. cbn [snd] in A.
  assert (TL : forall d2, prstep d d2 ->
    prstep d (snd (if (pick =? 1)%N then takeD cap d2 else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3))).
  { intros d2 B. destruct (pick =? 1)%N; [eapply prstep_trans; [exact B| apply takeD_prstep]|].
    pose proof (boundedD_prstep cap d2) as C. destruct (boundedD cap d2) as [n d3]. cbn [snd] in C.
    destruct (n =? 0)%N; cbn [snd]; [eapply prstep_trans; [exact B| exact C]|].
    eapply prstep_trans; [exact B| eapply prstep_trans; [exact C| apply fillD_prstep]]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool.
  - pose proof (hgetD_prstep kind d1) as B. destruct (hgetD kind d1) as [g d2]. cbn [snd] in B.
    assert (B' : prstep d d2) by (eapply prstep_trans; [exact A| exact B]).
    destruct g as [[slot e]|]; [destruct (h_p e) as [o|]; cbn [snd]; [exact B'| apply TL; exact B']| apply TL; exact B'].
  - cbn [snd]. apply TL. exact A.
Qed.

 
Lemma fillD_bytes : forall n d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (fillD n d)).
Proof. intros n d. unfold fillD. destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x] eqn:E. cbn [fst].
  pose proof (fill_bytes_ok (N.to_nat n) (d_rng d) [] bytes_ok_nil) as B. rewrite E in B. exact B. Qed.

Lemma stageDf_bytes : forall cap kind d, dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (stageDf cap kind d)).
Proof.
  intros cap kind d DI. pose proof (vw_prog _ (di_wf _ DI)) as PB. pose proof (di_bytes _ DI) as HB. unfold stageDf.
  pose proof (choiceD_prstep 3 d) as (p0 & r0 & E0 & _). destruct (choiceD 3 d) as [pick d1]. cbn [snd] in E0.
  assert (PB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d1)) by (rewrite E0, upd_pr_prog; exact PB).
  assert (TL : forall d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d2) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (if (pick =? 1)%N then takeD cap d2 else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3))).
  { intros d2 PB2. destruct (pick =? 1)%N; [apply takeD_bytes; exact PB2|].
    destruct (boundedD cap d2) as [n d3]. destruct (n =? 0)%N; cbn [fst]; [apply bytes_ok_nil| apply fillD_bytes]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool; [| apply TL; exact PB1].
  pose proof (hgetD_prstep kind d1) as (p2 & r2 & E2 & _).
  unfold hgetD in E2 |- *. destruct (choiceD (DSL_HANDLES Lz) d1) as [start d1'] eqn:EC. cbn [fst snd] in E2 |- *.
  pose proof (choiceD_prstep (DSL_HANDLES Lz) d1) as (p3 & r3 & E3 & _). rewrite EC in E3. cbn [snd] in E3.
  assert (EH : d_h d1' = d_h d) by (rewrite E3, upd_pr_h, E0, upd_pr_h; reflexivity).
  assert (PB1' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d1')) by (rewrite E3, upd_pr_prog; exact PB1).
  destruct (hscan Lz _ 0 start kind (d_h d1')) as [slot|]; cbn [fst snd]; [| apply TL; exact PB1'].
  destruct (h_p (nthN slot (d_h d1') h_empty)) as [o|] eqn:EO; cbn [fst]; [| apply TL; exact PB1'].
  unfold zfirstn. apply bytes_ok_firstn. rewrite EH in EO.
  rewrite nthN_nth in EO. destruct (nth_in_or_default (N.to_nat slot) (d_h d) h_empty) as [HIN|HE]; [| rewrite HE in EO; discriminate EO].
  pose proof (proj1 (Forall_forall _ _) HB _ HIN) as HO. unfold hbytes_ok in HO. rewrite EO in HO.
  destruct o; cbn [DslZlibS.zobj_bytes]; try apply bytes_ok_nil; apply HO; [left| right]; reflexivity.
Qed.

Section HitS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsUS m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).

   
  Lemma stage_hit_sim : forall (st : PState) m (d : DS) c LA LBL PAY CFG kind,
    (kind = K_RAW \/ kind = K_ZBUF) ->
    librep m d (pws c) LA LBL -> vm_rel hp PAY CFG d c -> vm_wf d -> RHEAP st LA m \/ (forall p A t, In (p, A, t) (lib_arena LA) -> 0 < A) ->
    forall slot e o, fst (hgetD kind (snd (choiceD 3 d))) = Some (slot, e) -> h_p e = Some o ->
      pword slot (mv_h c) <> 0 /\ h_n e = zlength (zobj_bytes o) /\ hsrc_of kind d = to_bytes (zobj_bytes o).
  Proof.
    intros st m d c LA LBL PAY CFG kind HK LR REL WF APOS slot e o HG EO.
    destruct (stage_hit librep hp LR_BYTES LR_KINDS m d c LA LBL PAY CFG kind HK LR REL WF slot e o HG EO) as (bs & p & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HS).
    rewrite Eb. split; [| split; [exact EN| exact HS]].
    rewrite EA. destruct APOS as [HP|POS].
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_lib_arena _ _ INA)) as (R1 & _). cbn in R1. Lia.lia.
    - pose proof (POS _ _ _ INA). Lia.lia.
  Qed.
End HitS.

 
Lemma stage_same_arena : forall v payload cap kind hsrc,
  mv_arena (snd (stage_res v payload cap kind hsrc)) = mv_arena v.
Proof.
  intros v payload cap kind hsrc. unfold stage_res, take_src, fill_src, take_vmc.
  destruct (u8_val v payload mod 3 =? 1); [cbn; reflexivity|].
  destruct (u8_val v payload mod 3 =? 2). { destruct (_ =? 0); cbn; reflexivity. }
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|].
  - destruct (p =? 0); [destruct (_ =? 0); cbn; reflexivity| cbn; reflexivity].
  - destruct (_ =? 0); cbn; reflexivity.
Qed.
