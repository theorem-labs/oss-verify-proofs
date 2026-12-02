(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS SysState.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
Lemma tall_and : forall {R} (P Q : R -> Prop) (t : itree node (exc R)), tall P t -> tall Q t -> tall (fun r => P r /\ Q r) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.

Lemma dT_and : forall {A} (P : DS -> Prop) (m : MDP A) (Q1 Q2 : A -> DS -> Prop),
  dT P m Q1 -> dT P m Q2 -> dT P m (fun a d => Q1 a d /\ Q2 a d).
Proof. intros A P m Q1 Q2 H1 H2 d s HP. exact (tall_and _ _ _ (H1 d s HP) (H2 d s HP)). Qed.

 


 
Definition KB {A} (m : MDP A) : Prop :=
  forall x, dT (fun d => (d_blocks d, d_t d) = x) m (fun _ d => (d_blocks d, d_t d) = x).

Lemma KB_ret : forall {A} (a : A), KB (retD a).
Proof. intros A a bs. apply dT_ret. auto. Qed.
Lemma KB_bind : forall {A B} (m : MDP A) (f : A -> MDP B), KB m -> (forall a, KB (f a)) -> KB (bindD m f).
Proof. intros A B m f Hm Hf bs. eapply dT_bind; [exact (Hm bs)| intros a; exact (Hf a bs)]. Qed.
Lemma KB_get : KB getD.
Proof. intros bs. apply dT_get. auto. Qed.
Lemma KB_modify : forall f, (forall d : DS, (d_blocks (f d), d_t (f d)) = (d_blocks d, d_t d)) -> KB (modifyD f).
Proof. intros f Hf bs. apply dT_modify. intros d E. rewrite Hf. exact E. Qed.
Lemma KB_pure : forall {A} (f : DS -> A * DS), (forall d, (d_blocks (snd (f d)), d_t (snd (f d))) = (d_blocks d, d_t d)) -> KB (pureD f).
Proof. intros A f Hf bs. apply dT_pure. intros d E. rewrite Hf. exact E. Qed.
Lemma KB_liftP : forall {A} (ma : Monad.M PState A), KB (liftP ma).
Proof. intros A ma bs. apply dT_liftP. auto. Qed.
Lemma KB_unr : forall {A}, KB (unrD (A:=A)).
Proof. intros A bs. apply dT_unr. Qed.
Lemma KB_if : forall {A} (b : bool) (m1 m2 : MDP A), KB m1 -> KB m2 -> KB (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

Ltac kb_step :=
  first [ apply KB_ret | apply KB_bind; [| intros] | apply KB_get | apply KB_liftP | apply KB_unr | apply KB_if
        | apply KB_modify; kh_side | apply KB_pure; kh_side
        | lazymatch goal with |- KB (match ?x with _ => _ end) => destruct x end ].

Lemma KB_u8 : KB (@dsl_u8 PState bptr zt zobj).
Proof. unfold dsl_u8. kb_step. Qed.
Lemma KB_u16 : KB (@dsl_u16 PState bptr zt zobj).
Proof. unfold dsl_u16, DslPrimD.ret. repeat first [apply KB_u8 | kb_step]. Qed.
Lemma KB_flag : KB (@dsl_flag PState bptr zt zobj).
Proof. unfold dsl_flag, DslPrimD.ret, DslPrimD.modify. repeat first [apply KB_u8 | kb_step]. Qed.
Lemma KB_choice : forall n, KB (@dsl_choice PState bptr zt zobj n).
Proof. intros n. unfold dsl_choice, DslPrimD.ret. repeat first [apply KB_u8 | kb_step]. Qed.
Lemma KB_hget : forall kind, KB (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind).
Proof. intros kind. unfold dsl_hget. repeat first [apply KB_choice | kb_step]. Qed.
Lemma KB_fill : forall n, KB (@dsl_fill PState bptr zt zobj n).
Proof. intros n. unfold dsl_fill. kb_step. Qed.
Lemma KB_zalloc : forall n, KB (dsl_zalloc (T:=zt) (H:=zobj) raw_malloc Lz n).
Proof. intros n. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify. repeat kb_step. Qed.
Lemma KB_dup : forall p extra, KB (dsl_dup (T:=zt) (H:=zobj) raw_malloc Lz p extra).
Proof. intros p extra. unfold dsl_dup, DslPrimD.ret. repeat first [apply KB_zalloc | kb_step]. Qed.
Lemma KB_note : forall line, KB (dsl_note (ptr:=bptr) (T:=zt) (H:=zobj) ps_so set_so_ps Lz line).
Proof. intros line. unfold dsl_note, dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. repeat kb_step. Qed.

 
Definition JK {A} (j : Z) (m : MDP A) (V : A -> Prop) : Prop :=
  forall (d0 : DS), dinv d0 -> OKG d0 ->
    dT (fun d => d = d0) m (fun a d => (V a /\ MJ j d0 d) /\ (d_h d = d_h d0 /\ (d_blocks d, d_t d) = (d_blocks d0, d_t d0))).

Lemma JK_of : forall {A} j (m : MDP A) V, JAt j m V -> KH m -> KB m -> JK j m V.
Proof.
  intros A j m V HJ HH HB d0 D0 O0. apply dT_and; [exact (HJ d0 D0 O0)|].
  apply dT_and.
  - eapply dT_conseq; [exact (HH (d_h d0))| intros d ->; reflexivity| intros a d E; exact E].
  - eapply dT_conseq; [exact (HB (d_blocks d0, d_t d0))| intros d ->; reflexivity| intros a d E; exact E].
Qed.

 
Definition RK (k : Z) (d0 d : DS) : Prop := MJ k d0 d /\ d_h d = d_h d0 /\ (d_blocks d, d_t d) = (d_blocks d0, d_t d0).

Lemma stepK : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  RK k d0 d1 -> 0 <= k -> 0 <= j -> JK j m V ->
  (forall a d2, V a -> RK (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q (M1 & H1 & B1) Hk Hj Hm Hg. pose proof M1 as (D1 & O1 & F1).
  eapply dT_bind; [exact (Hm d1 D1 O1)|]. intros a. apply dT_at. intros d [[Va M2] [H2 B2]].
  apply Hg; [exact Va|]. split; [exact (MJ_trans k j d0 d1 d M1 M2 Hk Hj)| split; congruence].
Qed.

Lemma RK_mono : forall k k' (d0 d : DS), RK k d0 d -> k <= k' -> RK k' d0 d.
Proof. intros k k' d0 d (M & E) Hk. split; [eapply MJ_mono; eauto| exact E]. Qed.

 
Lemma stepK_at : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  RK k d0 d1 -> 0 <= k -> 0 <= j ->
  dT (fun d => d = d1) m (fun a d => (V a /\ MJ j d1 d) /\ (d_h d = d_h d1 /\ (d_blocks d, d_t d) = (d_blocks d1, d_t d1))) ->
  (forall a d2, V a -> RK (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q (M1 & H1 & B1) Hk Hj Hm Hg.
  eapply dT_bind; [exact Hm|]. intros a. apply dT_at. intros d [[Va M2] [H2 B2]].
  apply Hg; [exact Va|]. split; [exact (MJ_trans k j d0 d1 d M1 M2 Hk Hj)| split; congruence].
Qed.

Lemma noteK : forall line (d1 : DS), dinv d1 -> OKG d1 -> d_out_bytes d1 + 239 < 2^63 ->
  dT (fun d => d = d1) (dsl_note (ptr:=bptr) (T:=zt) (H:=zobj) ps_so set_so_ps Lz line)
     (fun (a : unit) d => (True /\ MJ 1 d1 d) /\ (d_h d = d_h d1 /\ (d_blocks d, d_t d) = (d_blocks d1, d_t d1))).
Proof.
  intros line d1 D1 O1 Hob. apply dT_and.
  - eapply dT_conseq; [exact (note_J line d1 D1 O1 Hob)| intros d E; exact E| intros a d M; split; [exact I| exact M]].
  - apply dT_and.
    + eapply dT_conseq; [exact (KH_note _ _ _ line (d_h d1))| intros d ->; reflexivity| intros a d E; exact E].
    + eapply dT_conseq; [exact (KB_note line (d_blocks d1, d_t d1))| intros d ->; reflexivity| intros a d E; exact E].
Qed.

Lemma DPRE_eq : forall (d0 d : DS), DPRE d0 -> d_h d = d_h d0 -> (d_blocks d, d_t d) = (d_blocks d0, d_t d0) -> DPRE d.
Proof.
  intros d0 d Hp Eh Ebt. injection Ebt as Eb Et.
  apply DPRE_intro.
  - rewrite Eh, Eb. exact (DPRE_perm d0 Hp).
  - eapply OKG_eqh; [exact (DPRE_okg d0 Hp)| exact Eh].
  - rewrite Et. exact (DPRE_sys d0 Hp).
  - intros i g E M. rewrite Eh in E. exact (DPRE_wq d0 Hp i g E M).    
  - intros i g E M. rewrite Eh in E. exact (DPRE_ui d0 Hp i g E M).    
  - intros i g E M. rewrite Eh in E. exact (DPRE_wb d0 Hp i g E M).    
Qed.

 
 
 
Section DinvKeepS.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Hypothesis AD : arm_dinv zstepD zkill_def zkill_inf zkill_gz.
  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).

   
  Lemma hputA_J : forall kind p n (d0 : DS), dinv d0 -> DPRE d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    1 <= kind <= 64 -> 0 <= n < 2^64 -> hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
    dT (fun d => d = d0) (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILL kind p n) (fun _ d => dinv d).
  Proof.
    intros kind p n d0 Hd Hp Hr Hk Hn Hb. unfold dsl_hput, dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind; [exact (JK_of _ _ _ (choice_J _) (KH_choice _) (KB_choice _) d0 Hd (proj1 (proj2 Hp)))|].
    intros slot. apply dT_at. intros d1 [[_ M1] [H1 B1]]. pose proof M1 as (D1 & O1 & F1).
    assert (P1 : DPRE d1) by exact (DPRE_eq d0 d1 Hp H1 B1).
    assert (R1 : d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
    eapply dT_bind with (R := fun _ d => dinv d).
    - eapply dT_bind with (R := fun e d => e = nthN slot (d_h d1) h_empty /\ d = d1); [apply dT_pure; intros d ->; split; reflexivity|].
      intros e. apply dT_prop. intros ->.
      destruct (h_kind (nthN slot (d_h d1) h_empty) =? 0); [apply dT_ret; intros d ->; exact D1|].
      apply dT_modify_bind. unfold z_killS, DslPrimD.ret.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep;
        try (apply dT_ret; intros d ->; exact (dinv_clear_slot d1 slot D1)).
      + intros d s ->. exact (ad_kill_def _ _ _ _ AD d1 slot z ds s D1 P1 Ep).
      + intros d s ->. exact (ad_kill_inf _ _ _ _ AD d1 slot z st s D1 P1 Ep).
      + intros d s ->. exact (ad_kill_gz _ _ _ _ AD d1 slot g s D1 P1 R1 Ep).
    - intros []. apply dT_at. intros d2 D2. apply dT_modify_bind. apply dT_ret. intros d ->.
      apply dinv_set_h; [exact D2| rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D2))| | |].
      + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D2))| cbn; lia].
      + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D2)| cbn; intros; lia].
      + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D2)| exact Hb].
  Qed.

   
  Lemma op27_J : forall (d0 : DS), dinv d0 -> DPRE d0 -> arm_room d0 ->
    dT (fun d => d = d0) (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz) (fun _ d => dinv d).
  Proof.
    intros d0 Hd Hp (Hpc & Han & Hob). unfold op_mutateS, DslPrimD.ret.
    pose proof (proj1 (proj2 Hp)) as Ho.
    assert (R0 : RK 0 d0 d0) by (split; [exact (MJ_refl d0 Hd Ho)| split; reflexivity]).
    assert (RET : forall k (d1 : DS) (a : Z), RK k d0 d1 -> dT (fun d => d = d1) (retD a : MDP Z) (fun _ d => dinv d)).
    { intros k d1 a ((D1 & _ & _) & _). apply dT_ret. intros d ->. exact D1. }
    eapply (stepK _ _ 0 0 d0 d0 _ _ R0 ltac:(lia) ltac:(lia) (JK_of _ _ _ flag_J KH_flag KB_flag)). intros kf d1 _ R1.
    eapply (stepK _ _ 0 _ d0 d1 _ _ R1 ltac:(lia) ltac:(lia) (JK_of _ _ _ (choice_J _) (KH_choice _) (KB_choice _))). intros mode d2 _ R2.
    eapply (stepK _ _ 0 _ d0 d2 _ _ R2 ltac:(lia) ltac:(lia) (JK_of _ _ _ (hget_J _) (KH_hget _ _) (KB_hget _))). intros g d3 Hg R3.
    destruct g as [[slot e]|]; [| exact (RET _ d3 _ R3)].
    destruct (Hg slot e eq_refl) as [Hgn Hgb].
    destruct (h_p e) as [o|] eqn:Hpe; [| exact (RET _ d3 _ R3)].
    pose proof (Hgb o eq_refl) as Hsrc.
    destruct (Z.eqb_spec (h_n e) 0) as [En|NEn]; cbv iota; [exact (RET _ d3 _ R3)|].
    eapply (stepK _ _ 0 _ d0 d3 _ _ R3 ltac:(lia) ltac:(lia) (JK_of _ _ _ u16_J KH_u16 KB_u16)). intros o16 d4 _ R4.
    eapply (stepK _ _ 0 _ d0 d4 _ _ R4 ltac:(lia) ltac:(lia) (JK_of _ _ _ u16_J KH_u16 KB_u16)). intros l16 d5 _ R5.
    eapply (stepK _ _ 0 _ d0 d5 _ _ R5 ltac:(lia) ltac:(lia) (JK_of _ _ _ (choice_J _) (KH_choice _) (KB_choice _))). intros mk d6 Hmk R6.
    specialize (Hmk ltac:(discriminate)).
    cbv zeta.
    eapply (stepK _ _ 0 _ d0 d6 _ _ R6 ltac:(lia) ltac:(lia) (JK_of _ _ _ (dup_J _ _) (KH_dup _ _ _ _) (KB_dup _ _))). intros c d7 Hc R7.
    assert (R7' : RK 0 d0 d7) by (eapply RK_mono; [exact R7| lia]).
    destruct c as [copy|]; [| exact (RET _ d7 _ R7')].
    assert (Hcopy : Forall (fun b => 0 <= b < 256) copy).
    { rewrite (Hc copy eq_refl), repeatN_repeat. apply Forall_app. split; [apply map_byte_of_bytes| constructor]. }
     
    eapply dT_bind with (R := fun r d => Forall (fun b => 0 <= b < 256) (fst r) /\ RK 0 d0 d).
    { destruct (mode =? 0)%N.
      - apply dT_ret. intros d ->. split; [| exact R7'].
        cbn [fst]. apply bytes_ok_set_nthN; [exact Hcopy|]. apply lxor_byte; [apply bytes_ok_nthN; [exact Hcopy| lia]| lia].
      - destruct (mode =? 2)%N.
        + cbv zeta. eapply (stepK _ _ 0 0 d0 d7 _ _ R7' ltac:(lia) ltac:(lia) (JK_of _ _ _ (fill_J _) (KH_fill _) (KB_fill _))).
          intros fb d' [Hfb _] R'. apply dT_ret. intros d ->. split; [| eapply RK_mono; [exact R'| lia]].
          cbn [fst]. apply Forall_app. split; [apply bytes_ok_firstn; exact Hcopy|]. apply Forall_app. split; [exact Hfb| apply bytes_ok_skipn; exact Hcopy].
        + apply dT_ret. intros d ->. split; [exact Hcopy| exact R7']. }
    intros [copy' lenr]. apply dT_at. intros d8 [Hc' R8]. cbn [fst] in Hc'.
    cbv beta iota zeta. unfold znote, zreport, dsl_report.
     
    pose proof R8 as ((D8 & O8 & F8) & _).
    eapply (stepK_at _ _ 1 0 d0 d8 _ _ R8 ltac:(lia) ltac:(lia) (noteK _ d8 D8 O8 ltac:(destruct F8; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia))).
    intros [] d9 _ R9. pose proof R9 as ((D9 & O9 & F9) & _).
    eapply (stepK_at _ _ 1 _ d0 d9 _ _ R9 ltac:(lia) ltac:(lia) (noteK _ d9 D9 O9 ltac:(destruct F9; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia))).
    intros [] d10 _ R10. pose proof R10 as ((D10 & O10 & F10) & H10 & B10).
     
    assert (Hsn : 0 < h_n e) by lia.
    eapply dT_bind with (R := fun _ d => dinv d).
    { apply hputA_J; [exact D10| exact (DPRE_eq d0 d10 Hp H10 B10)| destruct F10; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia
                     | destruct kf; cbv; split; discriminate| |].
      - pose proof (Z.mod_pos_bound o16 (h_n e) Hsn). destruct (mode =? 1)%N; [destruct (Z.eqb_spec (o16 mod h_n e) 0); lia| lia].
      - intros bs [E|E]; cbn [h_p] in E; unfold obj_of_kind in E; destruct (_ =? K_ZBUF); inversion E; subst; exact Hc'. }
    intros slot'. apply dT_ret. intros d D. exact D.
  Qed.

   
  Theorem dinv_keep_lt59 : forall k, (k < 59)%N ->
    dinv_keep zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd k.
  Proof.
    intros k Hk d s Hd Hr Hp.
    assert (H : dT (fun x => x = d) (dtD_step (zlib_targetSP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k)
                   (fun _ x => dinv x)).
    { unfold zlib_targetSP, zlib_targetS, zlib_targetS_e. cbn [dtD_step]. unfold z_stepS.
      destruct (N.eqb_spec k 27) as [->|N27]; [exact (op27_J d Hd Hp Hr)|].
      destruct (N.leb_spec 28 k) as [H28|H28].
      - eapply dT_bind with (R := fun t x => t = d_t d /\ x = d); [unfold tget; apply dT_pure; intros x ->; split; reflexivity|].
        intros t. apply dT_prop. intros ->. cbv zeta.
        destruct (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys (d_t d))).
        + unfold znote, DslPrimD.ret.
          eapply dT_bind; [exact (note_J _ d Hd (proj1 (proj2 Hp)) ltac:(destruct Hr as (_ & _ & Hob); unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia))|].
          intros []. apply dT_ret. intros x (Dx & _ & _). exact Dx.
        + intros x s' ->. exact (ad_step _ _ _ _ AD k Hk N27 d s' (conj Hd (conj Hr Hp))).
      - intros x s' ->. exact (ad_step _ _ _ _ AD k Hk N27 d s' (conj Hd (conj Hr Hp))). }
    exact (H d s eq_refl).
  Qed.
End DinvKeepS.
