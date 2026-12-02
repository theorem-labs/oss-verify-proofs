(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmRep VmCells.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Fixpoint hset_updS (hs : list (Z * Z * Z)) (kind old newp n : Z) : option (list (Z * Z * Z)) :=
  match hs with
  | [] => None
  | (k, p, m) :: hs' => if (k =? kind) && (p =? old) then Some ((k, newp, n) :: hs')
                       else match hset_updS hs' kind old newp n with Some t => Some ((k, p, m) :: t) | None => None end
  end.
Definition hset_vmcS (v : vmc) (kind old newp n : Z) : vmc :=
  match hset_updS (mv_h v) kind old newp n with Some hs => VmCells.set_h v hs | None => v end.

Lemma hset_updS_length : forall hs kind old newp n t, hset_updS hs kind old newp n = Some t -> length t = length hs.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t H; cbn [hset_updS] in H; [discriminate|].
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. reflexivity. }
  destruct (hset_updS hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. cbn. f_equal. eapply IH. exact E.
Qed.
Lemma hset_updS_wf : forall hs kind old newp n t, Forall h_wf hs -> zu64 newp -> zu64 n -> hset_updS hs kind old newp n = Some t -> Forall h_wf t.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t WF Hp Hn H; cbn [hset_updS] in H; [discriminate|].
  inversion WF as [|e l We Wl]; subst.
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. constructor; [| exact Wl]. cbn in We |- *. tauto. }
  destruct (hset_updS hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. constructor; [exact We|]. eapply IH; [exact Wl | exact Hp | exact Hn | exact E].
Qed.
Lemma hset_wfS : forall v kind old newp n, vmc_wf v -> zu64 newp -> zu64 n -> vmc_wf (hset_vmcS v kind old newp n).
Proof.
  intros v kind old newp n WF Hp Hn. unfold hset_vmcS. destruct (hset_updS (mv_h v) kind old newp n) as [t|] eqn:E; [|exact WF].
  pose proof (hset_updS_length _ _ _ _ _ _ E) as L. pose proof (hset_updS_wf _ _ _ _ _ _ (wf_h v WF) Hp Hn E) as W.
  destruct WF; split; cbn; try assumption. rewrite L. assumption.
Qed.
Lemma hset_updS_app_none : forall pre post kind old newp n,
  hset_updS pre kind old newp n = None ->
  hset_updS (pre ++ post) kind old newp n = match hset_updS post kind old newp n with Some t => Some (pre ++ t) | None => None end.
Proof.
  induction pre as [|[[k p] m] pre IH]; intros post kind old newp n H; cbn [hset_updS app] in *.
  - destruct (hset_updS post kind old newp n); reflexivity.
  - destruct ((k =? kind) && (p =? old))%bool; [discriminate|].
    destruct (hset_updS pre kind old newp n) eqn:E; [discriminate|]. rewrite (IH post kind old newp n E).
    destruct (hset_updS post kind old newp n); reflexivity.
Qed.
Lemma hset_updS_snoc_none : forall pre e kind old newp n,
  hset_updS pre kind old newp n = None -> (let '(k, p, m) := e in (k =? kind) && (p =? old))%bool = false ->
  hset_updS (pre ++ [e]) kind old newp n = None.
Proof.
  intros pre [[k p] m] kind old newp n H He. rewrite hset_updS_app_none by exact H. cbn [hset_updS]. rewrite He. reflexivity.
Qed.

Lemma firstn_split_atS : forall {X} (l pre post : list X) (e : X), l = pre ++ e :: post ->
  firstn (length pre) l = pre /\ firstn (S (length pre)) l = pre ++ [e].
Proof.
  intros X l pre post e ->. split.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity.
  - rewrite firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. reflexivity.
Qed.

 
 
 
Section HslotS.
  Variable segs : list Segment.

   
  Lemma hslot_openS : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (j : nat),
    vmc_wf v -> (j < 16)%nat -> rw_cells segs m (vA + 192) (hcells (mv_h v)) ->
    exists pre post kj pj nj, mv_h v = pre ++ (kj, pj, nj) :: post /\ length pre = j
      /\ 0 <= kj < 2^31 /\ 0 <= pj < 2^64 /\ 0 <= nj < 2^64
      /\ rw_cells segs m (vA + 192) (hcells pre)
      /\ rw_cells segs m (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kj); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pj); C8 (Z_to_bv 64 nj)]
      /\ rw_cells segs m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post).
  Proof.
    intros m vA v j WF Hj VH. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    destruct (nth_error (mv_h v) j) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) j _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    rewrite SPLIT in VH. apply (hcells_split3 segs) in VH. destruct VH as (VPRE & VE & VPOST). rewrite LPRE in VE, VPOST.
    unfold hcell in VE. exists pre, post, kj, pj, nj. do 2 (split; [assumption|]). do 3 (split; [lia|]). split; [exact VPRE|]. split; [exact VE| exact VPOST].
  Qed.

   
  Lemma hslot_close_hitS : forall (m m' : word -> option BvBase.byte) (vA : Z) (v : vmc) (j : nat) (pre post : list (Z * Z * Z)) (kind old n nj : Z),
    vmc_wf v -> mv_h v = pre ++ (kind, old, nj) :: post -> length pre = j -> hset_updS pre kind old old n = None ->
    rw_cells segs m vA (vcells_lo v) -> rw_cells segs m (vA + 192) (hcells pre) ->
    rw_cells segs m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post) -> rw_cells segs m (vA + 576) (vcells_hi v) ->
    0 < vA -> vA + VSIZE <= 2^64 ->
    munch [(vA + 192 + 24 * Z.of_nat j + 16, vA + 192 + 24 * Z.of_nat j + 24)] m m' -> wmono segs m m' ->
    rw_cells segs m' (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kind); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 old); C8 (Z_to_bv 64 n)] ->
    VAT segs m' vA (hset_vmcS v kind old old n).
  Proof.
    intros m m' vA v j pre post kind old n nj WF SPLIT LPRE NONE VLO VPRE VPOST VHI VP VB MU WM VE'. subst j. unfold VSIZE in VB.
    pose proof (wf_h_len v WF) as HL.
    assert (UPD : hset_updS (mv_h v) kind old old n = Some (pre ++ (kind, old, n) :: post)).
    { rewrite SPLIT, hset_updS_app_none by exact NONE. cbn [hset_updS]. rewrite !Z.eqb_refl. reflexivity. }
    unfold hset_vmcS. rewrite UPD.
    assert (HL' : length (pre ++ (kind, old, n) :: post) = NHANDLES) by (rewrite <- HL, SPLIT, !length_app; reflexivity).
    apply (proj2 (VAT_hsplit segs m' vA (VmCells.set_h v (pre ++ (kind, old, n) :: post)) HL')).
    assert (LPRE : (length pre < 16)%nat) by (unfold NHANDLES in HL; rewrite SPLIT, length_app in HL; cbn in HL; lia).
    cbn [mv_h VmCells.set_h]. split; [| split].
    - eapply rw_cells_transport; [exact VLO | exact MU | exact WM | cbn; lia].
    - apply (proj2 (hcells_split3 segs _ (vA + 192) pre (kind, old, n) post)). split; [| split].
      + eapply rw_cells_transport; [exact VPRE | exact MU | exact WM | cbn; rewrite hcells_size, Nat2Z.inj_mul; cbn; lia].
      + unfold hcell. exact VE'.
      + eapply rw_cells_transport; [exact VPOST | exact MU | exact WM | cbn; lia].
    - eapply rw_cells_transport; [exact VHI | exact MU | exact WM | cbn; lia].
  Qed.

   
  Lemma hslot_close_missS : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (kind old n : Z),
    vmc_wf v -> hset_updS (firstn 16 (mv_h v)) kind old old n = None ->
    rw_cells segs m vA (vcells_lo v) -> rw_cells segs m (vA + 192) (hcells (mv_h v)) -> rw_cells segs m (vA + 576) (vcells_hi v) ->
    VAT segs m vA (hset_vmcS v kind old old n).
  Proof.
    intros m vA v kind old n WF NONE VLO VH VHI. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    unfold hset_vmcS. rewrite <- (firstn_all2 (n:=16) (mv_h v)) by lia. rewrite NONE.
    apply (proj2 (VAT_hsplit segs m vA v ltac:(exact (wf_h_len v WF)))). split; [exact VLO|]. split; [exact VH| exact VHI].
  Qed.
End HslotS.

 
 
 
 
Definition hset_cS (c : vmc) (i : N) (k p n : Z) : vmc := VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)).



#[local] Notation pws c := (map (fun x : Z * Z * Z => snd (fst x)) (mv_h c)) (only parsing).

Section HsetRelS.
  Context {T H : Type}.
  Variable hp : option H -> Z -> Prop.
  #[local] Notation DS := (dstate bptr T H).

   
  Lemma hset_updS_at : forall (hs : list (Z * Z * Z)) (i : nat) (k p n : Z),
    (i < length hs)%nat -> (let '(k0, p0, _) := nth i hs (0, 0, 0) in k0 = k /\ p0 = p) ->
    (forall j, (j < i)%nat -> let '(kj, pj, _) := nth j hs (0, 0, 0) in ~ (kj = k /\ pj = p)) ->
    hset_updS hs k p p n = Some (set_nth i hs (k, p, n)).
  Proof.
    induction hs as [|[[k0 p0] n0] hs IH]; intros i k p n Hi Hat Hb; cbn in Hi; [lia|].
    destruct i as [|i].
    - cbn in Hat. destruct Hat as [-> ->]. cbn [hset_updS]. rewrite !Z.eqb_refl. reflexivity.
    - cbn [hset_updS]. pose proof (Hb 0%nat ltac:(lia)) as H0. cbn in H0.
      destruct (Z.eqb_spec k0 k); destruct (Z.eqb_spec p0 p); try (exfalso; tauto); cbn [andb];
      (rewrite (IH i k p n ltac:(lia) Hat (fun j Hj => Hb (S j) ltac:(lia))); reflexivity).
  Qed.

  Lemma hs_rel_setS : forall (hs : list (handle H)) cs i e' c',
    hs_rel hp hs cs -> h_rel hp e' c' -> hs_rel hp (set_nth i hs e') (set_nth i cs c').
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e' c' R Hc; cbn in R |- *; try contradiction; try exact I.
    - destruct R as [_ R']. split; [exact Hc| exact R'].
    - destruct R as [R1 R']. split; [exact R1| apply IH; assumption].
  Qed.

  Lemma vm_rel_hsetS : forall PAY CFG (d : DS) c i e' k p n,
    vm_rel hp PAY CFG d c -> h_rel hp e' (k, p, n) ->
    vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_cS c i k p n).
  Proof.
    intros PAY CFG d c i e' k p n R Hc. unfold hset_cS. rewrite set_nthN_set_nth.
    pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
    unfold vm_rel. destruct d; destruct c; cbn in *.
    repeat (split; [assumption|]). split; [| split; assumption].
    apply hs_rel_setS; assumption.
  Qed.

  Lemma pws_nthS : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
  Proof.
    intros c j. change 0 with ((fun x : Z * Z * Z => snd (fst x)) (0, 0, 0)) at 1. rewrite map_nth. reflexivity.
  Qed.

  Lemma hset_cS_pws : forall c i k p n, (N.to_nat i < length (mv_h c))%nat -> nthN i (pws c) 0 = p -> pws (hset_cS c i k p n) = pws c.
  Proof.
    intros c i k p n Hi E. unfold hset_cS in *.
    replace (mv_h (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)))) with (set_nth (N.to_nat i) (mv_h c) (k, p, n)) by reflexivity.
    rewrite nthN_nth in E. remember (mv_h c) as hs eqn:EHS. clear EHS. remember (N.to_nat i) as j eqn:EJ. clear EJ.
    revert j Hi E. induction hs as [|[[k0 p0] n0] hs IH]; intros j Hj E; cbn in Hj; [lia|].
    destruct j as [|j]; cbn in E |- *; [rewrite E; reflexivity| f_equal; apply IH; [lia| exact E]].
  Qed.

  

  Lemma hsetS_rel : forall PAY CFG (d : DS) (c : vmc) (i : N) (e' : handle H) (p n' : Z),
    vm_rel hp PAY CFG d c -> vm_wf d -> vmc_wf c ->
    (i < 16)%N -> nthN i (pws c) 0 = p -> h_kind (nthN i (d_h d) h_empty) = h_kind e' ->
    (forall j, (j < i)%N -> h_kind (nthN j (d_h d) h_empty) = h_kind e' -> nthN j (pws c) 0 <> p) ->
    h_n e' = n' -> hp (h_p e') p -> 0 <= p < 2^64 -> 0 <= n' < 2^64 -> 0 <= h_kind e' < 2^31 ->
    hset_vmcS c (h_kind e') p p n' = hset_cS c i (h_kind e') p n'
    /\ vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_cS c i (h_kind e') p n')
    /\ vmc_wf (hset_cS c i (h_kind e') p n') /\ pws (hset_cS c i (h_kind e') p n') = pws c.
  Proof.
    intros PAY CFG d c i e' p n' REL WF WFC Hi Ep Ek FIRST En Hp Pr Nr Kr.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (hs_rel_length hp _ _ HSR) as HL. rewrite (vw_h_len _ WF) in HL.
    set (k := h_kind e') in *.
    assert (UPD : hset_updS (mv_h c) k p p n' = Some (set_nth (N.to_nat i) (mv_h c) (k, p, n'))).
    { apply hset_updS_at; [lia| |].
      - pose proof (hs_rel_nth hp _ _ (N.to_nat i) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth (N.to_nat i) (mv_h c) (0, 0, 0)) as [[ki pi] ni] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        split; [rewrite R1, <- nthN_nth; exact Ek|]. rewrite nthN_nth, pws_nthS, EC in Ep. exact Ep.
      - intros j Hj. pose proof (hs_rel_nth hp _ _ j h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth j (mv_h c) (0, 0, 0)) as [[kj pj] nj] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        intros [Ek' Ep']. apply (FIRST (N.of_nat j) ltac:(lia)).
        + rewrite nthN_nth, Nat2N.id. rewrite <- R1. exact Ek'.
        + rewrite nthN_nth, Nat2N.id, pws_nthS, EC. exact Ep'. }
    assert (EH : hset_vmcS c k p p n' = hset_cS c i k p n') by (unfold hset_vmcS, hset_cS; rewrite UPD; reflexivity).
    split; [exact EH|].
    split; [apply vm_rel_hsetS; [exact REL| cbn; repeat split; try reflexivity; try exact Hp; lia]|].
    split; [rewrite <- EH; apply hset_wfS; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    apply hset_cS_pws; [lia| exact Ep].
  Qed.
End HsetRelS.
