(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_Embed2 — Spec/LB_Embed at a 2^33 budget with the count (pc-inflate,           ;           s1).
      NEW. Live's LB_Embed is untouched; BOUND / REQ / qtree's live meanings are reused as they are.

    - [QB2 L e]: at an mmap, the request is small (mmap_len <= SMALL2) or the ledger count leaves room
      (lcnt L + 1 <= NMAX2). With LN2's kcnt <= lcnt this is Unforced2's gap condition; the size bound RMAX2 =
      KLIM2 comes from REQ, since B <= KLIM2.
    - [noerr_mmap0_2] / [noerr_mprotect2]: live's noerr facts at B <= KLIM2 with LN2.
    - [ev_step_L2]: live's ev_step_L, carrying LN2 through every event.
    - [qtree2] = live's qtree plus QB2 at every event; [membedL2] = live's membedL over it. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Prog
  ubsan_halts.Spec.KInv Core.Spec.KStep Core.Spec.Relim Core.Spec.LB_Logic Core.Spec.LB_Kernel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced Core.Spec.LB_Embed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling. Context {CE__ : Ceiling}.

Definition QB2 (L : mled) (e : ev) : Prop :=
  match e with
  | EMmap _ len _ flags => (Z.land flags MAP_FIXED =? 0) = true -> mmap_len len <= SMALL2 \/ lcnt L + 1 <= NMAX2
  | _ => True
  end.

Lemma gm_nonneg L pbrk mo : KL L pbrk mo -> 0 <= gm L.
Proof.
  intros HK. unfold gm.
  assert (G1 : forall l : list (Z * Z), (forall g, In g l -> 0 < snd g) -> 0 <= fold_right Z.add 0 (map (fun g : Z * Z => mmap_len (snd g)) l)).
  { induction l as [|a l IH]; cbn; intros H; [lia|]. pose proof (H a (or_introl eq_refl)). pose proof (mmap_len_ge (snd a) ltac:(lia)).
    specialize (IH ltac:(intros; apply H; right; assumption)). lia. }
  assert (G2 : forall l : list (Z * Z * Z), (forall m, In m l -> 0 < snd (fst m)) -> 0 <= fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) l)).
  { induction l as [|a l IH]; cbn; intros H; [lia|]. pose proof (H a (or_introl eq_refl)). pose proof (mmap_len_ge (snd (fst a)) ltac:(lia)).
    specialize (IH ltac:(intros; apply H; right; assumption)). lia. }
  specialize (G1 (ld_groups L) ltac:(intros [b l] Hin; cbn; pose proof (kl_groups _ _ _ HK b l Hin); lia)).
  specialize (G2 (ld_metas L) ltac:(intros [[b l] k] Hin; cbn; pose proof (kl_metas _ _ _ HK b l k Hin); lia)).
  lia.
Qed.

Lemma gm_brk_post L req z : gm (event_post L (EBrk req) z) = gm L.
Proof.
  unfold event_post. destruct (req =? 0); [reflexivity|]. destruct (z =? req); [|reflexivity].
  destruct (ld_brk L); try reflexivity; destruct (ld_brkreg L) as [[b l]|]; reflexivity.
Qed.

(** the brk region before a growing brk is at most the budget *)
Lemma brk_BB_bound L pbrk mo req z B :
  KL L pbrk mo -> req <> 0 ->
  ((exists cur, ld_brk L = BPQueried cur /\ req = round_up_pg cur + 2 * PGSZ)
   \/ (exists b l, ld_brk L = BPLive /\ ld_brkreg L = Some (b, l) /\ req = b + l + PGSZ)) ->
  answer_ok L (EBrk req) z = true -> BOUND0 L (EBrk req) B -> B <= KLIM2 ->
  BB L + PGSZ <= 2^34.
Proof.
  intros HK NZ Hpre Hans HB HBK. specialize (HB z Hans). rewrite gm_brk_post in HB.
  pose proof (gm_nonneg L pbrk mo HK) as G0.
  assert (LE : BB L <= BB (event_post L (EBrk req) z)).
  { unfold event_post. rewrite (proj2 (Z.eqb_neq _ _) NZ).
    destruct Hpre as [(cur & Hph & _)|(b & l & Hph & Hreg & _)].
    - pose proof (kl_phase _ _ _ HK) as P. rewrite Hph in P. destruct P as (_ & _ & _ & Hreg).
      unfold BB. rewrite Hph, Hreg. destruct (z =? req); cbn; rewrite ?Hreg; unfold PGSZ; lia.
    - pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & _).
      unfold BB. rewrite Hph, Hreg. destruct (z =? req); cbn; rewrite ?Hph, ?Hreg; unfold PGSZ in *; lia. }
  unfold KLIM2, PGSZ in *. lia.
Qed.

Lemma noerr_mmap0_2 B L pbrk mo len prot :
  KL L pbrk mo -> LI L mo -> LN2 L mo -> B <= KLIM2 -> 0 < len < LEN_MAX -> (prot = PROT_NONE \/ prot = PROT_RW) ->
  BOUND L (EMmap 0 len prot MAPF) B -> QB2 L (EMmap 0 len prot MAPF) -> node_noerr (NMmap 0 len prot MAPF) mo.
Proof.
  intros HK HL HN HBK Hlen Hprot [HB HR] HQ _ rsp mo' evs Hst.
  pose proof (BOUND0_now_mmap0 L len prot B HB) as H0. pose proof (LI_elim _ _ HL) as H1.
  cbn [REQ] in HR. change (Z.land MAPF MAP_FIXED =? 0) with true in HR. cbn iota in HR.
  cbn [QB2] in HQ. specialize (HQ eq_refl). pose proof HN as (C & HLIM & _).
  pose proof (mmap_len_ge len ltac:(lia)) as ML.
  pose proof (live_bytes_nonneg (vm_maps (m_vmmaps mo))) as LV0. unfold vm_live_bytes in H1.
  unfold LEN_MAX in Hlen.
  apply (gk2_mmap_noerr L pbrk mo len prot rsp mo' evs HK (LI_gk _ _ HL) HLIM); [| lia| exact Hprot| | | exact Hst].
  - unfold vm_live_bytes. lia.
  - unfold vm_live_bytes. destruct HR as [HR|HR]; [left; exact HR| right; lia].
  - destruct HQ as [HQ|HQ]; [left; exact HQ|]. right. split; [lia|].
    unfold RMAX2. destruct HR as [HR|HR]; unfold SMALLREQ, KLIM2 in *; lia.
Qed.

Lemma noerr_mprotect2 B L pbrk mo b l k :
  KL L pbrk mo -> LI L mo -> LN2 L mo -> B <= KLIM2 -> In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l ->
  BOUND L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) B -> node_noerr (NMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) mo.
Proof.
  intros HK HL HN HBK Hin Hk [HB _] rsp mo' evs Hst. pose proof alloc_ceiling_lt as Hcl.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _).
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) in Hk.
  pose proof (BOUND0_now_mprotect L _ _ _ B HB) as H0. pose proof (LI_elim _ _ HL) as H1.
  pose proof HN as (_ & HLIM & _).
  apply (nstep_mprotect_noerr (b + (1 + k) * PGSZ) mo rsp mo' evs); [unfold PGSZ in *; lia| unfold PGSZ in *; lia| | | exact Hst].
  - rewrite Z.mod_add; [exact A3| unfold PGSZ; lia].
  - apply gk2_mprotect_budget; [exact (minv_clean _ (kl_minv _ _ _ HK))| exact HLIM| lia].
Qed.

Theorem ev_step_L2 B L e G s0 : frame_ok G -> event_pre L e -> B <= KLIM2 ->
  mspecL B (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ LI L mo /\ LN2 L mo /\ G s mo /\ BOUND L e B /\ QB2 L e)
          (ev_step e)
          (fun z s mo => ev_step_post L e G s0 z s mo /\ LI (event_post L e z) mo /\ LN2 (event_post L e z) mo).
Proof.
  intros HG Hpre HBK s mo (-> & HK & HLI & HLN & HGs & HB & HQ).
  pose proof (ev_step_spec L e G s0 HG Hpre s0 mo (conj eq_refl (conj HK HGs))) as W.
  assert (FIN : forall z mo', answer_ok L e z = true -> LI (event_post L e z) mo' -> live mo' <= B).
  { intros z mo' Ha HL'. apply LI_elim in HL'. unfold live. specialize (proj1 HB z Ha). lia. }
  destruct e as [req|addr len prot flags|addr len|addr len prot|? ? ?|?]; cbn [event_pre] in Hpre; try contradiction.
  -
    unfold ev_step in W |- *.
    destruct (Z.eqb_spec req 0) as [->|NZ].
    + flat_shape W. eapply vis_flat_L; [| exact I| exact W|].
      { intros rsp. destruct (dec_brk0 rsp); reflexivity. }
      intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
      destruct (dec_brk0 rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate]. assert (Ez : z = x) by congruence. subst x.
      destruct Hpre as [[_ Hph]|[(cur & Hph & E)|(b & l & Hph & Hreg & E)]].
      2:{ exfalso. pose proof (kl_phase _ _ _ HK) as P. rewrite Hph in P. destruct P as (Ecur & _). pose proof (kl_start _ _ _ HK) as (S1 & _). pose proof (round_up_pg_ge cur). unfold PGSZ in *. lia. }
      2:{ exfalso. pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & _). unfold PGSZ in *. lia. }
      pose proof (li_brk0 L (ps_brk s0) mo rsp mo' evs z HK HLI Hph Hst) as HL'.
      pose proof (ln2_brk0 L (ps_brk s0) mo rsp mo' evs z HK HLN Hph Hst) as HN'.
      change (event_post L (EBrk 0) z) with (set_brkph (BPQueried z) L).
      split; [split; [exact HL'| exact HN']| exact (FIN z mo' Hans HL')].
    + flat_shape W. eapply vis_flat_L; [| exact I| exact W|].
      { intros rsp. destruct (dec_brk (ps_brk s0) req rsp) as [[|]|]; reflexivity. }
      intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
      destruct (dec_brk (ps_brk s0) req rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate].
      assert (Ez : z = match x with BrkGrown => req | BrkSame => ps_brk s0 end) by (destruct x; cbn in Ek; congruence).
      destruct Hpre as [[E _]|Hpre]; [exfalso; exact (NZ E)|].
      pose proof (li_brk_grow L (ps_brk s0) mo rsp mo' evs req x HK HLI Hpre Hst Hd) as HL'. rewrite <- Ez in HL'.
      pose proof (brk_BB_bound L (ps_brk s0) mo req z B HK NZ Hpre Hans (proj1 HB) HBK) as HBB.
      pose proof (ln2_brk_grow L (ps_brk s0) mo rsp mo' evs req x HK HLN (LI_gk _ _ HLI) HBB Hpre Hst Hd) as HN'.
      rewrite <- Ez in HN'.
      split; [split; [exact HL'| exact HN']| exact (FIN z mo' Hans HL')].
  -
    unfold ev_step in W |- *.
    destruct Hpre as [(Hq & -> & -> & Hprot & Hlen)|(cur & Hph & -> & -> & -> & ->)].
    + change (negb (Z.land MAPF MAP_FIXED_Z =? 0)) with false in *. cbn iota in W |- *.
      destruct Hprot as [-> | ->].
      * change (PROT_NONE =? 0) with true in *. cbn iota in W |- *. flat_shape W.
        eapply vis_flat_L; [| exact (noerr_mmap0_2 B L (ps_brk s0) mo len PROT_NONE HK HLI HLN HBK Hlen (or_introl eq_refl) HB HQ)| exact W|].
        { intros rsp. destruct (dec_mmap_none len [] rsp); reflexivity. }
        intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
        destruct (dec_mmap_none len [] rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate].
        assert (Ez : z = mm_val x) by (destruct x; cbn; congruence). subst z.
        pose proof (li_mmap_none L (ps_brk s0) mo rsp mo' evs len x HK HLI Hlen Hst Hd) as HL'.
        pose proof (ln2_mmap_none L (ps_brk s0) mo rsp mo' evs len x HK HLN Hlen Hst Hd) as HN'.
        split; [split; [exact HL'| exact HN']| exact (FIN _ mo' Hans HL')].
      * change (PROT_RW =? 0) with false in *. cbn iota in W |- *. flat_shape W.
        eapply vis_flat_L; [| exact (noerr_mmap0_2 B L (ps_brk s0) mo len PROT_RW HK HLI HLN HBK Hlen (or_intror eq_refl) HB HQ)| exact W|].
        { intros rsp. destruct (dec_mmap len [] rsp); reflexivity. }
        intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
        destruct (dec_mmap len [] rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate].
        assert (Ez : z = mm_val x) by (destruct x; cbn; congruence). subst z.
        pose proof (li_mmap_rw L (ps_brk s0) mo rsp mo' evs len x HK HLI Hlen Hst Hd) as HL'.
        pose proof (ln2_mmap_rw L (ps_brk s0) mo rsp mo' evs len x HK HLN Hlen Hst Hd) as HN'.
        split; [split; [exact HL'| exact HN']| exact (FIN _ mo' Hans HL')].
    + change (negb (Z.land MAPFX MAP_FIXED_Z =? 0)) with true in *. cbn iota in W |- *. flat_shape W.
      eapply vis_flat_L; [| intros Hfx; exfalso; cbv in Hfx; discriminate Hfx| exact W|].
      { intros rsp. destruct (dec_mmap_fixed (round_up_pg cur) PGSZ rsp); reflexivity. }
      intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
      pose proof (li_mmap_fixed L (ps_brk s0) mo rsp mo' evs cur z HK HLI Hph Hst) as HL'.
      pose proof (ln2_mmap_fixed L (ps_brk s0) mo rsp mo' evs cur z HK HLN Hph Hst) as HN'.
      split; [split; [exact HL'| exact HN']| exact (FIN _ mo' Hans HL')].
  -
    unfold ev_step in W |- *. destruct Hpre as (Hq & l0 & Hin & Hlen). flat_shape W. eapply vis_flat_L; [| exact I| exact W|].
    { intros rsp. destruct (dec_munmap addr len rsp); reflexivity. }
    intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
    pose proof (li_munmap L (ps_brk s0) mo rsp mo' evs addr l0 len z HK HLI Hin Hlen Hst) as HL'.
    pose proof (ln2_munmap L (ps_brk s0) mo rsp mo' evs addr l0 len z HK HLN Hin Hlen Hst) as HN'.
    split; [split; [exact HL'| exact HN']| exact (FIN _ mo' Hans HL')].
  -
    unfold ev_step in W |- *. destruct Hpre as (Hq & -> & -> & b & l & k & Hin & -> & Hk). flat_shape W.
    eapply vis_flat_L; [| exact (noerr_mprotect2 B L (ps_brk s0) mo b l k HK HLI HLN HBK Hin Hk HB)| exact W|].
    { intros rsp. destruct (dec_mprotect_rw (b + (1 + k) * PGSZ) PGSZ rsp); reflexivity. }
    intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
    pose proof (li_mprotect L (ps_brk s0) mo rsp mo' evs b l k z HK HLI Hin Hk Hst) as HL'.
    pose proof (ln2_mprotect L (ps_brk s0) mo rsp mo' evs b l k z HK HLN Hin Hk Hst) as HN'.
    split; [split; [exact HL'| exact HN']| exact (FIN _ mo' Hans HL')].
Qed.

Fixpoint qtree2 {R} (B : Z) (L : mled) (t : stree ev Z R) (Post : mled -> R -> Prop) : Prop :=
  match t with
  | SRet r => Post L r
  | SVis e k => event_pre L e /\ BOUND L e B /\ QB2 L e
                /\ forall z, answer_ok L e z = true -> qtree2 B (event_post L e z) (k z) Post
  end.

Theorem membedL2 {R} B (t : stree ev Z R) : forall (Post : mled -> R -> Prop) (G : PState -> Model -> Prop) L s0,
  B <= KLIM2 ->
  frame_ok G -> qtree2 B L t Post ->
  mspecL B (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ LI L mo /\ LN2 L mo /\ G s mo) (membed t)
         (fun r s mo => exists L', cpath L t L' r /\ Post L' r /\ KL L' (ps_brk s) mo /\ LI L' mo /\ LN2 L' mo
                        /\ G s mo /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0).
Proof.
  induction t as [r|e k IH]; intros Post G L s0 HBK HG Hq.
  - cbn [membed]. apply mspecL_ret. intros s mo (-> & HK & HL & HN & HGs). exists L. split; [constructor|].
    cbn in Hq. split; [exact Hq|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN|]. split; [exact HGs|]. auto.
  - cbn [membed]. cbn in Hq. destruct Hq as (Hpre & HB & HQ & Hk).
    eapply mspecL_bind.
    { eapply mspecL_pre; [apply (ev_step_L2 B L e G s0 HG Hpre HBK)|].
      intros s mo (-> & HK & HL & HN & HGs). split; [reflexivity|]. split; [exact HK|]. split; [exact HL|].
      split; [exact HN|]. split; [exact HGs|]. split; [exact HB| exact HQ]. }
    intros z. apply mspecL_pointwise. intros s1 mo1 [(Hans & HK1 & HG1 & Hm & Hfa & Hso) [HL1 HN1]].
    eapply mspecL_conseq; [apply (IH z Post G (event_post L e z) s1 HBK HG (Hk z Hans))| |].
    + intros s mo [-> ->]. auto.
    + intros r s mo (L' & Hp & HP & HK & HL' & HN' & HG' & Hm' & Hfa' & Hso'). exists L'. split; [econstructor; eauto|].
      split; [exact HP|]. split; [exact HK|]. split; [exact HL'|]. split; [exact HN'|]. split; [exact HG'|].
      repeat split; congruence.
Qed.

End WithCeiling.
