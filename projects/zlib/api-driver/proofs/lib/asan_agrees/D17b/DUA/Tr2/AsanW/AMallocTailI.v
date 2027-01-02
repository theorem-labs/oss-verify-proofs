(* mmap-port (                 2 (a);           atail1): the ASan instance satisfies the heap tail law
   AMallocTail.ablock_tail8. A live block's bytes from its end to the next multiple of 8 lie in its chunk's user area,
   which the representation holds as junk: a primary block's slot (rz_size n + rounded_size n fits the class size), a
   secondary block's mapping (its user area runs to the mapping's end). The footprint is the class region's mapped user
   range, resp. the secondary mapping (RSEC). NEW.
   r1 (       , DRAFT for mmap-port; AMallocTail r1): AHI_tail8's footprint range runs from A, rng RNG A (n + tail).
   Only the statement changed: the two rng_sub' closings already hold from the block's start. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg ABase ARep ARepFrame ALayout AHeapP ARepExt AMalloc_iface ASec ASecFacts AFreeGeo AInstance AInstanceM AInstanceF AMallocTail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*           r2 (    ):        's AInstanceF set Keyed Unification GLOBALLY, and this text's rewrites through the `set`
   names c / k (AHI_tail8, `rewrite (busy_of_of_In ..) in SLK`) relied on the leak; r2's AInstanceF 15bff6a5 sets it
   #[local], so this text sets it itself, locally *)
#[local] Set Keyed Unification.

Section CANSEC1. Context {rc : runConstT}.

(** a sub-range of known bytes (F_printf_core_common's lemma, which this file does not import) *)
Lemma bytes_at_sub : forall m A (l : list byte) k n,
  bytes_at asegs m A l -> (k <= length l)%nat ->
  bytes_at asegs m (A + Z.of_nat k) (firstn n (skipn k l)).
Proof.
  intros m A l k n H Hk.
  rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [_ H]. rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn n (skipn k l)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

(** junk's bytes, read back *)
Lemma junk_bytes : forall m A k, junk_at m A k -> 0 <= k -> exists bs, bytes_at asegs m A bs /\ Z.of_nat (length bs) = k.
Proof.
  intros m A k [bs [[WF B] _]] K. cbn [cells_wf cell_wf] in WF. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  exists bs. split; [exact B|]. destruct WF as [WF _]. rewrite WF. lia.
Qed.

(** the tail of a block [A, A + n) inside a junk range [U, U + N) that starts 8-aligned at or below A *)
Lemma junk_tail : forall m U N A n, junk_at m U N -> U <= A -> A mod 8 = 0 -> 0 <= n ->
  A + n + (- (A + n)) mod 8 <= U + N ->
  exists bs, bytes_at asegs m (A + n) bs /\ Z.of_nat (length bs) = (- (A + n)) mod 8.
Proof.
  intros m U N A n J UA A8 N0 FIT. pose proof (Z.mod_pos_bound (- (A + n)) 8 ltac:(lia)) as MB.
  apply junk_bytes; [| lia].
  destruct J as [bs [[WF B] W]]. cbn [cells_wf cell_wf] in WF. destruct WF as [WF _].
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  set (off := A + n - U). set (k := (- (A + n)) mod 8).
  exists (firstn (Z.to_nat k) (skipn (Z.to_nat off) bs)).
  assert (LS : length (firstn (Z.to_nat k) (skipn (Z.to_nat off) bs)) = Z.to_nat k).
  { rewrite length_firstn, length_skipn. lia. }
  split; [split|].
  - cbn. split; [exact LS| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    replace (A + n) with (U + Z.of_nat (Z.to_nat off)) by lia.
    eapply bytes_at_sub; [exact B| lia].
  - cbn [cells_size csize] in W |- *. rewrite !Nat.add_0_r in W |- *.
    destruct W as (W0 & W1 & W2). split; [lia|]. split; [lia|].
    intros i Hi. replace (A + n + i) with (U + (off + i)) by lia. apply W2. lia.
Qed.

(** the tail law at the instance's heap *)
Theorem AHI_tail8 : forall L RNG st LB m p A n,
  AHEAP_I L RNG st LB m -> In (HB p A n) LB ->
  exists bs : list byte, bytes_at asegs m (A + n) bs /\ Z.of_nat (length bs) = (- (A + n)) mod 8
                         /\ rng RNG A (n + Z.of_nat (length bs)).
Proof.
  intros L RNG st LB m p A n AH Hin.
  pose proof AH as (ALO & ARNG & [X [AR BL]] & HFK).
  pose proof ARNG as (RIMG & RT4 & RCTX & RNO & RSTO & RRI & RFK & RSFK & RDTLS & RCLS & RPA & RSECS & RPSH).
  pose proof AR as (WF & _ & _ & _ & CLS & _ & HS & _). pose proof WF as (SBE & PAE & SAL & SLO & SHI & PERC & _).
  destruct (hb_cases L st X LB m p A n ALO AR BL Hin)
    as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & P5 & P4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  - (* a primary block: the slot's user area *)
    set (c := xb_class b) in *. set (k := xb_slot b) in *. set (S := size_of_class c) in *.
    destruct (PERC c CLB) as (A1 & A2 & A3 & A4 & _). destruct (RCLS c CLB) as (RREG & _). cbv zeta in RREG.
    pose proof (rz_size_ge16 n) as RZ16. pose proof (rz_size_facts n ltac:(clear -NB; lia)) as [_ RZM].
    pose proof (slot_aligned L c k SAL ltac:(exact CLB)) as AL16.
    assert (EAB : xb_alloc L b = aslot_addr L c k) by reflexivity.
    subst A. unfold xb_user in *. rewrite EAB in *. rewrite Nb in *.
    assert (A8 : (aslot_addr L c k + rz_size n) mod 8 = 0) by (clear -AL16 RZM; Z.div_mod_to_equations; lia).
    assert (RS : n + (- (aslot_addr L c k + rz_size n + n)) mod 8 <= rounded_size n).
    { unfold rounded_size, rup. clear -A8 NB. Z.div_mod_to_equations. lia. }
    destruct (CLS c CLB) as (_ & _ & [SL _] & _).
    pose proof (SL k KB) as SLK. rewrite (busy_of_of_In L st X b WF Hb) in SLK. unfold aslot_busy in SLK. cbv zeta in SLK.
    rewrite Sb in SLK. destruct SLK as (_ & _ & UJ). rewrite EAB, Nb in UJ. fold S in UJ.
    destruct (junk_tail m _ _ (aslot_addr L c k + rz_size n) n UJ ltac:(clear; lia) A8 ltac:(clear -NB; lia) ltac:(clear -RS FIT; unfold S, c in FIT; lia)) as (bs & B & LB').
    exists bs. split; [exact B|]. split; [exact LB'|]. rewrite LB'.
    pose proof (Z.mod_pos_bound (- (aslot_addr L c k + rz_size n + n)) 8 ltac:(lia)) as MB.
    eapply rng_sub'; [exact RREG|]. clear -P5 P4 A1 FIT RS RZ16 MB NB. unfold S, k, c in *. lia.
  - (* a secondary block: the mapping's user area *)
    cbn [AHI ah_sec] in HS. unfold ASEC_of in HS.
    destruct HS as (_ & (order & PO & _ & _ & PER) & _).
    assert (INO : In (CSec mb ms n) order) by (eapply Permutation_in; [symmetry; exact PO| exact INC]).
    destruct (In_nth_error _ _ INO) as (j & NJ).
    destruct (PER j _ NJ) as (lv & _ & CH). cbn [asec_chunk] in CH. destruct CH as (_ & _ & _ & _ & _ & UJ & _).
    pose proof G as G0. cbn [sec_wf1] in G0. destruct G0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
    pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    subst A. unfold SEC_UOFF in *.
    assert (A8 : (mb + 6144) mod 8 = 0) by (clear -G1; Z.div_mod_to_equations; lia).
    pose proof (Z.mod_pos_bound (- (mb + 6144 + n)) 8 ltac:(lia)) as MB.
    assert (RS : n + (- (mb + 6144 + n)) mod 8 <= rounded_size n).
    { rewrite RSE. clear -A8 G5. Z.div_mod_to_equations. lia. }
    destruct (junk_tail m _ _ (mb + 6144) n UJ ltac:(lia) A8 ltac:(lia) ltac:(lia)) as (bs & B & LB').
    exists bs. split; [exact B|]. split; [exact LB'|]. rewrite LB'.
    unfold RSEC in RSECS. rewrite Forall_forall in RSECS. destruct (RSECS _ INC) as (RMB & _). cbn [sec_mb sec_ms] in RMB.
    eapply rng_sub'; [exact RMB|]. clear -MSR NSE RS MB G5. lia.
Qed.

(** the law at every instance record AI_of FREE (its AHEAP is AHEAP_I) *)
Theorem AI_tail8 : forall FREE, ablock_tail8 (AI_of FREE).
Proof. intros FREE. unfold ablock_tail8. cbn [AHEAP AI_of]. exact AHI_tail8. Qed.

End CANSEC1.
