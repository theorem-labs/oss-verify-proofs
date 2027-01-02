(*                        (              ;            's design approval       , Q2 / Q3; api r2         , ASAN+UBSAN pin
               82286177, lps         ):                            , a NEW AU module: the ONE AU copy of the image-free
   helpers that the note route (A_nsite, A_dnoteA(W), A_vnvA(W)) takes from the 11-15 dsl_step entry / exit kits. Those kits
   have NO AU twin (            AU inlines dsl_step in target_run; no dsl_step frame, no second fake frame F', no shared
   epilogue), so these names need one AU home (                  ; the AU port rules map them here by QUAL rules,          ).
   Same names, same statements, same proofs as 11-15 (            unreplayed Both texts), module paths ported by
              's              rules (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg):
   - lb_ablk, rw_cells_app                    <- Both/DUA/Sp/EntryKitA.v  l.37, l.152 (md5                                 ;
                                                 rw_cells_app: the route uses it unqualified; AsanW/ABytes has only an
                                                 iff edition of another statement)
   - lb_ablk_LBa, sm_free_LBa                 <- Both/DUA/Sp/ArmFrameA.v  l.84, l.108 (md5                                 );
                                                 their statement's EntryKitA.lb_ablk is this file's lb_ablk
   - outside_decA, rw_cells_agreeA, cells_someA <- Both/DUA/Sp/A_armexitA.v l.40, l.50, l.63 (md5                                 );
                                                 cells_someA's bound AddrA.img_hi -> AddrAU.img_hi (the AU image top, by name)
   and one NEW lemma (            Q3): sm_free2A_free, ArmStmtA.sm_free2A (two free slots, actx_okA r12) gives one
   FrameOccA.sm_free (the note site's class-3 premise at an AU arm's own context; 11-15 used ArmStmtA.push_sm_freeA at
   dsl_step's push_fkA context, which AU has not).
   Each Section keeps the 11-15 Section's variables that its lemmas use (Context rc; AI), so the closed statements have the
   11-15 argument lists. No address literal. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ===================================================================== *)
(** ** 11-15 A_armexitA's three image-free cell lemmas                   *)
(* ===================================================================== *)

(** an address is in a write set or outside it *)
Lemma outside_decA : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & IN & R)].
  - destruct (Z.lt_ge_cases x lo); [left; split; [lia| exact O]|].
    destruct (Z.lt_ge_cases x hi); [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
  - right. exists l, h. split; [right; exact IN| exact R].
Qed.

(** cells whose bytes a step left alone are still cells *)
Lemma rw_cells_agreeA : forall (m m' : word -> option byte) A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) by (apply EQ; lia).
    specialize (WW i Hi). unfold wview in *. rewrite E. exact WW.
Qed.

(** a cell past the image is a mapped byte (its read does not fall back to the image) *)
Lemma cells_someA : forall (m : word -> option byte) A cs, rw_cells psegs m A cs -> AddrAU.img_hi <= A ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (H0 & H1 & HB)] _] HA x Hx. pose proof (cells_bytes_length cs Hwf) as CL.
  pose proof (bv_unsigned_in_range 64 x) as XR.
  set (i := Z.to_nat (bv_unsigned x - A)).
  assert (Hi : (i < length (cells_bytes cs))%nat) by (subst i; rewrite CL; lia).
  pose proof (HB i Hi) as E.
  assert (Ex : Mem.wa (A + Z.of_nat i) = x).
  { apply bv_eq. rewrite Mem.wa_unsigned by (subst i; lia). subst i. rewrite Z2Nat.id by lia. lia. }
  rewrite Ex in E. rewrite ref_mrd_overlay in E by lia.
  destruct (nth_error (cells_bytes cs) i) eqn:EN; [| apply nth_error_None in EN; lia].
  rewrite E. discriminate.
Qed.

(* ===================================================================== *)
(** ** 11-15 EntryKitA's lb_ablk                                          *)
(* ===================================================================== *)
Section EntryKit.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(* the live blocks lie in the two client windows (heap blocks: AI_block; fake frames: FrameA's post) *)
Definition lb_ablk (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) : Prop :=
  forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b).

Section WithSegs.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.
Local Open Scope Z_scope.   (* the Import above re-opens Cells' scopes; EntryKitA had Z_scope last *)
Variable segs : list Segment.

(* a cell list's facts split at a list boundary (11-15 EntryKitA.v l.152; the route's A_vnvA / A_vnvAW / A_dnoteAW use
   it unqualified through their Import of EntryKitA, now of this file) *)
Lemma rw_cells_app : forall m A cs1 cs2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A (cs1 ++ cs2) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A cs1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 ((WF & B0 & B1 & BA) & (W0 & W1 & WR)).
  apply cells_wf_app in WF. destruct WF as (WF1 & WF2).
  rewrite cells_bytes_app in B1, BA. rewrite cells_size_app in W1, WR. rewrite length_app in B1.
  pose proof (cells_bytes_length cs1 WF1) as L1. pose proof (cells_bytes_length cs2 WF2) as L2.
  split.
  - split; [split; [exact WF1|]|].
    + split; [exact B0|]. split; [lia|]. intros i Hi.
      rewrite (BA i ltac:(rewrite length_app; lia)). apply nth_error_app1. exact Hi.
    + split; [exact W0|]. split; [lia|]. intros i Hi. apply WR. lia.
  - split; [split; [exact WF2|]|].
    + split; [lia|]. split; [lia|]. intros i Hi.
      specialize (BA (length (cells_bytes cs1) + i)%nat ltac:(rewrite length_app; lia)).
      rewrite nth_error_app2 in BA by lia. replace (length (cells_bytes cs1) + i - length (cells_bytes cs1))%nat with i in BA by lia.
      rewrite <- BA. f_equal. f_equal. rewrite L1. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply WR. lia.
Qed.
End WithSegs.
End EntryKit.

(* ===================================================================== *)
(** ** 11-15 ArmFrameA's lb_ablk_LBa and sm_free_LBa                      *)
(* ===================================================================== *)
Section ArmFrameA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the live blocks lie in the two client windows: the heap blocks by AI_block, the callers' fake frames by actx *)
  Lemma lb_ablk_LBa : forall L RNG st F LA LBL m,
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m ->
    (forall b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
    lb_ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL).
  Proof.
    intros L RNG st F LA LBL m HP FKA b Hb. pose proof Hb as Hb0. unfold LBa in Hb. apply in_app_or in Hb.
    destruct Hb as [Hb|Hb]; [| exact (FKA b Hb)].
    apply in_map_iff in Hb. destruct Hb as ([[p A] n] & <- & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP Hb0)
      as (_ & (ABK & _) & _). exact ABK.
  Qed.

  (** a free class-c slot among the callers' fake frames is free in the whole list (heap blocks are not fake frames) *)
  Lemma sm_free_LBa : forall F LA LBL c,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) c.
  Proof.
    intros F LA LBL c (pos & P & NI). exists pos. split; [exact P|]. intros H. unfold LBa in H.
    apply in_app_or in H. destruct H as [H|H]; [| exact (NI H)].
    apply in_map_iff in H. destruct H as ([[p A] n] & E & _). unfold to_ablock in E. discriminate E.
  Qed.
End ArmFrameA.

(* ===================================================================== *)
(** ** NEW (            Q3): one free slot out of sm_free2A               *)
(* ===================================================================== *)
(** an AU arm calls its note site at its own context F: actx_okA's r12 sm_free2A (ac_L F) (ac_fk F) 3 gives the site's
    class-3 premise FrameOccA.sm_free (ac_L F) (ac_fk F) 3 (its first slot) *)
Lemma sm_free2A_free : forall L LB c,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.sm_free2A L LB c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB c.
Proof.
  intros L LB c (p1 & p2 & H1 & H2 & NE & N1 & N2). exists p1. split; [exact H1| exact N1].
Qed.
