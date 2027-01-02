(*                      r1 of D17b/DU/Tr2/Sp/PA_mut.v (RULING    ;              's finding via               and the            ):
   r0 (6eb74065) restated declarations that built 11-15 UBSan originals in       already define (two constants per name).
   r1 drops r0's four blocks "from H_u16.v", "from H_hget.v", "from H_fill.v", "from A26_sim.v" (u16_val, u16_pc, u16_wf,
   u16_pre_next; hget_scan, hget_res, hget_scan_wf; fb_list, fb_last, fill_bytes_fb, fb_last_range, fb_list_length,
   fill_byte_range, fill_bytes_post; pword, u16_two_u8, u16_sim, hscan_sim, hget_sim) and Require Exports the originals
   D17b/DU/Sp/{H_u16, H_hget, H_fill, A26_sim} instead, so PA_mut's users see the one constant per name. Nothing else changes
   (the r0 Local Ltac setting and the DS abbreviation of the A26_sim block are kept). *)
(*                      (api r2          UBSAN, lps         ; piece               for                ,            ,    ;     
           's word       ):                         = the UBSan (DU) twin of            's plain                        
   (                                                                  , md5         ), same names (   ). DIFFERENCES from the
   DP twin, each listed: (1) the image modules D17b.DP -> D17b.DU (AddrU, DUImg, DU RMallocRep / RMallocTree / RMalloc_ifaceP,
   DU Pf F_printf_iface / F_pop_arg, D17b/DU/Tr2/{PSpFrame, ArmStmtP}, the DU Tr2/Sp twins P_aflag, P_u16_u64, PA_fr_lib,
   PA_lib, PA_minv, PA_model); D17b/DP/Sp/PSpPres -> D17b/DU/Sp/USpPres (as DU Tr2/Sp/PA_fr_lib); the DP Tr2/Sp/P_hclear ->
   its DU twin                         (      ); (2) zgrant: on UBSan the arena grant is dsl_zalloc's, so zgrant comes from
   the site sites/du/dsl_zalloc_spec_r2 (         , proved), not from the plain zinl_mallocO_r2 (same body:
   sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d))). No other change:
   the frame literal is P_V_OFF (r2 UBSan 504) as in the DP twin. The DP twin's own header follows. *)
(*                        (api r2          PLAIN, lps         ; piece            for                ): D17b/DP/Tr2/Sp/PA_mut.v = the 11-15 D17b/DP/Sp/PA_mut.v (w2 copy md5                ) retargeted to the r2 vocabulary: imports to Tr2/PSpFrame, Tr2/ArmStmtP and the Tr2/Sp twins (   ); zgrant from the site zinl_mallocO_r2 (   ); seven imports PA_mut uses no name of are dropped; one frame literal (V offset 536) -> P_V_OFF. Same names. Proof text otherwise unchanged. *)
(* unit-d            (G2 ORIG_S): Orig/ edition r1 of the mover's twin, by                          over
   orig/drafts-s/rules/PA_mut-r1.rules (every rule's count checked): V at the Orig/ frame, ac_sp F + 496 -> + 536 (2x, the
   grow lemma's window); nothing else. The twin was red at l.465 in to1c (ud-z26). Needed by arm 19 (u16_val / u16_sim). *)
(* mmap-port             the relation-level and image-free pieces of plain arm 27 (mutate), extracted with their closure from the U files H_u16, H_hget, H_fill, A26_sim, A26_model, A_lib, U_mutD, A_sites, U_tr_M3, U_mutT (                        ) and ported (                 ); generator                        The image-free copies are candidates for the image-free model module. NEW. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of PA_mut.sub.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144). *)
(* [comment removed for export]












 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.   (*              Printf_pieces/_sn/_lines/_zfmts/_zconvs dropped: PA_mut uses no name of theirs *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.   (*              Pf_iface dropped: no name used *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_u16_u64. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import U_hclear. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model.
(*              the Tr2 frame and the Tr2/Sp twins (   ); P_zalloc's zgrant from the published site zinl_mallocO_r2 (one copy,    );
   PA_sites, PA_zsite, PA_note dropped: PA_mut uses no name of theirs (zalloc_siteP occurs only in a comment) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure.   (* LAST;              ArmStmtP = the r2 Tr2 one *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Export H_u16 H_hget H_fill A26_sim.   (* r1 (   ): the built 11-15 UBSan originals *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.



(* ---- r1 (   ): r0's blocks from H_u16.v, H_hget.v, H_fill.v, A26_sim.v are the built originals, Require Export-ed above ---- *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ---- from A26_model.v (md5         ) ---- *)
Implicit Types (d : DS).
Lemma upd_pr_upd : forall d p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall d p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall d p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall d p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma choiceD_prstep : forall n d, prstep d (snd (choiceD n d)).
Proof. intros n d. unfold choiceD. pose proof (u8D_prstep d). destruct (u8D d); exact H. Qed.
Lemma u16D_prstep : forall d, prstep d (snd (u16D d)).
Proof.
  intros d. unfold u16D. pose proof (u8D_prstep d) as A. destruct (u8D d) as [a d1]. cbn [snd] in A.
  pose proof (u8D_prstep d1) as B. destruct (u8D d1) as [b d2]. cbn [snd] in B |- *. eapply prstep_trans; eauto.
Qed.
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

(* ---- from H_stage.v (md5         ) ---- *)

(* ---- from A_lib.v (md5         ) ---- *)

(* ===================================================================== *)
(** ** handle address words                                             *)
(* ===================================================================== *)
Lemma pws_pword : forall c slot, (N.to_nat slot < length (mv_h c))%nat -> nthN slot (pws c) 0 = pword slot (mv_h c).
Proof.
  intros c slot LT. unfold pws, pword. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the K_RAW / K_ZBUF handle a stage scan hits                       *)
(* ===================================================================== *)
Section Hit.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).

  (** the bytes the stage scan's hit points at (empty when it misses or the slot is empty) *)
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
        /\ bytes_at psegs m (A + 16) (to_bytes bs) /\ hsrc_of kind d = to_bytes bs.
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

(* ---- from U_mutD.v (md5         ) ---- *)

(* ===================================================================== *)
(** ** non-staging updates: graded frames and dinv                       *)
(* ===================================================================== *)
Lemma zgrant_mf : forall d p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(* ===================================================================== *)
(** ** byte-list algebra of the edits                                     *)
(* ===================================================================== *)
Lemma to_bytes_app : forall a b, to_bytes (a ++ b) = to_bytes a ++ to_bytes b.
Proof. intros a b. unfold to_bytes. apply map_app. Qed.
Lemma to_bytes_firstn : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros n l. unfold to_bytes. symmetry. apply firstn_map. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros n l. unfold to_bytes. symmetry. apply skipn_map. Qed.
Lemma to_bytes_set_nthN : forall l i x, to_bytes (set_nthN i l x) = set_nthN i (to_bytes l) (Z_to_bv 8 x).
Proof.
  intros l i x. unfold to_bytes. rewrite !set_nthN_set_nth. generalize (N.to_nat i) as k. intros k. revert k.
  induction l as [|y l IH]; intros [|k]; cbn; try reflexivity. rewrite IH. reflexivity.
Qed.
Lemma upd_set_nth : forall {A} (l : list A) i x, upd l i x = set_nth i l x.
Proof. induction l as [|y l IH]; intros [|i] x; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma nth_error_to_bytes : forall l i b, nth_error (to_bytes l) i = Some b -> Forall (fun z => 0 <= z < 256) l ->
  nth_error l i = Some (bv_unsigned b) /\ nthN (N.of_nat i) l 0 = bv_unsigned b.
Proof.
  intros l i b E FB. unfold to_bytes in E. rewrite nth_error_map in E.
  destruct (nth_error l i) as [z|] eqn:EN; [| discriminate E]. cbn in E. injection E as <-.
  pose proof (proj1 (Forall_forall _ _) FB z (nth_error_In _ _ EN)) as R. cbn in R.
  rewrite unsigned_lit8 by exact R. split; [reflexivity|]. rewrite nthN_nth, Nat2N.id. apply (nth_error_nth _ _ _ EN).
Qed.
Lemma map_byte_of_id : forall l, Forall (fun z => 0 <= z < 256) l -> map byte_of l = l.
Proof.
  induction l as [|x l IH]; intros FB; cbn; [reflexivity|]. inversion FB; subst. rewrite IH by assumption. f_equal.
  unfold byte_of. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.
Lemma zfirstn_length_le : forall n (l : list Z), 0 <= n <= zlength l -> zlength (zfirstn n l) = n.
Proof. intros n l H. unfold zfirstn, zlength in *. rewrite length_firstn. lia. Qed.
Lemma lengthN_zlength : forall (l : list Z), Z.of_N (lengthN l) = zlength l.
Proof. intros l. rewrite lengthN_length. unfold zlength. lia. Qed.

(** fill: gs's [fillD] vs pf's H_fill [fb_list] / [fb_last] *)
Lemma fillD_eq : forall n d, fillD n d = (fb_list (N.to_nat n) (d_rng d), sd_rng d (fb_last (N.to_nat n) (d_rng d))).
Proof. intros n d. unfold fillD. rewrite fill_bytes_post. reflexivity. Qed.
Lemma to_bytes_fb_list : forall k r, to_bytes (fb_list k r) = map (Z_to_bv 8) (fb_list k r).
Proof. intros. reflexivity. Qed.

(* ---- from A_sites.v (md5         ) ---- *)
#[local] Abbreviation mem := (word -> option byte).

Section Sites.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.

  (** right after a granted dsl_zalloc (zalloc_siteP): no live library slot's z_stream lies inside the fresh head block
      ([hput_siteP]'s HV premise; it rides through edits / notes / reports since they keep [d_h], [pws] and [mv_arena]) *)
  Lemma grow_victims_outside : forall st L m (d : DS) c LA LBL p A t,
    librep m d (pws c) LA LBL -> RHEAP st (L ++ ((p, A, t) :: LA) ++ LBL) m ->
    forall (j : N) (ob : DslZlib.zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
      ~ (A <= nthN j (pws c) 0 < A + t).
  Proof.
    intros st L m d c LA LBL p A t LR HP j ob Hj Hpj Hl IN.
    destruct (LR_ZSTRM m d (pws c) LA LBL j ob LR Hj Hpj Hl) as (pv & Av & tv & INv & LO & HI).
    apply In_lib_arena in INv.
    assert (INvL : In (pv, Av, tv) (L ++ ((p, A, t) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact INv).
    assert (INhL : In (p, A, t) (L ++ ((p, A, t) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    assert (NE : blk_id (p, A, t) <> blk_id (pv, Av, tv)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. intros E.
      rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|xx l NI ND']; subst.
      apply NI. rewrite E. rewrite map_app. apply in_or_app. left. apply in_map. exact INv. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INhL INvL NE) as DJ. cbn in DJ.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INvL) as (_ & _ & R3 & _). cbn in R3. lia.
  Qed.
End Sites.

(* ---- from U_tr_M3.v (md5         ) ---- *)

(* ===================================================================== *)
(** ** tr_M4P (11-15 arm 27 walk; its 11-15 addresses blanked by            ): len = len0 + 1, mask = mk + 1, then by mode *)
(** mode 2's clamped fill length: "if (off + len > newn) len = newn - off" as the code tests it (len0 <u newn - off) *)
Definition m4_len2 (off len0 newn : Z) : Z := if len0 <? newn - off then len0 + 1 else newn - off.

(* ---- from U_mutT.v (md5         ) ---- *)
Open Scope dmd_scope.

(* ===================================================================== *)
(** ** small pure facts for the head and the tail                        *)
(* ===================================================================== *)
(** tr_M4's clamped fill length is the model's *)
Lemma m4_len2_model : forall off len0 newn,
  m4_len2 off len0 newn = (if newn - off <? 1 + len0 then newn - off else 1 + len0).
Proof.
  intros off len0 newn. unfold m4_len2.
  destruct (Z.ltb_spec len0 (newn - off)); destruct (Z.ltb_spec (newn - off) (1 + len0)); lia.
Qed.

Lemma fb_list_bytes : forall k x, Forall (fun b => 0 <= b < 256) (fb_list k x).
Proof. induction k as [|k IH]; intros x; cbn [fb_list]; constructor; [apply fill_byte_range| apply IH]. Qed.

Lemma zlength_set_nthN : forall {A} (l : list A) i x, zlength (set_nthN i l x) = zlength l.
Proof. intros A l i x. unfold zlength. rewrite length_set_nthN. reflexivity. Qed.

Lemma firstn_skipn_mid_length : forall {A} (l mid : list A) (a b : nat),
  (a + length mid <= length l)%nat -> b = (a + length mid)%nat -> length (firstn a l ++ mid ++ skipn b l) = length l.
Proof. intros A l mid a b H ->. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma udecN_Z : forall z, 0 <= z -> udecN (Z.to_N z) = udecZ z.
Proof. intros z Hz. unfold udecN. rewrite Z2N.id by exact Hz. reflexivity. Qed.

(** (pf's A26.v has the hex8 twins; copied shape) *)
Lemma hexdigits_aux_length' : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma bytes_ok_hexdigits_aux' : forall f v acc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok acc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma hex2_length : forall v, (2 <= length (DslZlib.hex2 v) <= 22)%nat.
Proof.
  intros v. unfold DslZlib.hex2, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length' 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hex2 : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (DslZlib.hex2 v).
Proof.
  intros v. unfold DslZlib.hex2, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux'; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

(** the client's view ([presP] over V's window) survives edits confined to V and to ONE block of the allocator's list that is
    not main's input buffer (the fresh arena block of dsl_dup) *)
Section PresEdit.
  Context {rc : runConstT}.
  Lemma presP_edit : forall F st LA LBL (p : bptr) (A t : Z) m0 m m' W,
    pactx_ok F -> RHEAP st (ac_lb F ++ ((p, A, t) :: LA) ++ LBL) m0 ->
    munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF + 648) \/ (A <= fst iv /\ snd iv <= A + t)) W ->
    presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL p A t m0 m m' W AOK HP MU WM FW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (INh : In (p, A, t) (ac_lb F ++ ((p, A, t) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INh) as (B1 & B2 & B3 & B4 & B5). cbn [blk_addr blk_size fst snd] in B1, B2, B3, B4, B5.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ (ac_sp F + P_V_OFF <= x < ac_sp F + P_V_OFF + 648) -> ~ (A <= x < A + t) -> outside W x).   (*              the 11-15 literal V offset 536 -> P_V_OFF (r2 520) *)
    { intros x H1 H2. unfold P_V_OFF in H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    unfold pclient, winVP, plib_w, GLOBALS_TOP, P_V_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [exact H2| lia].
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ ((p, A, t) :: LA) ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      assert (NE : blk_id (p, A, t) <> blk_id b).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. intros E. symmetry in E.
        exact (nodup_map_split blk_id (ac_lb F) (((p, A, t) :: LA) ++ LBL) b (p, A, t) ND Hb ltac:(apply in_or_app; left; left; reflexivity) E). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INh HbL NE) as DJ. cbn [blk_addr blk_size fst snd] in DJ.
      apply OUT; lia.
    - unfold PRELRO_LO in *. apply OUT; lia.
  Qed.
End PresEdit.

(* ===================================================================== *)
(** ** the tail                                                            *)
(* ===================================================================== *)
Section Arm27T.
  Context {rc : runConstT}.

  (** the note's line *)
  Definition mut_line (kf : bool) (mode sn off len mask : Z) : list Z :=
    s"mutate kind=" ++ (if kf then s"zbuf" else s"raw") ++ s" mode=" ++ udecN (Z.to_N mode)
    ++ s" src=" ++ udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ len
    ++ s" mask=" ++ DslZlib.hex2 mask ++ nl.

  Lemma mut_line_len : forall kf mode sn off len mask, 1 <= zlength (mut_line kf mode sn off len mask) <= 239.
  Proof.
    intros kf mode sn off len mask. unfold mut_line, zlength, nl. cbv delta [DslBytes.byte].
    pose proof (hex2_length mask) as L0. cbv delta [DslBytes.byte] in L0. generalize dependent (DslZlib.hex2 mask). intros.
    unfold udecN.
    repeat match goal with
    | |- context [udecZ ?v] =>
        let X := fresh "L" in pose proof (udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
    end.
    destruct kf; repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; lia.
  Qed.

  Lemma mut_line_bytes : forall kf mode sn off len mask, Forall (fun ch => 0 <= ch < 256) (mut_line kf mode sn off len mask).
  Proof.
    intros kf mode sn off len mask. unfold mut_line, nl, udecN.
    repeat first [apply bytes_ok_hex2| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
                 | apply bytes_ok_cons; [lia|]| (destruct kf; apply bytes_ok_s)].
  Qed.
End Arm27T.
