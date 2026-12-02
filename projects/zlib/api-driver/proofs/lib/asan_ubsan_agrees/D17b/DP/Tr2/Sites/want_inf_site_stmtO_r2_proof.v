(*                      (api r2          PLAIN, pin            , lps         ): THE PROOF of the site
                                          (         ,         ) at the concrete instance librep := Tr2/LibRepP.librepP srep_def
   srep_inf trep tfp, hp := hpP (        R7,    ; the want_inf half of                      , given by                      ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_inf_site_stmtO_r2_proof (   ).                 11-15 proof
   w2 D17b/DP/Sp/A_wantinfO.v (want_inf_siteO, md5         ) by                     (every rule's count checked), with the r2
   edits of               's want_def twin want_def_site_stmtO_r2_proof.v (        ) made the same way here. r2 changes:
   - the r2 vocabulary Tr2/{PSpFrame, ArmStmtP, LibRepP}, the r2 libraries Tr2/Sp/{P_aflag, P_mut_lib, PA_fr_lib, PA_lib, PA_minv,
     PA_model, PA_sites, PA_hnO} (built in      ), the r2 walk Tr2/Sp/H_wantinfP (         , the 11-15 walk relabelled);
   - V at SPF + 520 (11-15: 536), V's end SPF + P_LOCALS_OFF = SPF + 1168 (11-15: 1184), the hn cell SPF + 280 (11-15: 296), the
     band in two pieces (pconsts_transport's r2 form,    ), pactx_ok's seventh conjunct (           C1);
   - the shared lemmas not built for r2 enter as R3 site hypotheses: PA_zsite.zalloc_siteP -> sites/zalloc_siteA_r2;
     PA_grow2.minvc_close_grow2P (librepGP) -> sites/zinl_close2O_r2 (librepG,       's LibRepGrant_r2); the tail WI_TAIL_O ->
     sites/want_inf_tail_stmtO_r2 (         ); TW (towrite_stmt) enters with zalloc_siteA_r2's premises;
   - the helper lemmas the 11-15 proof imported from A_wantdefO (prstep_transW, hgetD_mscanW, hs_rel_kindW, pieces_loO,
     fresh_apartW, zgrant_mfW, pwordW / pws_pwordW) and PA_zsite's zgrant facts (zgrow_rel, zgrow_wf, zgrant_fields,
     zgrant_dinv) are proved here under their names (          ), their text                                           
     (l.83-166, l.188-214, l.247-291), which proves them on r2 the same way: no r2 module built in       holds them.
   Section hypotheses: the 11-15 A_wantinfO.v l.114-124 ones (srep_def_frame, srep_inf_frame, trep_frame, trep_fp, MALLOC), the
   R3 sites above (want_inf_tail_stmtO_r2 for 11-15 WI_TAIL_O l.125, zalloc_siteA_r2, zinl_close2O_r2), TW, and LibRepP's law
   trep_arena (for LR_ARENA, which zalloc_siteA_r2 takes). *)
(*         (Part D,           ): THE want_inf SITE P, proved: A_wantinfP_stmt.want_inf_site_stmtP from want_inf_tail_stmtP
   (the create tail, a named hypothesis as U's WI_TAIL), in A_wantinf's shape and        's A_wantdefP layout. Machine:
   H_wantinfP (the plain walk), P_mut_lib.tr_hget (dsl_hget), PA_zsite.zalloc_siteP (dsl_zalloc); relation: PA_fr_lib's frames,
   PA_minv.minvc_close_arm (hit), PA_grow2.minvc_close_grow2P (create, the ruled librepGP premise); model: ArmD.A26D's runs,
   PA_model.u8_sim,        's A_wantdefP.hgetD_mscanW (the kit's scan vs V's) and pieces_loP. *)
(* unit-d            (G2 ORIG_S, the want_inf site family, INLINED-FRAME EDITION, DRAFT r0, NOT COMPILED): THE want_inf
   SITE in the ORIGINAL plain image, A_wantinfO_stmt.want_inf_site_stmtO from want_inf_tail_stmtO (A_wantinfOT). Made
   from the mover's twin of                    (        ) by        's edits of his want_def site (A_wantdefO imp1), by
   hand:
     - want_inf is called at sp = SPF, its 64-byte frame at SPF - 64 is the only frame below SPF; its saved s0 is the
       arm's x8 (P's dsl_step held V there); V = SPF + 536; dsl_hget's out cell n is want_inf's frame + 8 = SPF - 56;
     - the hn word at SPF + 296 is carried from the site's entry to the tail (hget: the footprint below SPF and V's cursor;
       dsl_zalloc: its presP, PA_hnO.rw_cells_presP_keepO; the inlined new_stream and choices: their footprints) and, on
       a hit, stored through (H_wantinfP.wiP_hitN, sp <= hn): the common close POST takes the footprint W as a
       parameter, with the hn interval when hn <> 0;
     - the window is hnWinO (A_wantdefO_stmt): presP_arm's winVP widened (PA_hnO.presP_weakenO), the hit's store by
       PA_hnO.presP_storeO;
     - the band (PCONSTS_any): carried by PA_minv.pconsts_transport over each munch and by dsl_zalloc's presP, and handed
       to minvc_close_arm / minvc_close_grow2P / the refused path's hand-made MemInvPc;
     - pieces_lo / hgetD_mscanW / the D-step facts come from        's A_wantdefO (V's end by P_LOCALS_OFF), not from
       the twin of A_wantdefP (whose V end is the patched frame's); the lemma names of this file end in O.
   OPEN for the compile:        's A_wantdefO / A_wantdefO_stmt / PA_hnO / PA_minv r1, unit-d's PA_zsite Orig/ edition
   (its post's shape is taken as on P; the band is passed by goal in case it asks for it), the Require-map editions of
   H_wantinfP / H_wantinfPT (wi-r1). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free: the mover's form *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_mut_lib PA_fr_lib PA_lib PA_minv PA_model PA_sites PA_hnO H_wantinfP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 zinl_close2O_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_inf_site_stmtO_r2 want_inf_tail_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* r2: the helper lemmas of 11-15 A_wantdefO (imported by A_wantinfO), from want_def_site_stmtO_r2_proof.v l.83-166 *)
(* ===================================================================== *)
(** ** small model facts (A26_model / A_wantdef / A_lib / A_keep restated: those files are bound to the UBSan image)  *)
(* ===================================================================== *)
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma choiceD_prstepW : forall n d, prstep d (snd (choiceD n d)).
Proof. intros n d. unfold choiceD. pose proof (u8D_prstep d). destruct (u8D d); exact H. Qed.
Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Definition pwordW (slot : N) (hs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) hs (0, 0, 0))).
Lemma pws_pwordW : forall c slot, nthN slot (pws c) 0 = pwordW slot (mv_h c).
Proof.
  intros c slot. unfold pws, pwordW. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.
Lemma fresh_apartW {rc : runConstT} : forall st (LB LA LBL : list block) (b b' : block) m,
  RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros st LB LA LBL b b' m HP Hb'.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
  { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
  cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
  assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
  eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
  apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
Qed.

(** the kit's circular scan vs V's (P_mut_model.hscan_mscan, restated: P_mut_model is an old-design file) *)
Section Scan.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Lemma hs_rel_kindW : forall dh mh i, hs_rel hp dh mh -> (i < length dh)%nat -> hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.
  Lemma hscan_mscanW : forall k i b kind dh mh,
    hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
    hscan DslZlib.Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh
    = match mscan k i b kind mh with None => None | Some s => Some (Z.to_N s) end.
  Proof.
    induction k as [|k IH]; intros i b kind dh mh R L B I0; cbn [hscan mscan]; [reflexivity|].
    change (DSL_HANDLES DslZlib.Lz) with 16%N.
    assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
    { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
      apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    rewrite ES. rewrite nthN_nth. replace (N.to_nat (Z.to_N ((b + i) mod 16))) with (Z.to_nat ((b + i) mod 16)) by lia.
    rewrite <- (hs_rel_kindW dh mh) by (try exact R; rewrite L; pose proof (Z.mod_pos_bound (b + i) 16); lia).
    destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((b + i) mod 16)) mh hzero)) kind) as [E|NE]; [reflexivity|].
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. apply IH; auto. lia.
  Qed.

  (** dsl_hget's model (ArmD.A26D.hgetD) = P_mut_lib.tr_hget's scan from V's choice byte (both P sites use it) *)
  Lemma hgetD_mscanW : forall (PAY CFG : Z) (d : DS) (c : vmc) (kind : Z), vm_rel hp PAY CFG d c -> vm_wf d ->
    hgetD kind d = (match mscan 16 0 (u8_val c (to_bytes (d_prog d))) kind (mv_h c) with
                    | None => None
                    | Some s => Some (Z.to_N s, nthN (Z.to_N s) (d_h (snd (u8D d))) h_empty)
                    end, snd (u8D d)).
  Proof.
    intros PAY CFG d c kind REL WF.
    pose proof (u8_sim hp PAY CFG d c REL WF) as (U8 & _ & _ & K1).
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    unfold hgetD, choiceD. destruct (u8D d) as [b0 d1] eqn:EU. cbn [fst snd] in U8, K1 |- *. subst b0.
    change (DSL_HANDLES DslZlib.Lz) with 16%N. cbn [N.eqb].
    assert (EH1 : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & X & _); exact X).
    rewrite EH1. change (N.to_nat 16) with 16%nat. change 0%N with (Z.to_N 0).
    rewrite (hscan_mscanW 16 0 (u8_val c (to_bytes (d_prog d))) kind (d_h d) (mv_h c) HSR (vw_h_len _ WF) BR ltac:(lia)).
    destruct (mscan 16 0 (u8_val c (to_bytes (d_prog d))) kind (mv_h c)); reflexivity.
  Qed.
End Scan.

(* r2: the pure facts about the granted allocation of 11-15 PA_zsite.v l.61-85, proved here under their names (RULING    ; no
   built r2 module holds them); zgrant is zinl_mallocO_r2's, zgrow_c zinl_grantO_r2's (the 11-15 texts word for word) *)
Lemma zgrow_rel : forall hp PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrant d p t) (zgrow_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *. unfold zgrant, zgrow_c. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

(** the two program choices of the create path vs H_wantinfP's [wi_wbP] (A_wantinf.choices2_sim on P) *)
Lemma choices2_simO : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hpP PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hpP PAY CFG (snd (choiceD 5 (snd (choiceD 8 d)))) (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
  /\ vm_wf (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ dkeep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ prstep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ ZArmsGen.iwb_of (8 + Z.of_N (fst (choiceD 8 d))) (fst (choiceD 5 (snd (choiceD 8 d)))) = wi_wbP c P
  /\ -15 <= wi_wbP c P <= 47.
Proof.
  intros PAY CFG d c REL WF P.
  assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hpP PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hpP PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hpP PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
    unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
  destruct (STEP 8%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
  destruct (STEP 5%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
  rewrite F1, F2.
  pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (set_pc c (u8_pc c)) P) as B2.
  split; [exact R2|]. split; [exact W2|].
  split; [eapply dkeep_trans; [exact K1| exact K2]|].
  split; [eapply prstep_transW; [exact S1| exact S2]|].
  set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
  pose proof (Z.mod_pos_bound b1 8 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 5 eq_refl) as M2.
  split.
  - unfold wi_wbP. fold b1 b2. f_equal.
    + rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    + rewrite Z2N.inj_mod by lia. reflexivity.
  - unfold wi_wbP, ZArmsGen.iwb_of. fold b1 b2.
    repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; lia.
Qed.

(** (definitional check, this instance) A_wantinfP_stmt.want_inf_mP_unfold, moved here with whole-path names: the Orig/
    statement file A_wantinfO_stmt holds statements only (as        's want_def_mO_unfold) *)
Lemma want_inf_mO_unfold : want_inf_mP =
  (g <- DslPrimD.dsl_hget DslZlib.Lz K_INF ;;
   match g with
   | Some (slot, e) => match h_p e with Some (ZO_inf z st) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (Some (slot, h_n e, z, st)) | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None end
   | None =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None
       else
         bs <- DslPrimD.dsl_choice 8 ;; md <- DslPrimD.dsl_choice 5 ;;
         wi_create_kP_r2 (ZArmsGen.iwb_of (8 + Z.of_N bs) md)
   end).
Proof. reflexivity. Qed.

Section WantInfSiteO.
  Context {rc : runConstT}.
  (** M2's representation predicates and their laws (LibRepP's Section, verbatim) *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Hypothesis MALLOC : rmalloc_stmt.
  (** r2: the 11-15 WI_TAIL_O (A_wantinfO.v l.125) and the shared lemmas not built for r2, as R3 site hypotheses *)
  Hypothesis TW : towrite_stmt.
  Hypothesis want_inf_tail_stmtO_r2 : want_inf_tail_stmtO_r2_stmt LIB hpP.
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt LIB hpP.
  Hypothesis zinl_close2O_r2 : zinl_close2O_r2_stmt.
  Let LR_FRAME := lr_frame_ok srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp.
  Let LR_VM := lr_vm_ok srep_def srep_inf trep tfp.
  (** r2: zalloc_siteA_r2 takes LR_ARENA (its 11-15 PA_zsite Section had it, PA_zsite.v l.96); at the instance it is
      LibRepP.lr_arena_ok, from LibRepP's law trep_arena (11-15 A_wantinfOT / A_wantdefOT, LibRepP's Section) *)
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Let LR_ARENA := lr_arena_ok srep_def srep_inf trep tfp trep_arena.

  (* r2: pieces_loO, from want_def_site_stmtO_r2_proof.v l.247-291 (the 11-15 A_wantdefO one, imported there) *)
  (** the opened relation rides through a footprint in the stack / V window below [hi] (A_wantdef.pieces_lo on P) *)
  Lemma pieces_loO : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (W : list (Z * Z)) (c : vmc) (LA LBL : list block) (errv : word) (hi : Z),
    pactx_ok F ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIB m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) hi -> hi <= ac_sp F + P_LOCALS_OFF ->
    arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_ok m' d LA
    /\ RHEAP st (ac_lb F ++ LA ++ LBL) m' /\ LIB m' d (pws c) LA LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st)
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ rw_cells psegs m' RERRNO [C4 errv] /\ stdout_ptr_cells m' /\ prelro_cells0 m' /\ rauxv_ok m' (ac_ab F).
  Proof.
    intros F d st m m' W c LA LBL errv hi AOK CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX MU WM WB0 HHI.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    unfold P_LOCALS_OFF in HHI. assert (WB : wbelow W (ac_lo F) (ac_sp F + 1168)) by (eapply wbelow_weaken; [exact WB0| lia| lia]).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    split. { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  Theorem want_inf_site_stmtO_r2_proof : want_inf_site_stmtO_r2_stmt LIB hpP.
  Proof.
    unfold want_inf_site_stmtO_r2_stmt. intros until fc. intros AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE TKR OBR HN FRM0.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_WIHN_OFF, ZI_TICKS_P in *. unfold wz in *.
    (* r2: the representation is the site's premise itself (11-15: librepPx with its HA) *)
    pose proof (u8_pre_ofA hpP F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the model: dsl_hget K_INF = the kit's scan from the choice byte ---- *)
    rewrite want_inf_mO_unfold. change K_INF with 4.
    eapply (implMD_run_bind (DslPrimD.dsl_hget DslZlib.Lz 4) (hgetD 4)); [intros st0; apply dsl_hget_run|]. cbv beta.
    pose proof (u8_sim hpP (ac_pay F) (ac_cfg F) d c REL WF) as (U8 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PR1.
    pose proof (u8_val_range c P) as BR.
    rewrite (hgetD_mscanW hpP (ac_pay F) (ac_cfg F) d c 4 REL WF). fold P. cbn [fst snd].
    set (d1 := snd (u8D d)) in *.
    assert (EPG1 : d_prog d1 = d_prog d) by (destruct K1 as [X _]; exact X).
    assert (DI1 : dinv d1) by (eapply prstep_dinv; [exact PR1| exact PCFE| exact DI]).
    assert (MF1 : mf 0 d d1) by (apply prstep_mf; [exact PR1| exact PCFE]).
    assert (PC1 : d_pc d <= d_pc d1 <= d_fe d /\ d_fe d1 = d_fe d).
    { destruct PR1 as (pc1 & r1 & E1' & B1 & _). rewrite E1'. unfold upd_pr. destruct d; cbn in *. lia. }
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(-> & _)]; clear - ALO CE AL AAB AB47; lia).
    assert (Hhn : zu64 hn) by exact HNR.
    assert (HvA : zu64 (ac_sp F + 520)) by (unfold zu64; clear - ALO AAB AB47 AL CE; lia).
    assert (LO80 : ac_lo F + 80 <= ac_sp F) by (clear - ALO; lia).
    assert (SPH : ac_sp F + 8 <= 2^64) by (clear - AAB AB47; lia).
    assert (WVH : forall a, winVP F a -> hnWinO F hn a) by (intros a X; left; exact X).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* ==== want_inf's prologue at sp = SPF; at dsl_hget's entry ==== *)
    apply implM_prefix'.
    eapply (wiP_enter FR fc (ac_sp F) (ac_sp F + 520) hn (ac_lo F) LO80); [exact ST| exact MEMI|].
    intros m1 scr MU1 WM1 MI1 ST1 WFR1.
    destruct (pieces_loO F d st m m1 [(ac_sp F - 64, ac_sp F)] c LA LBL errv (ac_sp F)
                AOK CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold P_LOCALS_OFF; lia))
      as (CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & AUX1).
    assert (V1 : VAT psegs m1 (ac_sp F + 520) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (PB1 : u8ro psegs m1 (mv_prog c) P).
    { rewrite E1. unfold u8ro. eapply bytes_at_transport; [exact PAY| exact MU1|]. unfold zlength in *. subst P. rewrite to_bytes_length. cbn. lia. }
    (* want_inf's frame: scratch | n (= &n, dsl_hget's out cell) | the six saves *)
    unfold wifP, wi_frameP_r2 in WFR1.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) WFR1) as [S1 WFr1]. cbn [cells_size csize Nat.add] in WFr1. change (Z.of_nat 8) with 8 in WFr1.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) WFr1) as [N1 WFs1]. cbn [cells_size csize Nat.add] in WFs1. change (Z.of_nat 8) with 8 in WFs1.
    replace (ac_sp F + -64 + 8) with (ac_sp F + -56) in N1, WFs1 by lia.
    replace (ac_sp F + -56 + 8) with (ac_sp F + -48) in WFs1 by lia.
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv). unfold VSIZE in VBv.
    unfold P_DSL_HGET_W. change AddrP.f_dsl_hget with P_DSL_HGET.
    assert (WIF : forall (m2 : mem) (nv : word),
              munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + -56, ac_sp F + -56 + 8)] m1 m2 -> wmono psegs m1 m2 ->
              rw_cells psegs m2 (ac_sp F + -56) [C8 nv] ->
              wifP (ac_sp F) m2 scr nv x1 x8 x9 x18 x19 x20).
    { intros m2 nv MU2 WM2 HN'. unfold wifP, wi_frameP_r2. apply (proj2 (rw_cells_app psegs _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [eapply rw_cells_transport; [exact S1| exact MU2| exact WM2| cbn; lia]|]. replace (ac_sp F + -64 + 8) with (ac_sp F + -56) by lia.
      apply (proj2 (rw_cells_app psegs _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [exact HN'|]. replace (ac_sp F + -56 + 8) with (ac_sp F + -48) by lia.
      eapply rw_cells_transport; [exact WFs1| exact MU2| exact WM2| cbn; lia]. }
    eapply (tr_hget _ (ac_sp F + 520) (ac_sp F + -56) 4 c P (Z_to_bv 64 0) m1 FR fc);
      [ exact V1| exact WFC| exact MI1| lia| lia| exact PB1| exact PLv| rewrite E1, E2; lia| exact PCFEv| exact FEPLv
      | exact N1| lia| lia| lia | | ].
    - (* ======== MISS: create ======== *)
      intros m2 y13 y14 y15 y16 NF V2 N2 MU2 WM2 MI2. change (chb c P) with (u8_val c P) in NF.
      change (set_pc c (chpc c)) with (set_pc c (u8_pc c)) in V2.
      apply evt_done. rewrite NF. cbv beta iota.
      rewrite (ret_pc_even P_WI_RET_HGET) by (unfold P_WI_RET_HGET; clear; lia).
      pose proof (WIF m2 _ MU2 WM2 N2) as WIF2.
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F + -64)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      assert (SI : scr_ivs LA []) by (intros iv []).
      (* ==== dsl_zalloc(V, 112) from want_inf (new_stream inlined) ==== *)
      apply implM_prefix'. eapply (wiP_miss FR fc (ac_sp F) (ac_sp F + 520)). apply evt_done.
      change SIZEOF_z_stream with (Z.to_N 112).
      apply implMD_bind_cps.
      assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_lo F, ac_sp F); (ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
          unfold sub_fp; cbn [outside]; clear - ALO; intros; lia. }
      destruct (pieces_loO F d st m m2 _ c LA LBL errv (ac_sp F + 520 + 24)
                  AOK CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX MU02 WM02
                  ltac:(unfold wbelow; constructor; [cbn; clear - ALO; lia|]; constructor; [cbn; clear - ALO; lia| constructor]) ltac:(unfold P_LOCALS_OFF; clear; lia))
        as (CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & ERR2 & UP2 & UR2 & AUX2).
      (* the band and the hn word at m2 (the footprint: the stack below SPF and V's cursor) *)
      assert (BAND2 : PCONSTS_any F m2) by (eapply (pconsts_transport F m m2); [exact BAND| exact MU02| exact WM02| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).   (* r2: two band pieces *)
      assert (HN2 : hn = 0 \/ (hn = ac_sp F + 280 /\ exists w0, rw_cells psegs m2 hn [C8 w0])).
      { destruct HN as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply rw_cells_transport; [exact HC| exact MU02| exact WM02| cbn; lia]. }
      assert (LR2' : LIB m2 d1 (pws (set_pc c (u8_pc c))) LA LBL) by (apply (LR_VM m2 d d1 (pws c) LA LBL LR2 KH KT KB KA)).
      assert (SCR2' : scratch_ok m2 d1 LA) by (unfold scratch_ok in SCR2 |- *; rewrite KT; exact SCR2).
      assert (AEF2' : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d1) by (unfold aef_cells in AEF2 |- *; rewrite KC, KS, KN; exact AEF2).
      assert (PR02 : presP F (winVP F) m m2).
      { eapply (presP_arm F st LA LBL m m2 _ []); [exact HP| exact AOK| exact MU02| exact WM02| | exact SI].
        apply wpres_cons_stk; [clear; lia| clear; lia|]. apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
      eapply implMD_mono.
      { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d1 st m2 (set_pc c (u8_pc c)) LA LBL errv (ac_sp F + -64) 112 FR fc);
          first [ exact AOK| exact V2| exact REL1| exact WF1| exact SCR2'| exact HP2| exact LR2'| exact AEF2'| exact SO2| exact ERR2| exact UP2| exact UR2| exact MI2| exact AUX2| exact FRM0
                | exact BAND2| idtac ].
        all: try (rewrite KA; exact CH2). all: try (rewrite KP; exact PAY2). all: try (rewrite KC; exact CFG2).
        all: try exact IB1. all: try (rewrite KC; exact IB2). all: try (try rewrite KC; try rewrite KP; exact IB3).
        all: try exact ST2.
        all: try (unfold P_ZALLOC_STACK, RMALLOC_STACK; clear - ALO; lia).
        all: try (clear - A16; Z.div_mod_to_equations; lia).
        all: try (clear; lia).
        all: fail "WIO: zalloc side". }
      cbv beta. intros [ok d2] st4 ms4 PO. cbn [fst snd].
      destruct PO as (q0 & q1 & q2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m4 & errv4 & -> & ZC & CASE).
      rewrite (ret_pc_even P_WI_RET_ZA) by (unfold P_WI_RET_ZA; clear; lia).
      pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24). unfold P_V_OFF in FRK4, RP24.
      assert (WIF4 : wifP (ac_sp F) m4 scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20).
      { unfold wifP, wi_frameP_r2 in WIF2 |- *. apply (FRK4 _ _ WIF2); cbn; clear; lia. }
      assert (PR04 : presP F (winVP F) m m4) by (eapply presP_trans; [exact PR02| exact PR24]).
      (* the band and the hn word across dsl_zalloc: both above SPF and outside V, so its presP keeps them *)
      assert (BAND4 : PCONSTS_any F m4).
      { (* r2: the band in two pieces, band A [SPF+80, +264) and the prime [SPF+272, +280) *)
        destruct BAND2 as (af & rp & PCA & PCB). exists af, rp. unfold PCONSTS in *. split.
        - eapply (rw_cells_presP_keepO F (winVP F) m2 m4); [exact PCA| exact PR24| unfold P_BAND_OFF; lia| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia|].
          rewrite const_cells_size. intros a Ha X. unfold winVP, P_V_OFF, P_BAND_OFF in *. cbn in Ha. lia.
        - eapply (rw_cells_presP_keepO F (winVP F) m2 m4); [exact PCB| exact PR24| unfold P_PRIME_OFF; lia| unfold P_PRIME_OFF; cbn; lia|].
          intros a Ha X. unfold winVP, P_V_OFF, P_PRIME_OFF in *. cbn in Ha. lia. }
      assert (HN4 : hn = 0 \/ (hn = ac_sp F + 280 /\ exists w0, rw_cells psegs m4 hn [C8 w0])).
      { destruct HN2 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply (rw_cells_presP_keepO F (winVP F) m2 m4); [exact HC| exact PR24| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      destruct ok.
      2:{ (* ======== the arena refused: want_inf returns NULL, nothing changed ======== *)
        destruct CASE as (Ed2 & Ea0 & V4 & CH4 & SCR4 & HP4 & LR4). subst d2 ra0. cbn [negb]. apply implMD_ret. unfold wz.
        eapply (wiP_znull FR fc (ac_sp F) (ac_sp F + 520) (ac_lo F) LO80 _ m4); [exact ST4| exact MI4| exact WIF4|].
        intros ST5. unfold wiA_postO. cbn [fst snd].
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m4, (set_pc c (u8_pc c)), 0.
        split; [reflexivity|]. split; [exact FRM0|].
        split. { exists LA, LBL, errv4.
          split; [exact V4|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact BAND4|].
          split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
          split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
          split; [exact IB1|]. split; [replace (d_cfg d1) with (d_cfg d) by (symmetry; exact KC); exact IB2|]. split; [replace (d_prog d1) with (d_prog d) by (symmetry; exact KP); exact IB3|].
          split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST5| exact AUX4]. }
        split; [eapply presP_weakenO; [exact WVH| exact PR04]|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| clear; lia]|].
        split; [intros HNZ; destruct HN4 as [E|(_ & w & HC)]; [contradiction| exists w; split; [exact HC| exact I]]|].
        reflexivity. }
      (* ======== granted: the fresh zeroed 128-byte block (p, A) heads the arena; the inlined new_stream ======== *)
      destruct CASE as (p & A & Ed2 & Ea0 & RBR & LIVE & V4 & REL4 & WFd4 & CH4 & SCR4 & HP4 & LR4 & QC4). subst d2 ra0. cbn [negb]. unfold wz.
      pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      (* r2: the grant as zinl_grantO_r2's zinl_grantP (zalloc_siteA_r2's true branch is its conjunction), for zinl_close2O_r2 *)
      assert (ZG4 : zinl_grantP LIB hpP F d1 st (set_pc c (u8_pc c)) LA LBL m2 (ac_sp F + -64) 112 st4 m4 errv4 p A).
      { unfold zinl_grantP. split; [exact ZC|]. split; [exact RBR|]. split; [exact LIVE|]. split; [exact V4|]. split; [exact REL4|].
        split; [exact WFd4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4| exact QC4]. }
      set (c4 := zgrow_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
      pose proof (zgrant_fields d1 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      assert (EAR4 : mv_arena c4 = A) by (subst c4; unfold zgrow_c; vmcbn; reflexivity).
      assert (EHV4 : mv_h c4 = mv_h c) by (subst c4; unfold zgrow_c; vmcbn; reflexivity).
      assert (FAR4 : rw_cells psegs m4 P_FA_READY [CB 1 [Z_to_bv 8 1]]).
      { pose proof LR4 as [HA4 X]. exact (LibRepP.lux_fa_ready X). }
      (* ==== the model: the two choices (pure D steps) ==== *)
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      pose proof (choices2_simO (ac_pay F) (ac_cfg F) (zgrant d1 p (16 + 112)) c4 REL4 WFd4) as CS. cbv zeta in CS.
      assert (EPg : to_bytes (d_prog (zgrant d1 p (16 + 112))) = P). { subst P. f_equal. transitivity (d_prog d1); [reflexivity| exact KP]. }
      rewrite EPg in CS.
      destruct CS as (REL7 & WF7 & K47 & PS47 & EQW & RW).
      remember (snd (choiceD 5 (snd (choiceD 8 (zgrant d1 p (16 + 112)))))) as d7 eqn:ED7.
      rewrite EQW.
      pose proof K47 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
      rewrite G_pg in JP. rewrite G_cf in JC. rewrite G_fe in JFE. rewrite G_h in JH. rewrite G_t in JT. rewrite G_ar in JA. rewrite G_bl in JB. rewrite G_sc in JS. rewrite G_an in JN. rewrite G_ob in JOB.
      assert (ECg : d_cfg (zgrant d1 p (16 + 112)) = d_cfg d) by (transitivity (d_cfg d1); [reflexivity| exact KC]).
      assert (EPGg : d_prog (zgrant d1 p (16 + 112)) = d_prog d) by (transitivity (d_prog d1); [reflexivity| exact KP]).
      assert (IB2g : ac_cfg F + zlength (d_cfg (zgrant d1 p (16 + 112))) <= ac_pay F) by (rewrite ECg; exact IB2).
      assert (IB3g : ac_pay F + zlength (d_prog (zgrant d1 p (16 + 112))) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EPGg; exact IB3).
      pose proof (u8_pre_ofA hpP F (zgrant d1 p (16 + 112)) st4 m4 c4 ((p, A, 16 + 112) :: LA) LBL AOK V4 REL4 WFd4 CH4 HP4 IB1 IB2g IB3g) as (WFC4 & PRE4 & _ & _).
      rewrite EPg in PRE4.
      assert (E1c4 : mv_prog c4 = ac_pay F) by (subst c4; unfold zgrow_c; vmcbn; exact E1).
      assert (E2c4 : mv_prog_len c4 = zlength (d_prog d)) by (subst c4; unfold zgrow_c; vmcbn; exact E2).
      pose proof (fresh_apartW st4 (ac_lb F) LA LBL (p, A, 16 + 112) (ac_buf F) m4 HP4 ltac:(apply in_or_app; left; exact INB)) as APB. cbn [blk_addr blk_size fst snd] in APB.
      assert (PBL : Z.of_nat (length P) = zlength (d_prog d)) by (subst P; rewrite to_bytes_length; reflexivity).
      assert (PB4 : u8ro psegs m4 (mv_prog c4) P) by (rewrite E1c4; unfold u8ro; subst P; rewrite <- KP; exact PAY4).
      (* the fresh block as five cells: [0,64) | zalloc | zfree | opaque | [88,112) *)
      assert (E112 : sum_nat [64; 8; 8; 8; 24]%nat = Z.to_nat 112) by (vm_compute; reflexivity).
      pose proof (rw_cells_split_CB psegs m4 (A + 16) [] (Z.to_nat 112) _ [] [64; 8; 8; 8; 24]%nat QC4 E112) as QC5. cbn [mk_CB_cells app] in QC5.
      replace (firstn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))) with (repeat (Z_to_bv 8 0) 64) in QC5 by (vm_compute; reflexivity).
      replace (firstn 24 (skipn 8 (skipn 8 (skipn 8 (skipn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))))))) with (repeat (Z_to_bv 8 0) 24) in QC5 by (vm_compute; reflexivity).
      (* ==== the inlined new_stream's hook stores; the two inlined dsl_u8 choices; inflateInit2_'s arguments ==== *)
      apply implM_prefix'.
      unfold wifP in WIF4.
      eapply (wiP_fill _ (ac_sp F) (ac_sp F + 520) (ac_lo F) (A + 16) c4 P scr);
        [ clear - AL CE ALO; lia| clear - ALO; lia| clear - AAB AB47; unfold VSIZE; lia| clear - A16; Z.div_mod_to_equations; lia
        | clear - BA1; lia| clear - BA2; Z.div_mod_to_equations; lia| clear - BA4 CE; lia
        | exact V4| exact PB4| exact MI4| exact PRE4| rewrite E1c4, E2c4; clear - PTOP CE; lia
        | rewrite E1c4, E2c4; clear - APB IB1 IB2 IB3; unfold zlength in *; lia
        | replace (ac_sp F - 64) with (ac_sp F + -64) by lia; exact ST4| clear - ALO; lia
        | replace (ac_sp F - 64) with (ac_sp F + -64) by lia; exact WIF4
        | exact QC5| exact FAR4|].
      intros m7 z14 v2 V7 PB7 MI7 ST7 MU47 WM47 QC7 WIF7. apply evt_done.
      replace (ac_sp F - 64) with (ac_sp F + -64) in ST7, WIF7 |- * by lia.
      (* ==== stack, the band and the hn word at m7 ==== *)
      assert (STF7 : stk psegs m7 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m7 (ac_lo F) (ac_sp F + -64) _ ST7 WIF7 ltac:(clear - ALO; lia)) as X. cbn [wi_frameP_r2 cells_size csize Nat.add] in X.
        replace (ac_sp F + -64 + Z.of_nat 64) with (ac_sp F) in X by (clear; lia). exact X. }
      assert (BAND7 : PCONSTS_any F m7) by (eapply (pconsts_transport F m4 m7); [exact BAND4| exact MU47| exact WM47| unfold P_BAND_OFF; cbn; clear - BA4 CE ALO AL; lia| unfold P_PRIME_OFF; cbn; clear - BA4 CE ALO AL; lia]).   (* r2: two band pieces *)
      assert (HN7 : hn = 0 \/ (hn = ac_sp F + 280 /\ exists w0, rw_cells psegs m7 hn [C8 w0])).
      { destruct HN4 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply rw_cells_transport; [exact HC| exact MU47| exact WM47| cbn; clear - BA4 CE ALO AL E; lia]. }
      (* ==== the relation for d7 at m7, the representation still at the list before the grant (PA_grow2) ==== *)
      set (c7 := v2) in *.
      assert (EAR7 : mv_arena c7 = A) by (subst c7 v2 c4; unfold zgrow_c; vmcbn; reflexivity).
      assert (EHV7 : mv_h c7 = mv_h (set_pc c (u8_pc c))) by (subst c7 v2 c4; unfold zgrow_c; vmcbn; reflexivity).
      assert (IB2d : ac_cfg F + zlength (d_cfg d1) <= ac_pay F) by (rewrite KC; exact IB2).
      assert (IB3d : ac_pay F + zlength (d_prog d1) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite KP; exact IB3).
      (* r2: the 11-15 PA_grow2.minvc_close_grow2P (librepGP) is the site zinl_close2O_r2 (librepG over the representation) *)
      assert (MC7 : MemInvPc (librepG LIB) hpP F d7 st4 m7 c7).
      { eapply (zinl_close2O_r2 LIB hpP LR_FRAME F d1 d7 st st4 m2 m4 m7 _ (set_pc c (u8_pc c)) c7 LA LBL errv4 p A 112 (ac_sp F + -64));
          first [ exact AOK| exact IB1| exact IB2d| exact IB3d| exact ZG4| exact MU47| exact WM47| exact MI7| exact STF7
                | exact V7| exact REL7| exact WF7| exact EAR7| exact EHV7| exact JA| exact JH| exact JT| exact JB| exact JP| exact JC| exact JS| exact JN| exact BAND7| idtac ].
        all: try (clear - ALO; lia). all: try (clear; lia).
        all: try (unfold wgrow, VSIZE, P_V_OFF; constructor; [right; left; cbn; clear; lia|]; constructor; [right; right; cbn; clear; lia| constructor]).
        all: try (unfold wgrow, VSIZE, P_V_OFF; constructor; [right; right; cbn; clear; lia|]; constructor; [right; left; cbn; clear; lia| constructor]).
        all: fail "WIO: grow side". }
      (* ==== D-side facts for d7 ==== *)
      assert (DIg : dinv (zgrant d1 p (16 + 112))) by (apply zgrant_dinv; [exact DI1| clear; lia| exact LIVE]).
      assert (PCg : d_pc (zgrant d1 p (16 + 112)) <= d_fe (zgrant d1 p (16 + 112))) by (rewrite G_pc, G_fe; clear - PC1; lia).
      assert (DI7 : dinv d7) by (eapply prstep_dinv; [exact PS47| exact PCg| exact DIg]).
      assert (PC7 : d_pc d7 <= d_fe d7). { destruct PS47 as (pc7 & r7 & E7 & B7 & _). rewrite E7. unfold upd_pr. destruct (zgrant d1 p (16 + 112)); cbn in *. clear - B7 PCg; lia. }
      assert (MF7 : mf 0 d d7).
      { replace 0 with (0 + (0 + 0)) by reflexivity. eapply mf_trans; [exact MF1| eapply mf_trans; [apply zgrant_mfW; clear - PC1; lia| apply prstep_mf; [exact PS47| exact PCg]| clear; lia| clear; lia]| clear; lia| clear; lia]. }
      assert (TK7 : d_alloc_n d7 + 1 < 2^31) by (rewrite JN, KN; exact TKR).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite JOB, KOB; exact OBR).
      assert (PR47 : presP F (winVP F) m4 m7).
      { intros a Ha HC.
        assert (INbL : In (p, A, 16 + 112) (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
        split; [| intros X; apply WM47; exact X]. apply MU47. rewrite wa_unsigned by lia. cbn.
        unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC.
        destruct HC as [[H1 H2]|[HC|[HC NU]]].
        - split; [clear - H2; lia|]. split; [clear - H1 BA4 CE ALO; lia| exact I].
        - destruct HC as (b' & Hb' & Hr'). pose proof (fresh_apartW st4 (ac_lb F) LA LBL (p, A, 16 + 112) b' m4 HP4 ltac:(apply in_or_app; left; exact Hb')) as D.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; left; exact Hb')) as (P1 & P2 & P3 & P4 & P5).
          cbn [blk_addr blk_size fst snd] in D. split; [clear - Hr' P4 CE ALO; lia|]. split; [clear - D Hr'; lia| exact I].
        - split; [clear - HC AL CE ALO; lia|]. split; [clear - HC BA5 BA1 BA3; lia| exact I]. }
      assert (PR07 : presP F (hnWinO F hn) m m7).
      { eapply presP_weakenO; [exact WVH|]. eapply presP_trans; [exact PR04| exact PR47]. }
      (* ==== the tail ==== *)
      rewrite <- EAR7 in QC7 |- *.
      assert (QC7' : rw_cells psegs m7 (mv_arena c7 + 16) ZiStmtDP.fresh_zstream_cells').
      { unfold ZiStmtDP.fresh_zstream_cells', ZiStmtDP.P_FA_ZALLOC_HOOK'', ZiStmtDP.P_FA_ZFREE_HOOK''. exact QC7. }
      eapply (want_inf_tail_stmtO_r2 F d d7 st4 m m7 c7 (d_arena d1) p hn scr (wi_wbP c4 P)
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ _ _ _ _ _ _ _ FR fc);
        first [exact AOK| exact MC7| exact DI7| exact PC7| exact TK7| exact OB7| exact PR07| exact MF7| exact ST7| exact WIF7| exact HN7| exact JA| exact QC7'
              | exact RW| exact FRM0| idtac].
    - (* ======== HIT: a live K_INF stream in slot [slot] ======== *)
      intros slotz m2 y13 y14 y15 y16 FD. cbv zeta. intros V2 N2 MU2 WM2 MI2. change (chb c P) with (u8_val c P) in FD.
      change (set_pc c (chpc c)) with (set_pc c (u8_pc c)) in V2.
      apply evt_done. rewrite FD. cbv beta iota.
      set (ev := nth (Z.to_nat slotz) (mv_h c) hzero) in *.
      destruct (mscan_range 16 0 (u8_val c P) 4 (mv_h c) slotz FD) as (SLR & HKD).
      set (slot := Z.to_N slotz) in *.
      assert (SLT : (slot < 16)%N) by (subst slot; lia).
      set (e := nthN slot (d_h d1) h_empty) in *.
      assert (Ee : e = nthN slot (d_h d) h_empty) by (subst e; rewrite KH; reflexivity).
      assert (LDH : length (d_h d) = 16%nat) by exact (vw_h_len _ WF).
      assert (HRe : h_rel hpP (nth (N.to_nat slot) (d_h d) h_empty) ev).
      { subst ev slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia. apply hs_rel_nth; [exact HSR| rewrite LDH; lia]. }
      rewrite <- nthN_nth, <- Ee in HRe.
      assert (HK : h_kind e = K_INF).
      { rewrite Ee, nthN_nth. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
        rewrite <- (hs_rel_kindW hpP (d_h d) (mv_h c)) by (try exact HSR; rewrite LDH; lia). exact HKD. }
      assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite LDH. clear - SLT; lia. }
      destruct (lr_kinds_ok srep_def srep_inf trep tfp m d (pws c) LA LBL e LR INe) as (_ & KI & _).
      destruct (proj1 KI HK) as (z & ist & EO).
      rewrite EO. cbv beta iota. apply implMD_ret.
      destruct ev as [[ek ep] en] eqn:EEV. unfold h_rel in HRe. rewrite EO in HRe. cbn [hpp hnn fst snd] in *.
      destruct HRe as (EK & Hp & EPR & EN).
      cbn [hpP] in Hp. assert (Hp1 : 1 <= ep < 2^64) by (clear - Hp; lia).
      rewrite (ret_pc_even P_WI_RET_HGET) by (unfold P_WI_RET_HGET; clear; lia).
      assert (HE : nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := h_n e |}).
      { fold e. destruct e as [ek' ep' en']; cbn in HK, EO |- *. subst ek' ep'. reflexivity. }
      assert (PWE : nthN slot (pws (set_pc c (u8_pc c))) 0 = ep).
      { rewrite pws_pwordW. unfold pwordW. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
        cbn [mv_h set_pc]. change (nth (Z.to_nat slotz) (mv_h c) (0, 0, 0)) with ev. rewrite EEV. reflexivity. }
      pose proof (wf_h c WFC) as HWF. pose proof (wf_h_len c WFC) as HLc.
      assert (HNV : 0 <= en < 2^64).
      { assert (INv : In (ek, ep, en) (mv_h c)) by (rewrite <- EEV; apply nth_In; rewrite HLc; unfold NHANDLES; lia).
        pose proof (proj1 (Forall_forall _ _) HWF _ INv) as X. cbn in X. destruct X as (_ & _ & X). exact X. }
      assert (ENe : h_n e = en) by (symmetry; exact EN).
      (* want_inf's frame at m2 *)
      pose proof (WIF m2 _ MU2 WM2 N2) as WIF2.
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F + -64)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      assert (SI : scr_ivs LA []) by (intros iv []).
      assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_lo F, ac_sp F); (ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; clear - ALO; intros; lia. }
      assert (PR02 : presP F (hnWinO F hn) m m2).
      { eapply presP_weakenO; [exact WVH|]. eapply (presP_arm F st LA LBL m m2 _ []); [exact HP| exact AOK| exact MU02| exact WM02| | exact SI].
        apply wpres_cons_stk; [clear; lia| clear; lia|]. apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
      (* the common close: from a final memory m3 reached through the footprint W (the hit's, and the *hn store when hn <> 0) *)
      assert (POST : forall (W : list (Z * Z)) (m3 : mem),
        munch W m m3 -> wmono psegs m m3 -> wbelow W (ac_lo F) (ac_sp F + 1168) ->
        disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 ->   (* r2: two band pieces *)
        mem_inv psegs m3 -> stk psegs m3 (ac_lo F) (ac_sp F) -> VAT psegs m3 (ac_sp F + 520) (set_pc c (u8_pc c)) ->
        presP F (hnWinO F hn) m m3 -> (hn <> 0 -> rw_cells psegs m3 hn [C8 (Z_to_bv 64 en)]) ->
        wiA_postO LIB hpP F d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Some (slot, h_n e, z, ist), d1) st
          (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 ep) (Z_to_bv 64 en) (Z_to_bv 64 (ac_sp F + -56)) y13 y14 y15 y16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m3 (seg_rom psegs))).
      { intros W m3 MU' WM' WB DJA DJB MI3 STF V3 PR3 HC3. unfold wiA_postO, wz. cbn [fst snd].
        assert (WA : warm W (ac_lo F) (ac_sp F + 1168) []) by (apply warm_of_wbelow; exact WB).
        assert (SO3 : stdout_file m3 (ps_so st)) by (eapply stdout_file_frame; [exact SO| exact MU'| exact WM'| exact WB| clear - AL CE; lia]).
        assert (SCR3 : scratch_ok m3 d1 LA).
        { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU'| exact WM'| eapply wbelow_scratchW; [exact WB| exact CE]].
          intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
        assert (BAND3 : PCONSTS_any F m3) by (eapply (pconsts_transport F m m3 W); [exact BAND| exact MU'| exact WM'| exact DJA| exact DJB]).
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3, (set_pc c (u8_pc c)), ep.
        split; [reflexivity|]. split; [exact FRM0|].
        split. { eapply (minvc_close_arm LIB hpP LR_FRAME LR_VM F d d1 st st m m3 W [] c (set_pc c (u8_pc c)) LA LBL errv
                          V REL WF CH HP LR AEF PAY CFG IB1 IB2 IB3 ERR UP UR AUX AOK BAND3 MU' WM' WA SI MI3 STF SO3 eq_refl SCR3 V3 REL1 WF1
                          eq_refl eq_refl KA KH KT KB KP KC KS KN). }
        split; [exact PR3|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| clear; lia]|].
        split; [intros HNZ; exists (Z_to_bv 64 en); split; [exact (HC3 HNZ)| cbv beta iota; rewrite ENe; reflexivity]|].
        split; [exact Hp|]. split; [exact SLT|]. split; [rewrite ENe; exact HNV|]. split; [exact HE| exact PWE]. }
      destruct HN as [HN0 | (HNe & w0 & HC0)].
      + (* hn = NULL: return s *)
        eapply (wiP_hit0 FR fc (ac_sp F) (ac_sp F + 520) hn (ac_lo F) Hhn LO80 _ m2 _ ep); [exact HN0| exact Hp1| exact ST2| exact MI2| exact WIF2|].
        intros ST3. apply (POST _ m2 MU02 WM02).
        * unfold wbelow. constructor; [cbn; clear - ALO; lia|]. constructor; [cbn; clear - ALO; lia| constructor].
        * unfold P_BAND_OFF; cbn; lia.
        * unfold P_PRIME_OFF; cbn; lia.
        * exact MI2.
        * exact ST3.
        * exact V2.
        * exact PR02.
        * intros X. exfalso. exact (X HN0).
      + (* hn = &the arm's u64 at SPF + 280 (r2; 11-15: 296): *hn = n; return s *)
        assert (HC2 : rw_cells psegs m2 hn [C8 w0]) by (eapply rw_cells_transport; [exact HC0| exact MU02| exact WM02| cbn; lia]).
        assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2).
        { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU02| exact WM02|].
          constructor; [left; cbn; clear - CE; lia|]. constructor; [left; cbn; clear - CE ALO; lia| constructor]. }
        eapply (wiP_hitN FR fc (ac_sp F) (ac_sp F + 520) hn (ac_lo F) Hhn LO80 _ m2 _ ep en w0);
          [clear - HNe ALO AL CE; lia| rewrite HNe; clear - A16; Z.div_mod_to_equations; lia| exact Hp1| exact HNV
          | right; clear - HNe; lia| right; clear - HNe; lia| exact ST2| exact MI2| exact WIF2| exact HC2|].
        intros m3 MU3 WM3 MI3 ST3 HC3.
        apply (POST [(ac_lo F, ac_sp F); (ac_sp F + 520 + 16, ac_sp F + 520 + 24); (hn, hn + 8)] m3).
        * eapply munch_trans; [eapply munch_weaken; [| exact MU02]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; clear - ALO HNe; intros; lia.
        * eapply wmono_trans; [exact WM02| exact WM3].
        * unfold wbelow. constructor; [cbn; clear - ALO; lia|]. constructor; [cbn; clear - ALO; lia|]. constructor; [cbn; clear - ALO HNe; lia| constructor].
        * unfold P_BAND_OFF; cbn; clear - HNe; lia.
        * unfold P_PRIME_OFF; cbn; clear - HNe; lia.
        * exact MI3.
        * exact ST3.
        * unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold VSIZE; cbn; clear - HNe; lia].
        * eapply presP_trans; [exact PR02|]. eapply (presP_storeO F st (LA ++ LBL) m2 m3 _ hn (hn + 8)); [exact HP2| exact AOK| clear - HNe; lia| exact MU3| exact WM3|].
          intros a Ha. right. split; [clear - HNe ALO AL CE; lia| exact Ha].
        * intros _. exact HC3.
  Qed.
End WantInfSiteO.
