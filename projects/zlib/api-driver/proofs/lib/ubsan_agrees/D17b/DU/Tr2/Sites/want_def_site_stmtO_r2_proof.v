(*                       THE PROOF of the DU site                                           (         ,         ;        
                                ; proof owner       ), generic in the representation [librep] / [hp] (           , R3, R7,    ,
      ,    ). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_site_stmtO_r2_proof. r2          UBSAN pin
                       , lps          
   Split (                    ): this file is the HEAD, from want_def's entry to deflateInit2_'s entry; the create TAIL is the R3
   site du/want_def_tail_stmtO_r2 (         ,         ; proved by              ,         ), a Section hypothesis under that name
   (the 11-15 WD_TAIL of         D17b/DU/Sp/A_wantdef.v l.206 / WD_TAIL_O of w2 D17b/DP/Sp/A_wantdefO.v l.187).
   Written in plain tactics: the 11-15 UBSan texts (A_wantdef, A_wdtail, H_wantdef) are replay form and were not read beyond
   their statements. Route = the 11-15 plain-tactic proof w2 D17b/DP/Sp/A_wantdefO.v (want_def_siteO) in the r2 form of
                 's plain proof (sites/want_def_site_stmtO_r2_proof.v), in the generic shape of          's DU want_inf proof
   (sites/du/want_inf_site_stmtO_r2_proof.v), with the UBSan machine:
   - machine pieces: du/want_def_site_stmtO_r2_walk (         ,         ) and ...Sites.want_def_site_stmtO_r2_choices (         );
     dsl_hget by the built D17b/DU/Tr2/Sp/H_hget.dsl_hget_spec, the five reads by D17b/DU/Sp/U_u8.dsl_u8_spec, new_stream by the R3
     site du/new_stream_siteA_r2 (         ,         , for any caller sp <= SPF: here sp = SPF - 80);
   - the relation carried across every fragment by D17b/DU/Tr2/Sp/PA_fr_lib.minvc_step (after the create's grant at the grant form
     du/LibRepGrant_r2.librepG, whose two laws are proved below from LR_FRAME / LR_VM, as in          's want_inf proof);
   - the model: ArmD/A26D's runs, D17b/DU/Tr2/Sp/PA_model.u8_sim, the kit's scan vs V's (r2-plain hgetD_mscanW, restated).
   Section hypotheses: the arm_machP law shapes the proof uses (     LR_FRAME, LR_VM, LR_ARENA, LR_KINDS, LR_FA_READY, LR_HP_NZ =
   lr_frame, lr_vm, lr_arena, lr_kinds, lr_fa_ready, lr_hp_nz), MALLOC, TW (new_stream_siteA_r2's premises), and the R3 sites
   want_def_tail_stmtO_r2, new_stream_siteA_r2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hget P_mut_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_sites PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2 new_stream_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2_walk want_def_site_stmtO_r2_choices.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 want_def_tail_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small model facts (     restated under their 11-15 / r2-plain names, as          's want_inf proof) *)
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
Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zalloc_siteA_r2_proof.zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.
Definition pwordW (slot : N) (hs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) hs (0, 0, 0))).
Lemma pws_pwordW : forall c slot, nthN slot (pws c) 0 = pwordW slot (mv_h c).
Proof.
  intros c slot. unfold pws, pwordW. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.

(** the kit's circular scan vs V's (r2-plain want_def proof's Section Scan, restated) *)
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

  (** dsl_hget's model (ArmD.A26D.hgetD) = the scan from V's choice byte *)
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

(** P_mut_lib's scan (slot numbers) vs H_hget's (entries) (         's want_inf proof, restated) *)
Lemma mscan_hget_scan : forall (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)), length hs = 16%nat ->
  match mscan k i start kind hs with
  | Some slot => hget_scan hs (start + i) k kind = Some (nth (Z.to_nat slot) hs hzero) /\ 0 <= slot < 16
                 /\ hkd (nth (Z.to_nat slot) hs hzero) = kind
  | None => hget_scan hs (start + i) k kind = None
  end.
Proof.
  induction k as [|k IH]; intros i start kind hs HL; cbn [mscan hget_scan]; [reflexivity|].
  set (slot := (start + i) mod 16).
  pose proof (Z.mod_pos_bound (start + i) 16 ltac:(lia)) as SR. fold slot in SR.
  rewrite (nth_error_nth' hs (Z.to_nat slot) hzero) by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[k0 p0] n0] eqn:EN.
  unfold hkd at 1. cbn [fst].
  destruct (Z.eqb_spec k0 kind) as [EK|NK].
  - rewrite EN. split; [reflexivity|]. split; [exact SR|]. unfold hkd. cbn. exact EK.
  - specialize (IH (i + 1) start kind hs HL). replace (start + (i + 1)) with (start + i + 1) in IH by lia.
    destruct (mscan k (i + 1) start kind hs); exact IH.
Qed.

(** (definitional check) the model of want_def with its create tail named (r2-plain want_def proof l.170, over the DU tail
    statement's wd_create_kP_r2) *)
Lemma want_def_mO_unfold : want_def_mP_r2 =
  (g <- DslPrimD.dsl_hget DslZlib.Lz K_DEF ;;
   match g with
   | Some (slot, e) => match h_p e with Some (ZO_def z ds) => ret (Some (slot, h_n e, z, ds)) | _ => ret None end
   | None =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then ret None
       else
         lv <- DslPrimD.dsl_choice 11 ;; bs <- DslPrimD.dsl_choice 8 ;; wrap <- DslPrimD.dsl_choice 3 ;;
         let level := -1 + Z.of_N lv in
         let base := 8 + Z.of_N bs in
         let base := if ((base =? 8) && negb (wrap =? 0)%N)%bool then 9 else base in
         let wb := ZArmsGen.wb_of base wrap in
         mlc <- DslPrimD.dsl_choice 9 ;; stc <- DslPrimD.dsl_choice 5 ;;
         wd_create_kP_r2 level wb (1 + Z.of_N mlc) (Z.of_N stc)
   end).
Proof. reflexivity. Qed.

(** the five reads' records and values (r2-plain H_wantdefP's ChoicesP definitions, restated: that module is bound to the plain image) *)
Definition wc_v1 (v : vmc) : vmc := set_pc v (u8_pc v).
Definition wc_v2 (v : vmc) : vmc := set_pc (wc_v1 v) (u8_pc (wc_v1 v)).
Definition wc_v3 (v : vmc) : vmc := set_pc (wc_v2 v) (u8_pc (wc_v2 v)).
Definition wc_v4 (v : vmc) : vmc := set_pc (wc_v3 v) (u8_pc (wc_v3 v)).
Definition wc_v5 (v : vmc) : vmc := set_pc (wc_v4 v) (u8_pc (wc_v4 v)).
Definition wc_b1 (v : vmc) (P : list byte) : Z := u8_val v P.
Definition wc_b2 (v : vmc) (P : list byte) : Z := u8_val (wc_v1 v) P.
Definition wc_b3 (v : vmc) (P : list byte) : Z := u8_val (wc_v2 v) P.
Definition wc_b4 (v : vmc) (P : list byte) : Z := u8_val (wc_v3 v) P.
Definition wc_b5 (v : vmc) (P : list byte) : Z := u8_val (wc_v4 v) P.
Definition wc_level (v : vmc) (P : list byte) : Z := wc_b1 v P mod 11 - 1.
Definition wc_bs (v : vmc) (P : list byte) : Z := wc_b2 v P mod 8.
Definition wc_wrap (v : vmc) (P : list byte) : Z := wc_b3 v P mod 3.
Definition wc_base (v : vmc) (P : list byte) : Z := if ((wc_bs v P =? 0) && negb (wc_wrap v P =? 0))%bool then 9 else 8 + wc_bs v P.
Definition wc_wb (v : vmc) (P : list byte) : Z := wbZ (wc_base v P) (wc_wrap v P).
Definition wc_ml (v : vmc) (P : list byte) : Z := 1 + wc_b4 v P mod 9.
Definition wc_st (v : vmc) (P : list byte) : Z := wc_b5 v P mod 5.

(** the model's windowBits (gs's ZArmsGen.wb_of over the N choices) = the machine's (wbZ over the Z bytes), and its range
    (      named lemmas, out of choices5_simO's Qed) *)
Lemma wb_of_wbZ : forall b2 b3 : Z, 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  ZArmsGen.wb_of (if ((8 + b2 mod 8 =? 8) && negb (Z.to_N b3 mod 3 =? 0)%N)%bool then 9 else 8 + b2 mod 8) (Z.to_N b3 mod 3)%N
  = wbZ (if ((b2 mod 8 =? 0) && negb (b3 mod 3 =? 0))%bool then 9 else 8 + b2 mod 8) (b3 mod 3).
Proof.
  intros b2 b3 B2 B3. pose proof (Z.mod_pos_bound b2 8 eq_refl) as M2. pose proof (Z.mod_pos_bound b3 3 eq_refl) as M3.
  unfold ZArmsGen.wb_of, wbZ.
  replace (Z.to_N b3 mod 3)%N with (Z.to_N (b3 mod 3)) by (rewrite Z2N.inj_mod by (clear - B3; lia); reflexivity).
  destruct (N.eqb_spec (Z.to_N (b3 mod 3)) 0) as [E0|E0]; destruct (Z.eqb_spec (b3 mod 3) 0) as [F0|F0]; try (exfalso; clear - E0 F0 M3; lia);
  destruct (N.eqb_spec (Z.to_N (b3 mod 3)) 1) as [H1|H1]; destruct (Z.eqb_spec (b3 mod 3) 1) as [G1|G1]; try (exfalso; clear - E0 F0 H1 G1 M3; lia);
  destruct (Z.eqb_spec (8 + b2 mod 8) 8) as [E8|E8]; destruct (Z.eqb_spec (b2 mod 8) 0) as [F8|F8]; try (exfalso; clear - E8 F8 M2; lia);
  cbn [andb negb]; clear - M2 M3; lia.
Qed.
Lemma wbZ_range : forall bs w : Z, 0 <= bs < 8 -> 0 <= w < 3 ->
  -16 < wbZ (if ((bs =? 0) && negb (w =? 0))%bool then 9 else 8 + bs) w < 32.
Proof.
  intros bs w M2 M3. unfold wbZ. destruct (Z.eqb_spec w 0); [| destruct (Z.eqb_spec w 1)];
  (destruct ((bs =? 0) && negb _)%bool || destruct ((bs =? 0) && _)%bool); clear - M2 M3; lia.
Qed.

(** the five program choices of the create path (r2-plain want_def proof l.294 choices5_simO, over a free hp) *)
Lemma choices5_simO : forall (hp : option DslZlib.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))))) (wc_v5 c)
  /\ vm_wf (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
  /\ dkeep d (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
  /\ prstep d (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
  /\ -1 + Z.of_N (fst (choiceD 11 d)) = wc_level c P
  /\ ZArmsGen.wb_of (if ((8 + Z.of_N (fst (choiceD 8 (snd (choiceD 11 d)))) =? 8) && negb (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))) =? 0)%N)%bool
                     then 9 else 8 + Z.of_N (fst (choiceD 8 (snd (choiceD 11 d)))))
                    (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))) = wc_wb c P
  /\ 1 + Z.of_N (fst (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))) = wc_ml c P
  /\ Z.of_N (fst (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))))) = wc_st c P
  /\ -1 <= wc_level c P <= 9 /\ -16 < wc_wb c P < 32 /\ 1 <= wc_ml c P <= 9 /\ 0 <= wc_st c P <= 4.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
    unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
  destruct (STEP 11%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
  destruct (STEP 8%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
  destruct (STEP 3%N _ _ R2 W2 E2 eq_refl) as (F3 & R3 & W3 & K3 & S3 & E3).
  destruct (STEP 9%N _ _ R3 W3 E3 eq_refl) as (F4 & R4 & W4 & K4 & S4 & E4).
  destruct (STEP 5%N _ _ R4 W4 E4 eq_refl) as (F5 & R5 & W5 & K5 & S5 & E5).
  rewrite F1, F2, F3, F4, F5.
  pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (wc_v1 c) P) as B2. pose proof (u8_val_range (wc_v2 c) P) as B3.
  pose proof (u8_val_range (wc_v3 c) P) as B4. pose proof (u8_val_range (wc_v4 c) P) as B5.
  unfold wc_level, wc_wb, wc_ml, wc_st, wc_base, wc_bs, wc_wrap, wc_b1, wc_b2, wc_b3, wc_b4, wc_b5, wc_v5, wc_v4, wc_v3, wc_v2, wc_v1 in *.
  split; [exact R5|]. split; [exact W5|].
  split; [eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| eapply dkeep_trans; [exact K4| exact K5]]]]|].
  split; [eapply prstep_transW; [exact S1| eapply prstep_transW; [exact S2| eapply prstep_transW; [exact S3| eapply prstep_transW; [exact S4| exact S5]]]]|].
  rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N].
  set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
  set (b3 := u8_val (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) P) in *.
  set (b4 := u8_val (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))))) P) in *.
  set (c3 := (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))))) in *.
  set (b5 := u8_val (set_pc c3 (u8_pc c3)) P) in *.
  pose proof (Z.mod_pos_bound b1 11 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 8 eq_refl) as M2. pose proof (Z.mod_pos_bound b3 3 eq_refl) as M3.
  pose proof (Z.mod_pos_bound b4 9 eq_refl) as M4. pose proof (Z.mod_pos_bound b5 5 eq_refl) as M5.
  split; [clear - M1; lia|].
  split; [apply wb_of_wbZ; clear - B2 B3; lia|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [clear - M1; lia|].
  split; [apply wbZ_range; clear - M2 M3; lia|].
  split; [clear - M4; lia| clear - M5; lia].
Qed.

(* ===================================================================== *)
(** ** the create path's machine: new_stream granted q .. the five reads .. deflateInit2_'s entry *)
(* ===================================================================== *)
Lemma wdu_create : forall (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo q : Z) (v : vmc) (P : list byte) (m : mem)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  zu64 vA -> zu64 hn -> lo + 96 <= sp -> 96 <= sp -> sp + 8 <= 2^64 -> 1 <= q < 2^64 ->
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P ->
  (forall (m' : mem) (z22 : word),
     munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     VAT psegs m' vA (wc_v5 v) -> u8ro psegs m' (mv_prog v) P -> z22 = Z_to_bv 64 (wc_st v P) ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_WDU_RET_INIT) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                      (Z_to_bv 64 q) (Z_to_bv 64 (wc_level v P)) (Z_to_bv 64 8) (Z_to_bv 64 (wc_wb v P)) (Z_to_bv 64 (wc_ml v P)) z22
                      (Z_to_bv 64 U_ZLIB_VERSION') (Z_to_bv 64 112)
                      (Z_to_bv 64 vA) (Z_to_bv 64 (wc_wb v P)) (Z_to_bv 64 (wc_level v P)) (Z_to_bv 64 (wc_ml v P)) z22
                      x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DEFLATEINIT2') fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_WDU_RET_NS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HvA Hhn LO SP96 SPH QR V PB MI PRE K.
  eapply (wdu_nsok F fc sp vA hn HvA Hhn); [exact QR|].
  (* read 1: level *)
  eapply evt_cut; [eapply (dsl_u8_spec vA v P m F fc); [exact V| exact PB| exact MI| exact PRE]|].
  intros ms1 (a11 & a12 & a13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U_WDU_RET_U8_1) by (unfold U_WDU_RET_U8_1; cbn; lia).
  pose proof (u8_val_range v P) as B1.
  eapply (wdu_c1 F fc sp vA HvA); [exact B1|].
  intros z11 z12 z20 ->.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  (* read 2: bs *)
  eapply evt_cut; [eapply (dsl_u8_spec vA (wc_v1 v) P m1 F fc); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (b11 & b12 & b13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U_WDU_RET_U8_2) by (unfold U_WDU_RET_U8_2; cbn; lia).
  pose proof (u8_val_range (wc_v1 v) P) as B2.
  eapply (wdu_c2 F fc sp vA HvA); [exact B2|].
  intros z19 ->.
  pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
  (* read 3: wrap; base; level - 1; windowBits *)
  eapply evt_cut; [eapply (dsl_u8_spec vA (wc_v2 v) P m2 F fc); [exact V2| exact PB2| exact MI2| exact PRE2]|].
  intros ms3 (c11 & c12 & c13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
  rewrite (ret_pc_even U_WDU_RET_U8_3) by (unfold U_WDU_RET_U8_3; cbn; lia).
  pose proof (u8_val_range (wc_v2 v) P) as B3.
  eapply (wdu_c3 F fc sp vA HvA _ m3 (u8_val (wc_v2 v) P) (u8_val (wc_v1 v) P mod 8) (u8_val v P mod 11));
    [exact B3| apply Z.mod_pos_bound; lia| apply Z.mod_pos_bound; lia| exact MI3|].
  intros w11 w12 w19 w20 -> ->.
  pose proof (u8_pre_next _ _ _ PRE2) as PRE3.
  (* read 4: ml *)
  eapply evt_cut; [eapply (dsl_u8_spec vA (wc_v3 v) P m3 F fc); [exact V3| exact PB3| exact MI3| exact PRE3]|].
  intros ms4 (d11 & d12 & d13 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
  rewrite (ret_pc_even U_WDU_RET_U8_4) by (unfold U_WDU_RET_U8_4; cbn; lia).
  pose proof (u8_val_range (wc_v3 v) P) as B4.
  eapply (wdu_c4 F fc sp vA HvA); [exact B4|].
  intros e11 e12 z21 ->.
  pose proof (u8_pre_next _ _ _ PRE3) as PRE4.
  (* read 5: st; deflateInit2_'s arguments *)
  eapply evt_cut; [eapply (dsl_u8_spec vA (wc_v4 v) P m4 F fc); [exact V4| exact PB4| exact MI4| exact PRE4]|].
  intros ms5 (f11 & f12 & f13 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
  rewrite (ret_pc_even U_WDU_RET_U8_5) by (unfold U_WDU_RET_U8_5; cbn; lia).
  pose proof (u8_val_range (wc_v4 v) P) as B5.
  pose proof (Z.mod_pos_bound (u8_val (wc_v3 v) P) 9 ltac:(lia)) as M4.
  eapply (wdu_c5 F fc sp vA HvA _ m5 (u8_val (wc_v4 v) P) q); [exact B5| clear - M4; lia|].
  intros z22 EZ.
  assert (EML : u8_val (wc_v3 v) P mod 9 + 1 = wc_ml v P) by (unfold wc_ml, wc_b4; apply Z.add_comm).
  rewrite EML.
  eapply K.
  - eapply munch_trans; [exact MU1| eapply munch_trans; [exact MU2| eapply munch_trans; [exact MU3| eapply munch_trans; [exact MU4| exact MU5]]]].
  - eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| eapply wmono_trans; [exact WM3| eapply wmono_trans; [exact WM4| exact WM5]]]].
  - exact MI5.
  - exact V5.
  - exact PB5.
  - exact EZ.
Qed.

(** lib_arena of a longer list keeps the shorter one's blocks (         's want_inf proof, restated) *)
Lemma In_lib_arena_cons : forall (x b : block) LA, In b (lib_arena LA) -> In b (lib_arena (x :: LA)).
Proof.
  intros x b LA H. unfold lib_arena in *. cbn [length].
  destruct (Nat.le_gt_cases 3 (length LA)) as [L|L].
  - replace (S (length LA) - 3)%nat with (S (length LA - 3)) by lia. cbn [firstn]. right. exact H.
  - replace (length LA - 3)%nat with 0%nat in H by lia. cbn in H. contradiction.
Qed.

Section WantDefSiteU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the arm_machP law shapes (   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
     (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
     arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
     d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
     d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
     (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
     /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
     /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  (** the R3 sites: the create tail (11-15 WD_TAIL / WD_TAIL_O) and new_stream *)
  Hypothesis want_def_tail_stmtO_r2 : want_def_tail_stmtO_r2_stmt librep hp.
  Hypothesis new_stream_siteA_r2 : new_stream_siteA_r2_stmt librep hp.

  (** the grant form's two laws minvc_step needs (         's want_inf proof, restated) *)
  Lemma lrG_frame : forall m m' d ps LA LBL, librepG librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepG librep m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL (p & A & n & LA0 & b & ELA & EAR & EH & ET & EB & LR) FR ABO.
    exists p, A, n, LA0, b. split; [exact ELA|]. split; [exact EAR|]. split; [exact EH|]. split; [exact ET|]. split; [exact EB|].
    apply (LR_FRAME m m' b ps LA0 LBL LR).
    - intros a Ha. apply FR. destruct Ha as [Ha|[Ha|Ha]]; [left; exact Ha| right; left| right; right; exact Ha].
      subst LA. destruct Ha as (b0 & Hb0 & Hr). exists b0. split; [apply In_lib_arena_cons; exact Hb0| exact Hr].
    - unfold arena_blocks_of in *. subst LA. rewrite EAR in ABO. apply (f_equal (@tl _)) in ABO. cbn [map tl] in ABO. exact ABO.
  Qed.
  Lemma lrG_vm : forall m d d' ps LA LBL, librepG librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librepG librep m d' ps LA LBL.
  Proof.
    intros m d d' ps LA LBL (p & A & n & LA0 & b & ELA & EAR & EH & ET & EB & LR) E1 E2 E3 E4.
    exists p, A, n, LA0, b. split; [exact ELA|]. split; [rewrite E4; exact EAR|]. split; [rewrite E1; exact EH|].
    split; [rewrite E2; exact ET|]. split; [rewrite E3; exact EB| exact LR].
  Qed.

  Theorem want_def_site_stmtO_r2_proof : want_def_site_stmtO_r2_stmt librep hp.
  Proof.
    unfold want_def_site_stmtO_r2_stmt. intros until fc.
    intros AOK V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE TKR OBR HN FRM0.
    assert (MC0 : MemInvPc librep hp F d st m c).
    { exists LA, LBL, errv.
      split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|]. split; [exact CH|]. split; [exact SCR|].
      split; [exact HP|]. split; [exact LR|]. split; [exact ALLOCINJ|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR|]. split; [exact UP|]. split; [exact UR|].
      split; [exact MEMI|]. split; [exact ST| exact AUX]. }
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_WDHN_OFF_r2, ZD_TICKS_P_r2 in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the model: dsl_hget K_DEF = the kit's scan from the choice byte ---- *)
    rewrite want_def_mO_unfold. change K_DEF with 3.
    eapply (implMD_run_bind (DslPrimD.dsl_hget DslZlib.Lz 3) (hgetD 3)); [intros st0; apply dsl_hget_run|]. cbv beta.
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (U8 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PR1.
    pose proof (u8_val_range c P) as BR.
    rewrite (hgetD_mscanW hp (ac_pay F) (ac_cfg F) d c 3 REL WF). fold P. cbn [fst snd].
    set (d1 := snd (u8D d)) in *.
    assert (DI1 : dinv d1) by (eapply prstep_dinv; [exact PR1| exact PCFE| exact DI]).
    assert (MF1 : mf 0 d d1) by (apply prstep_mf; [exact PR1| exact PCFE]).
    assert (PC1 : d_pc d <= d_pc d1 <= d_fe d /\ d_fe d1 = d_fe d).
    { destruct PR1 as (pc1 & r1 & E1' & B1 & _). rewrite E1', upd_pr_pcW, upd_pr_feW. lia. }
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(-> & _)]; clear - ALO CE AL AAB AB47; lia).
    assert (Hhn : zu64 hn) by exact HNR.
    assert (HvA : zu64 (ac_sp F + 504)) by (unfold zu64; clear - ALO AAB AB47 AL CE; lia).
    assert (LO96 : ac_lo F + 96 <= ac_sp F) by (clear - ALO; lia).
    assert (SPH : ac_sp F + 8 <= 2^64) by (clear - AAB AB47; lia).
    assert (SP96 : 96 <= ac_sp F) by (clear - ALO AL CE; lia).
    assert (WVH : forall a, winVP F a -> hnWinO_r2 F hn a) by (intros a X; left; exact X).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* ==== want_def's prologue at sp = SPF; n = 0; at dsl_hget's entry ==== *)
    apply implM_prefix'.
    eapply (wdu_enter FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO96); [exact ST| exact MEMI|].
    intros m1 MU1 WM1 MI1 ST1 WFR1.
    assert (V1 : VAT psegs m1 (ac_sp F + 504) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (PB1 : u8ro psegs m1 (mv_prog c) P).
    { rewrite E1. unfold u8ro. eapply bytes_at_transport; [exact PAY| exact MU1|]. unfold zlength in *. subst P. rewrite to_bytes_length. cbn. lia. }
    (* want_def's frame: n (dsl_hget's out cell, @0) | the nine saves *)
    unfold wdu_frame in WFR1.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) WFR1) as [N1 WFs1]. cbn [cells_size csize Nat.add] in WFs1. change (Z.of_nat 8) with 8 in WFs1.
    replace (ac_sp F + -80 + 8) with (ac_sp F + -72) in WFs1 by lia.
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv). unfold VSIZE in VBv.
    assert (WIF : forall (m2 : mem) (nv : word),
              munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + -80, ac_sp F + -80 + 8); (ac_sp F + -80 - 32, ac_sp F + -80)] m1 m2 ->
              wmono psegs m1 m2 -> rw_cells psegs m2 (ac_sp F + -80) [C8 nv] ->
              wdu_frame (ac_sp F) m2 nv x23 x22 x21 x20 x19 x18 x9 x8 x1).
    { intros m2 nv MU2 WM2 HN'. unfold wdu_frame. apply (proj2 (rw_cells_app psegs _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [exact HN'|]. replace (ac_sp F + -80 + 8) with (ac_sp F + -72) by lia.
      eapply rw_cells_transport; [exact WFs1| exact MU2| exact WM2| cbn; lia]. }
    (* ==== dsl_hget(V, K_DEF, &n) at sp = SPF - 80 ==== *)
    eapply evt_cut.
    { eapply (dsl_hget_spec (ac_sp F + -80) (ac_sp F + 504) (ac_sp F + -80) (Z_to_bv 64 0) c P 3 (ac_lo F) m1 FR fc);
        [ exact V1| exact PB1| exact MI1| exact PRE| lia| exact N1| clear - A16; Z.div_mod_to_equations; lia
        | left; lia| right; lia| right; rewrite E1, E2; clear - PTOP CE ALO; unfold zlength in *; lia
        | exact ST1| clear - ALO; lia| lia| rewrite E1, E2; clear - PTOP CE; unfold zlength in *; lia ]. }
    intros ms2 (z1 & z11 & z12 & z13 & z14 & z15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & N2).
    rewrite (ret_pc_even U_WDU_RET_HGET) by (unfold U_WDU_RET_HGET; cbn; lia).
    apply evt_done.
    pose proof (WIF m2 _ MU2 WM2 N2) as WIF2.
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (MU02 : munch [(ac_lo F, ac_sp F); (ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn [outside]; clear - ALO; intros; lia. }
    assert (BAND2 : PCONSTS_any F m2).
    { eapply (pconsts_transport F m m2); [exact BAND| exact MU02| exact WM02| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]. }
    assert (HN2 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m2 hn [C8 w0])).
    { destruct HN as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
      eapply rw_cells_transport; [exact HC| exact MU02| exact WM02| cbn; lia]. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    assert (PR02 : presP F (winVP F) m m2).
    { eapply (presP_arm F st LA LBL m m2 _ []); [exact HP| exact AOK| exact MU02| exact WM02| | exact SI].
      apply wpres_cons_stk; [clear; lia| clear; lia|]. apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
    assert (STF2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof WIF2 as X0. unfold wdu_frame in X0.
      pose proof (stk_release psegs m2 (ac_lo F) (ac_sp F + -80) _ ST2 X0 ltac:(clear - ALO; lia)) as X. cbn [cells_size csize Nat.add] in X.
      replace (ac_sp F + -80 + Z.of_nat 80) with (ac_sp F) in X by (clear; lia). exact X. }
    assert (MC2 : MemInvPc librep hp F d1 st m2 (set_pc c (u8_pc c))).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d1 st m m2 _ c (set_pc c (u8_pc c)) AOK MC0 BAND2 MU02 WM02);
        [ unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; clear - ALO; lia
        | exact MI2| exact STF2| exact V2| exact REL1| exact WF1| reflexivity| reflexivity| exact KA| exact KH| exact KT| exact KB
        | exact KP| exact KC| exact KS| exact KN]. }
    pose proof (wf_h_len c WFC) as HLc.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite HLc; reflexivity).
    pose proof (mscan_hget_scan 16 0 (u8_val c P) 3 (mv_h c) HL16) as MSC. rewrite Z.add_0_r in MSC.
    unfold hget_res in N2, WIF2 |- *.
    destruct (mscan 16 0 (u8_val c P) 3 (mv_h c)) as [slotz|] eqn:FD.
    2:{ (* ======== MISS: create ======== *)
      rewrite MSC in N2, WIF2 |- *. cbn [hget_p hget_n] in N2, WIF2 |- *. cbv beta iota.
      assert (FAR2 : rw_cells psegs m2 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
      { destruct MC2 as (LA2 & LBL2 & errv2 & _ & _ & _ & _ & _ & _ & _ & LR2 & _). exact (LR_FA_READY _ _ _ _ _ LR2). }
      (* ==== new_stream(V) from want_def at sp = SPF - 80 ==== *)
      apply implM_prefix'. eapply (wdu_miss FR fc (ac_sp F) (ac_sp F + 504) hn HvA Hhn). apply evt_done.
      apply implMD_bind_cps.
      eapply implMD_mono.
      { eapply (new_stream_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d1 st m2 (set_pc c (u8_pc c)) (ac_sp F + -80) FR fc);
          [ exact AOK| exact MC2| exact DI1| exact FAR2| unfold ZALLOC_STACK, RMALLOC_STACK; clear - ALO; lia| clear; lia
          | clear - A16; Z.div_mod_to_equations; lia| unfold U_WDU_RET_NS; vm_compute; reflexivity| exact FRM0 ]. }
      cbv beta. intros [ok d2] st4 ms4 PO. cbn [fst snd].
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m4 & -> & SOE4 & FRK4 & PR24 & CASE).
      rewrite (ret_pc_even U_WDU_RET_NS) by (unfold U_WDU_RET_NS; cbn; lia).
      assert (WIF4 : wdu_frame (ac_sp F) m4 (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold wdu_frame in WIF2 |- *. apply (FRK4 _ _ WIF2); cbn; unfold P_V_OFF; clear; lia. }
      assert (HN4 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m4 hn [C8 w0])).
      { destruct HN2 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        apply (FRK4 _ _ HC); cbn; unfold P_V_OFF; clear - E; lia. }
      destruct ok.
      2:{ (* ======== new_stream refused: want_def returns NULL ======== *)
        destruct CASE as (Ed2 & Ea0 & MC4). subst d2 a0. cbn [negb]. apply implMD_ret.
        pose proof MC4 as (LA4 & LBL4 & errv4 & V4 & REL4 & WF4 & BAND4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4
                           & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MI4 & STF4 & AUX4).
        assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F + -80)).
        { exact (proj1 (stk_split psegs m4 (ac_lo F) (ac_sp F + -80) (ac_sp F) STF4 ltac:(clear - ALO; lia))). }
        eapply (wdu_nnull FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO96 _ m4); [exact ST4| exact MI4| exact WIF4|].
        intros ST5. unfold wdA_postO_r2. cbn [fst snd].
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m4, (set_pc c (u8_pc c)), 0.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC4|].
        split; [eapply presP_weakenO; [exact WVH| eapply presP_trans; [exact PR02| exact PR24]]|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| clear; lia]|].
        split; [intros HNZ; destruct HN4 as [E|(_ & w & HC)]; [contradiction| exists w; split; [exact HC| exact I]]|].
        reflexivity. }
      (* ======== granted: the fresh 128-byte block (p, A) heads the arena; the stream at A + 16 ======== *)
      destruct CASE as (p & A & Ed2 & Ea0 & RBR & LIVE & MC4 & QC4). subst d2 a0. cbn [negb].
      pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      pose proof (zalloc_siteA_r2_proof.zgrant_fields d1 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      set (dg := zgrant d1 p (16 + 112)) in *.
      set (c4 := zgrow_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
      pose proof MC4 as (LA4 & LBL4 & errv4 & V4 & REL4 & WF4 & BAND4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4
                         & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MI4 & STF4 & AUX4).
      (* ==== the model: the five choices (pure D steps) ==== *)
      eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 3) (choiceD 3)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 9) (choiceD 9)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      pose proof (choices5_simO hp (ac_pay F) (ac_cfg F) dg c4 REL4 WF4) as CS. cbv zeta in CS.
      assert (EPg : to_bytes (d_prog dg) = P) by (subst P; f_equal; rewrite G_pg; exact KP).
      rewrite EPg in CS, PAY4.
      destruct CS as (REL7 & WF7 & K47 & PS47 & EQL & EQW & EQM & EQS & RL & RW & RM & RS).
      rewrite EQL, EQW, EQM, EQS.
      set (d7 := snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 dg)))))))))) in *.
      pose proof K47 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
      assert (E1c4 : mv_prog c4 = ac_pay F) by (subst c4; unfold zgrow_c; vmcbn; exact E1).
      assert (PB4 : u8ro psegs m4 (mv_prog c4) P) by (rewrite E1c4; unfold u8ro; exact PAY4).
      pose proof (u8_pre_ofA hp F dg st4 m4 c4 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & _ & _).
      rewrite EPg in PRE4.
      (* ==== new_stream's return .. the five reads .. deflateInit2_'s arguments ==== *)
      apply implM_prefix'.
      eapply (wdu_create _ FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) (A + 16) c4 P m4);
        [exact HvA| exact Hhn| exact LO96| exact SP96| exact SPH| clear - BA1 BA4 AH; lia| exact V4| exact PB4| exact MI4| exact PRE4|].
      intros m7 z22 MU47 WM47 MI7 V7 PB7 EZ. subst z22. apply evt_done.
      (* ==== the relation for d7 at m7, in the grant form (minvc_step over librepG) ==== *)
      assert (WB7 : wbelow [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] (ac_lo F) (ac_sp F + P_LOCALS_OFF)).
      { unfold wbelow, P_LOCALS_OFF. repeat constructor; cbn; clear - ALO; lia. }
      assert (BAND7 : PCONSTS_any F m7).
      { eapply (pconsts_transport F m4 m7); [exact BAND4| exact MU47| exact WM47| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]. }
      assert (STF7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact STF4| exact MU47| exact WM47| cbn; clear - ALO; lia]).
      assert (MC7 : MemInvPc (librepG librep) hp F d7 st4 m7 (wc_v5 c4)).
      { eapply (minvc_step (librepG librep) hp lrG_frame lrG_vm F dg d7 st4 m4 m7 _ c4 _ AOK MC4 BAND7 MU47 WM47 WB7 MI7 STF7 V7 REL7 WF7);
          [reflexivity| reflexivity| exact JA| exact JH| exact JT| exact JB| exact JP| exact JC| exact JS| exact JN]. }
      (* ==== frame, the hn word, the fresh stream's cells at m7 ==== *)
      assert (WIF7 : wd_frameP_r2 (ac_sp F) m7 (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold wd_frameP_r2. unfold wdu_frame in WIF4. eapply rw_cells_transport; [exact WIF4| exact MU47| exact WM47| cbn; clear - ALO; lia]. }
      assert (HN7 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m7 hn [C8 w0])).
      { destruct HN4 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply rw_cells_transport; [exact HC| exact MU47| exact WM47| cbn; clear - E; lia]. }
      assert (EAR7 : mv_arena (wc_v5 c4) = A) by (subst c4; unfold wc_v5, wc_v4, wc_v3, wc_v2, wc_v1, zgrow_c; vmcbn; reflexivity).
      (* new_stream leaves ZiStmtDU's cells; the tail takes ZdStmtDU's: the same list (the hook constants are both AddrU's) *)
      change ZiStmtDU.fresh_zstream_cells' with ZdStmtDU.fresh_zstream_cells in QC4.
      assert (QS : Z.of_nat (cells_size ZdStmtDU.fresh_zstream_cells) = 112) by (vm_compute; reflexivity).
      assert (QC7 : rw_cells psegs m7 (mv_arena (wc_v5 c4) + 16) ZdStmtDU.fresh_zstream_cells).
      { rewrite EAR7. eapply rw_cells_transport; [exact QC4| exact MU47| exact WM47| rewrite QS; cbn; clear - BA4 CE ALO; lia]. }
      (* ==== D-side facts for d7 ==== *)
      assert (DIg : dinv dg) by (apply zgrant_dinv; [exact DI1| clear; lia| exact LIVE]).
      assert (PCg : d_pc dg <= d_fe dg) by (rewrite G_pc, G_fe; clear - PC1; lia).
      assert (DI7 : dinv d7) by (eapply prstep_dinv; [exact PS47| exact PCg| exact DIg]).
      assert (PC7 : d_pc d7 <= d_fe d7).
      { destruct PS47 as (pc7 & r7 & E7 & B7 & _). rewrite E7, upd_pr_pcW, upd_pr_feW. clear - B7 PCg. lia. }
      assert (MF7 : mf 0 d d7).
      { replace 0 with (0 + (0 + 0)) by reflexivity. eapply mf_trans; [exact MF1| eapply mf_trans; [apply zgrant_mfW; clear - PC1; lia| apply prstep_mf; [exact PS47| exact PCg]| clear; lia| clear; lia]| clear; lia| clear; lia]. }
      assert (TK7 : d_alloc_n d7 + 5 < 2^31) by (rewrite JN, G_an, KN; exact TKR).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite JOB, G_ob, KOB; exact OBR).
      assert (JA' : d_arena d7 = (p, 128) :: d_arena d1) by (rewrite JA, G_ar; reflexivity).
      assert (PR47 : presP F (winVP F) m4 m7).
      { eapply (presP_arm F st4 LA4 LBL4 m4 m7 _ []); [exact HP4| exact AOK| exact MU47| exact WM47| | intros iv []].
        apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
      assert (PR07 : presP F (hnWinO_r2 F hn) m m7).
      { eapply presP_weakenO; [exact WVH|]. eapply presP_trans; [exact PR02| eapply presP_trans; [exact PR24| exact PR47]]. }
      (* ==== the tail ==== *)
      replace (A + 16) with (mv_arena (wc_v5 c4) + 16) by (rewrite EAR7; reflexivity).
      eapply (want_def_tail_stmtO_r2 F d d7 st4 m m7 (wc_v5 c4) (d_arena d1) p hn (wc_level c4 P) (wc_wb c4 P) (wc_ml c4 P) (wc_st c4 P)
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ _ _ _ FR fc);
        first [exact AOK| exact MC7| exact DI7| exact PC7| exact TK7| exact OB7| exact PR07| exact MF7| exact WIF7| exact HN7
              | exact JA'| exact QC7| exact RL| exact RW| exact RM| exact RS| exact FRM0]. }
    (* ======== HIT: a live K_DEF stream in slot [slotz] ======== *)
    destruct MSC as (HG & SLR & HKD).
    set (ev := nth (Z.to_nat slotz) (mv_h c) hzero) in *.
    rewrite HG in N2, WIF2 |- *. cbv beta iota.
    set (slot := Z.to_N slotz) in *.
    assert (SLT : (slot < 16)%N) by (subst slot; lia).
    set (e := nthN slot (d_h d1) h_empty) in *.
    assert (Ee : e = nthN slot (d_h d) h_empty) by (subst e; rewrite KH; reflexivity).
    assert (LDH : length (d_h d) = 16%nat) by exact (vw_h_len _ WF).
    assert (HRe : h_rel hp (nth (N.to_nat slot) (d_h d) h_empty) ev).
    { subst ev slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia. apply hs_rel_nth; [exact HSR| rewrite LDH; lia]. }
    rewrite <- nthN_nth, <- Ee in HRe.
    assert (HK : h_kind e = K_DEF).
    { rewrite Ee, nthN_nth. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
      rewrite <- (hs_rel_kindW hp (d_h d) (mv_h c)) by (try exact HSR; rewrite LDH; lia). exact HKD. }
    assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite LDH. clear - SLT; lia. }
    destruct (LR_KINDS m d (pws c) LA LBL e LR INe) as (KD & _).
    destruct (proj1 KD HK) as (z & ds & EO).
    rewrite EO. cbv beta iota. apply implMD_ret.
    destruct ev as [[ek ep] en] eqn:EEV. cbn [hget_p hget_n] in N2, WIF2 |- *.
    unfold h_rel in HRe. rewrite EO in HRe. cbn [hpp hnn fst snd] in *.
    destruct HRe as (EK & Hp & EPR & EN).
    pose proof (LR_HP_NZ _ _ Hp) as HP0.
    pose proof (wf_h c WFC) as HWF.
    assert (INv : In (ek, ep, en) (mv_h c)) by (rewrite <- EEV; apply nth_In; rewrite HL16; clear - SLR; lia).
    pose proof (proj1 (Forall_forall _ _) HWF _ INv) as HWv. cbn in HWv. destruct HWv as (_ & HPV & HNV). unfold zu64 in HPV, HNV.
    assert (Hp1 : 1 <= ep < 2^64) by (clear - HP0 HPV; lia).
    assert (HE : nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := h_n e |}).
    { fold e. destruct e as [ek' ep' en']; cbn in HK, EO |- *. subst ek' ep'. reflexivity. }
    assert (PWE : nthN slot (pws (set_pc c (u8_pc c))) 0 = ep).
    { rewrite pws_pwordW. unfold pwordW. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
      cbn [mv_h set_pc]. change (nth (Z.to_nat slotz) (mv_h c) (0, 0, 0)) with ev. rewrite EEV. reflexivity. }
    assert (ENe : h_n e = en) by (symmetry; exact EN).
    (* the common close from a final memory m3 reached from m2 through W (the hn store when hn <> 0) *)
    assert (POST : forall (m3 : mem) (W : list (Z * Z)) (a1 a2 a3 a4 a5 a6 a7 : word),
      munch W m2 m3 -> wmono psegs m2 m3 -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) ->
      PCONSTS_any F m3 -> VAT psegs m3 (ac_sp F + 504) (set_pc c (u8_pc c)) -> mem_inv psegs m3 -> stk psegs m3 (ac_lo F) (ac_sp F) ->
      presP F (hnWinO_r2 F hn) m m3 -> (hn <> 0 -> rw_cells psegs m3 hn [C8 (Z_to_bv 64 en)]) ->
      wdA_postO_r2 librep hp F d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Some (slot, h_n e, z, ds), d1) st
        (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 ep) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m3 (seg_rom psegs))).
    { intros m3 W a1 a2 a3 a4 a5 a6 a7 MU' WM' WB BAND3 V3 MI3 STF PR3 HC3. unfold wdA_postO_r2. cbn [fst snd].
      assert (MC3 : MemInvPc librep hp F d1 st m3 (set_pc c (u8_pc c))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F d1 d1 st m2 m3 W _ _ AOK MC2 BAND3 MU' WM' WB MI3 STF V3 REL1 WF1); reflexivity. }
      eexists x5, x6, x7, a1, a2, a3, a4, a5, a6, a7, x28, x29, x30, x31, FR, fc, m3, (set_pc c (u8_pc c)), ep.
      split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC3|]. split; [exact PR3|].
      split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| clear; lia]|].
      split; [intros HNZ; exists (Z_to_bv 64 en); split; [exact (HC3 HNZ)| cbv beta iota; rewrite ENe; reflexivity]|].
      split; [clear - Hp1; lia|]. split; [exact SLT|]. split; [rewrite ENe; exact HNV|]. split; [exact HE| exact PWE]. }
    destruct HN as [HN0 | (HNe & w0 & HC0)].
    + (* hn = NULL: return s *)
      eapply (wdu_hit0 FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO96 _ m2 _ ep); [exact HN0| exact Hp1| exact ST2| exact MI2| exact WIF2|].
      intros ST3. apply (POST m2 [] _ _ _ _ _ _ _ (munch_refl [] m2) (wmono_refl psegs m2)).
      * unfold wbelow. constructor.
      * exact BAND2.
      * exact V2.
      * exact MI2.
      * exact ST3.
      * eapply presP_weakenO; [exact WVH| exact PR02].
      * intros X. exfalso. exact (X HN0).
    + (* hn = &the arm's u64 at SPF + 264: *hn = n; return s *)
      assert (HC2 : rw_cells psegs m2 hn [C8 w0]) by (eapply rw_cells_transport; [exact HC0| exact MU02| exact WM02| cbn; lia]).
      assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2).
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU02| exact WM02|].
        constructor; [left; cbn; clear - CE; lia|]. constructor; [left; cbn; clear - CE ALO; lia| constructor]. }
      eapply (wdu_hitN FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO96 _ m2 _ ep en w0);
        [clear - HNe ALO AL CE; lia| rewrite HNe; clear - A16; Z.div_mod_to_equations; lia| exact Hp1| exact HNV
        | right; clear - HNe; lia| right; clear - HNe; lia| exact ST2| exact MI2| exact WIF2| exact HC2|].
      intros m3 MU3 WM3 MI3 ST3 HC3.
      apply (POST m3 [(hn, hn + 8)] _ _ _ _ _ _ _ MU3 WM3).
      * unfold wbelow, P_LOCALS_OFF. constructor; [cbn; clear - HNe ALO; lia| constructor].
      * eapply (pconsts_transport F m2 m3); [exact BAND2| exact MU3| exact WM3| unfold P_BANDC_OFF; cbn; clear - HNe; lia
                                           | unfold P_BAND_OFF; cbn; clear - HNe; lia| unfold P_BANDB_OFF; cbn; clear - HNe; lia].
      * unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold VSIZE; cbn; clear - HNe; lia].
      * exact MI3.
      * exact ST3.
      * eapply presP_trans; [eapply presP_weakenO; [exact WVH| exact PR02]|].
        eapply (presP_storeO F st (LA ++ LBL) m2 m3 _ hn (hn + 8)); [exact HP2| exact AOK| clear - HNe; lia| exact MU3| exact WM3|].
        intros a Ha. right. split; [clear - HNe ALO AL CE; lia| exact Ha].
      * intros _. exact HC3.
  Qed.
End WantDefSiteU.
