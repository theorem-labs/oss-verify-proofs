(*                       THE PROOF of the DU site                                           (         ,         ;        
                                ; proof owner       ), generic in the representation [librep] / [hp] (           , R3, R7,    ,
      ,    ). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_site_stmtO_r2_proof. r2          UBSAN pin
                       , lps          
   Split (                    ,          's split for want_def): this file is the HEAD, from want_inf's entry to inflateInit2_'s
   entry; the create TAIL is the R3 site du/want_inf_tail_stmtO_r2 (1b6b7a8e, a Section hypothesis under that name, as the 11-15
   WI_TAIL_O of A_wantinfO.v l.125). Written fresh in plain tactics (           , option (b)): the 11-15 UBSan texts are replay
   form and were not read. Route = the 11-15 plain-tactic proof w2 D17b/DP/Sp/A_wantinfO.v (want_inf_siteO) in the r2 form of
                 's plain want_def proof, with the UBSan machine:
   - machine pieces: du/want_inf_site_stmtO_r2_walk (         ,         ); dsl_hget by the built D17b/DU/Tr2/Sp/H_hget.dsl_hget_spec,
     the two reads by the built D17b/DU/Sp/U_u8.dsl_u8_spec, new_stream by the R3 site du/new_stream_siteA_r2 (         ,         ,
     for any caller sp <= SPF: here sp = SPF - 64);
   - the relation carried across every fragment by the built D17b/DU/Tr2/Sp/PA_fr_lib.minvc_step (after the create's grant at
     the grant form du/LibRepGrant_r2.librepG, whose two laws are proved below from LR_FRAME / LR_VM);
   - the model: ArmD/A26D's runs, D17b/DU/Tr2/Sp/PA_model.u8_sim, and the kit's scan vs V's (11-15 hgetD_mscanW, restated).
   Section hypotheses: the arm_machP law shapes the proof uses (     LR_FRAME, LR_VM, LR_ARENA = lr_frame, lr_vm, lr_arena;
   LR_KINDS, LR_FA_READY, LR_HP_NZ = lr_kinds, lr_fa_ready, lr_hp_nz), MALLOC, TW (new_stream_siteA_r2's premises), and the R3
   sites want_inf_tail_stmtO_r2, new_stream_siteA_r2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2 new_stream_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 want_inf_tail_stmtO_r2.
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
(** ** small model facts (     restated under their 11-15 / r2-plain names) *)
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

(** P_mut_lib's scan (slot numbers) vs H_hget's (entries), over V's 16 triples (11-15 D17b/DP/Sp/P_trM27L.v mscan_hget_scan,
    restated over the DU P_mut_lib.mscan and the DU H_hget.hget_scan) *)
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

(** (definitional check) the model of want_inf with its create tail named (11-15 A_wantinfO.v want_inf_mO_unfold, over the
    tail statement's wi_create_kP_r2) *)
Lemma want_inf_mO_unfold : want_inf_mP =
  (g <- DslPrimD.dsl_hget DslZlib.Lz K_INF ;;
   match g with
   | Some (slot, e) => match h_p e with Some (ZO_inf z st) => OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret (Some (slot, h_n e, z, st)) | _ => OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret None end
   | None =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret None
       else
         bs <- DslPrimD.dsl_choice 8 ;; md <- DslPrimD.dsl_choice 5 ;;
         wi_create_kP_r2 (ZArmsGen.iwb_of (8 + Z.of_N bs) md)
   end).
Proof. reflexivity. Qed.

(** want_inf's create-path windowBits from the two choice bytes (11-15 U_tr_W.wi_wb / H_wantinfP.wi_wbP) *)
Definition wi_wb (v : vmc) (P : list byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

(** the two program choices of the create path vs [wi_wb] (11-15 A_wantinfO.v choices2_simO, over a free hp) *)
Lemma choices2_simO : forall (hp : option DslZlib.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (snd (choiceD 5 (snd (choiceD 8 d)))) (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
  /\ vm_wf (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ dkeep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ prstep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ ZArmsGen.iwb_of (8 + Z.of_N (fst (choiceD 8 d))) (fst (choiceD 5 (snd (choiceD 8 d)))) = wi_wb c P
  /\ -15 <= wi_wb c P <= 47.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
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
  - unfold wi_wb. fold b1 b2. f_equal.
    + rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    + rewrite Z2N.inj_mod by lia. reflexivity.
  - unfold wi_wb, ZArmsGen.iwb_of. fold b1 b2.
    repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; lia.
Qed.

(* ===================================================================== *)
(** ** the create path's machine: new_stream granted q .. the two reads .. inflateInit2_'s entry *)
(* ===================================================================== *)
Lemma wiu_create : forall (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo q : Z) (v : vmc) (P : list byte) (m : mem)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  zu64 vA -> zu64 hn -> lo + 80 <= sp -> 96 <= sp -> sp + 8 <= 2^64 -> 1 <= q < 2^64 ->
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P ->
  (forall (m' : mem),
     munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     VAT psegs m' vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegs m' (mv_prog v) P ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_WIU_RET_INIT) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                      (Z_to_bv 64 q) (Z_to_bv 64 (wi_wb v P)) (Z_to_bv 64 U_WIU_VERSION) (Z_to_bv 64 112) x14 x15 x16 x17
                      (Z_to_bv 64 vA) (Z_to_bv 64 (wi_wb v P)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_WIU_INFLATEINIT2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_WIU_RET_NS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HvA Hhn LO SP96 SPH QR V PB MI PRE K.
  eapply (wiu_nsok F fc sp vA hn lo HvA Hhn LO SPH); [exact QR|].
  (* read 1: the base byte *)
  eapply evt_cut; [eapply (dsl_u8_spec vA v P m F fc); [exact V| exact PB| exact MI| exact PRE]|].
  intros ms1 (a11 & a12 & a13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U_WIU_RET_U8_1) by (unfold U_WIU_RET_U8_1; cbn; lia).
  pose proof (u8_val_range v P) as B1.
  eapply (wiu_c1 F fc sp vA HvA (conj SP96 SPH)); [exact B1|].
  intros z19 ->.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  (* read 2: the mode byte *)
  eapply evt_cut; [eapply (dsl_u8_spec vA (set_pc v (u8_pc v)) P m1 F fc); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (b11 & b12 & b13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U_WIU_RET_U8_2) by (unfold U_WIU_RET_U8_2; cbn; lia).
  pose proof (u8_val_range (set_pc v (u8_pc v)) P) as B2.
  eapply (wiu_c2 F fc sp vA HvA (conj SP96 SPH)); [exact B2| apply Z.mod_pos_bound; lia|].
  intros w19 ->.
  eapply K; [eapply munch_trans; [exact MU1| exact MU2]| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact V2| exact PB2].
Qed.

(** lib_arena of a longer list keeps the shorter one's blocks *)
Lemma In_lib_arena_cons : forall (x b : block) LA, In b (lib_arena LA) -> In b (lib_arena (x :: LA)).
Proof.
  intros x b LA H. unfold lib_arena in *. cbn [length].
  destruct (Nat.le_gt_cases 3 (length LA)) as [L|L].
  - replace (S (length LA) - 3)%nat with (S (length LA - 3)) by lia. cbn [firstn]. right. exact H.
  - replace (length LA - 3)%nat with 0%nat in H by lia. cbn in H. contradiction.
Qed.

Section WantInfSiteU.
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
  (** the R3 sites: the create tail (11-15 WI_TAIL_O) and new_stream *)
  Hypothesis want_inf_tail_stmtO_r2 : want_inf_tail_stmtO_r2_stmt librep hp.
  Hypothesis new_stream_siteA_r2 : new_stream_siteA_r2_stmt librep hp.

  (** the grant form's two laws minvc_step needs *)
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

  Theorem want_inf_site_stmtO_r2_proof : want_inf_site_stmtO_r2_stmt librep hp.
  Proof.
    unfold want_inf_site_stmtO_r2_stmt. intros until fc.
    intros AOK V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE TKR OBR HN FRM0.
    assert (MC0 : MemInvPc librep hp F d st m c).
    { exists LA, LBL, errv.
      split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|]. split; [exact CH|]. split; [exact SCR|].
      split; [exact HP|]. split; [exact LR|]. split; [exact ALLOCINJ|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR|]. split; [exact UP|]. split; [exact UR|].
      split; [exact MEMI|]. split; [exact ST| exact AUX]. }
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_WIHN_OFF, ZI_TICKS_P in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the model: dsl_hget K_INF = the kit's scan from the choice byte ---- *)
    rewrite want_inf_mO_unfold. change K_INF with 4.
    eapply (implMD_run_bind (DslPrimD.dsl_hget DslZlib.Lz 4) (hgetD 4)); [intros st0; apply dsl_hget_run|]. cbv beta.
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (U8 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PR1.
    pose proof (u8_val_range c P) as BR.
    rewrite (hgetD_mscanW hp (ac_pay F) (ac_cfg F) d c 4 REL WF). fold P. cbn [fst snd].
    set (d1 := snd (u8D d)) in *.
    assert (DI1 : dinv d1) by (eapply prstep_dinv; [exact PR1| exact PCFE| exact DI]).
    assert (MF1 : mf 0 d d1) by (apply prstep_mf; [exact PR1| exact PCFE]).
    assert (PC1 : d_pc d <= d_pc d1 <= d_fe d /\ d_fe d1 = d_fe d).
    { destruct PR1 as (pc1 & r1 & E1' & B1 & _). rewrite E1', upd_pr_pcW, upd_pr_feW. lia. }
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(-> & _)]; clear - ALO CE AL AAB AB47; lia).
    assert (Hhn : zu64 hn) by exact HNR.
    assert (HvA : zu64 (ac_sp F + 504)) by (unfold zu64; clear - ALO AAB AB47 AL CE; lia).
    assert (LO80 : ac_lo F + 80 <= ac_sp F) by (clear - ALO; lia).
    assert (SPH : ac_sp F + 8 <= 2^64) by (clear - AAB AB47; lia).
    assert (SP96 : 96 <= ac_sp F) by (clear - ALO AL CE; lia).
    assert (WVH : forall a, winVP F a -> hnWinO F hn a) by (intros a X; left; exact X).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* ==== want_inf's prologue at sp = SPF; at dsl_hget's entry ==== *)
    apply implM_prefix'.
    eapply (wiu_enter FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO80 SPH); [exact ST| exact MEMI|].
    intros m1 scr MU1 WM1 MI1 ST1 WFR1.
    assert (V1 : VAT psegs m1 (ac_sp F + 504) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (PB1 : u8ro psegs m1 (mv_prog c) P).
    { rewrite E1. unfold u8ro. eapply bytes_at_transport; [exact PAY| exact MU1|]. unfold zlength in *. subst P. rewrite to_bytes_length. cbn. lia. }
    (* want_inf's frame: scratch | n (dsl_hget's out cell) | the six saves *)
    unfold wiu_frame in WFR1.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) WFR1) as [S1 WFr1]. cbn [cells_size csize Nat.add] in WFr1. change (Z.of_nat 8) with 8 in WFr1.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) WFr1) as [N1 WFs1]. cbn [cells_size csize Nat.add] in WFs1. change (Z.of_nat 8) with 8 in WFs1.
    replace (ac_sp F + -64 + 8) with (ac_sp F + -56) in N1, WFs1 by lia.
    replace (ac_sp F + -56 + 8) with (ac_sp F + -48) in WFs1 by lia.
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv). unfold VSIZE in VBv.
    assert (WIF : forall (m2 : mem) (nv : word),
              munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + -56, ac_sp F + -56 + 8); (ac_sp F + -64 - 32, ac_sp F + -64)] m1 m2 ->
              wmono psegs m1 m2 -> rw_cells psegs m2 (ac_sp F + -56) [C8 nv] ->
              wiu_frame (ac_sp F) m2 scr nv x1 x8 x9 x18 x19 x20).
    { intros m2 nv MU2 WM2 HN'. unfold wiu_frame. apply (proj2 (rw_cells_app psegs _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [eapply rw_cells_transport; [exact S1| exact MU2| exact WM2| cbn; lia]|]. replace (ac_sp F + -64 + 8) with (ac_sp F + -56) by lia.
      apply (proj2 (rw_cells_app psegs _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [exact HN'|]. replace (ac_sp F + -56 + 8) with (ac_sp F + -48) by lia.
      eapply rw_cells_transport; [exact WFs1| exact MU2| exact WM2| cbn; lia]. }
    (* ==== dsl_hget(V, K_INF, &n) at sp = SPF - 64 ==== *)
    eapply evt_cut.
    { eapply (dsl_hget_spec (ac_sp F + -64) (ac_sp F + 504) (ac_sp F + -56) (Z_to_bv 64 0) c P 4 (ac_lo F) m1 FR fc);
        [ exact V1| exact PB1| exact MI1| exact PRE| lia| exact N1| clear - A16; Z.div_mod_to_equations; lia
        | left; lia| right; lia| right; rewrite E1, E2; clear - PTOP CE ALO; unfold zlength in *; lia
        | exact ST1| clear - ALO; lia| lia| rewrite E1, E2; clear - PTOP CE; unfold zlength in *; lia ]. }
    intros ms2 (z1 & z11 & z12 & z13 & z14 & z15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & N2).
    rewrite (ret_pc_even U_WIU_RET_HGET) by (unfold U_WIU_RET_HGET; cbn; lia).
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
    { pose proof WIF2 as X0. unfold wiu_frame in X0.
      pose proof (stk_release psegs m2 (ac_lo F) (ac_sp F + -64) _ ST2 X0 ltac:(clear - ALO; lia)) as X. cbn [cells_size csize Nat.add] in X.
      replace (ac_sp F + -64 + Z.of_nat 64) with (ac_sp F) in X by (clear; lia). exact X. }
    assert (MC2 : MemInvPc librep hp F d1 st m2 (set_pc c (u8_pc c))).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d1 st m m2 _ c (set_pc c (u8_pc c)) AOK MC0 BAND2 MU02 WM02);
        [ unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; clear - ALO; lia
        | exact MI2| exact STF2| exact V2| exact REL1| exact WF1| reflexivity| reflexivity| exact KA| exact KH| exact KT| exact KB
        | exact KP| exact KC| exact KS| exact KN]. }
    pose proof (wf_h_len c WFC) as HLc.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite HLc; reflexivity).
    pose proof (mscan_hget_scan 16 0 (u8_val c P) 4 (mv_h c) HL16) as MSC. rewrite Z.add_0_r in MSC.
    unfold hget_res in N2, WIF2 |- *.
    destruct (mscan 16 0 (u8_val c P) 4 (mv_h c)) as [slotz|] eqn:FD.
    2:{ (* ======== MISS: create ======== *)
      rewrite MSC in N2, WIF2 |- *. cbn [hget_p hget_n] in N2, WIF2 |- *. cbv beta iota.
      assert (FAR2 : rw_cells psegs m2 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
      { destruct MC2 as (LA2 & LBL2 & errv2 & _ & _ & _ & _ & _ & _ & _ & LR2 & _). exact (LR_FA_READY _ _ _ _ _ LR2). }
      (* ==== new_stream(V) from want_inf at sp = SPF - 64 ==== *)
      apply implM_prefix'. eapply (wiu_miss FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO80 SPH). apply evt_done.
      apply implMD_bind_cps.
      eapply implMD_mono.
      { eapply (new_stream_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d1 st m2 (set_pc c (u8_pc c)) (ac_sp F + -64) FR fc);
          [ exact AOK| exact MC2| exact DI1| exact FAR2| unfold ZALLOC_STACK, RMALLOC_STACK; clear - ALO; lia| clear; lia
          | clear - A16; Z.div_mod_to_equations; lia| unfold U_WIU_RET_NS; vm_compute; reflexivity| exact FRM0 ]. }
      cbv beta. intros [ok d2] st4 ms4 PO. cbn [fst snd].
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m4 & -> & SOE4 & FRK4 & PR24 & CASE).
      rewrite (ret_pc_even U_WIU_RET_NS) by (unfold U_WIU_RET_NS; cbn; lia).
      assert (WIF4 : wiu_frame (ac_sp F) m4 scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20).
      { unfold wiu_frame in WIF2 |- *. apply (FRK4 _ _ WIF2); cbn; unfold P_V_OFF; clear; lia. }
      assert (HN4 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m4 hn [C8 w0])).
      { destruct HN2 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        apply (FRK4 _ _ HC); cbn; unfold P_V_OFF; clear - E; lia. }
      destruct ok.
      2:{ (* ======== new_stream refused: want_inf returns NULL ======== *)
        destruct CASE as (Ed2 & Ea0 & MC4). subst d2 a0. cbn [negb]. apply implMD_ret.
        pose proof MC4 as (LA4 & LBL4 & errv4 & V4 & REL4 & WF4 & BAND4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4
                           & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MI4 & STF4 & AUX4).
        assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F + -64)).
        { exact (proj1 (stk_split psegs m4 (ac_lo F) (ac_sp F + -64) (ac_sp F) STF4 ltac:(clear - ALO; lia))). }
        eapply (wiu_nnull FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO80 SPH _ m4); [exact ST4| exact MI4| exact WIF4|].
        intros ST5. unfold wiA_postO. cbn [fst snd].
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
      (* ==== the model: the two choices (pure D steps) ==== *)
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      pose proof (choices2_simO hp (ac_pay F) (ac_cfg F) dg c4 REL4 WF4) as CS. cbv zeta in CS.
      assert (EPg : to_bytes (d_prog dg) = P) by (subst P; f_equal; rewrite G_pg; exact KP).
      rewrite EPg in CS, PAY4.
      destruct CS as (REL7 & WF7 & K47 & PS47 & EQW & RW).
      rewrite EQW.
      set (d7 := snd (choiceD 5 (snd (choiceD 8 dg)))) in *.
      pose proof K47 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
      assert (E1c4 : mv_prog c4 = ac_pay F) by (subst c4; unfold zgrow_c; vmcbn; exact E1).
      assert (PB4 : u8ro psegs m4 (mv_prog c4) P) by (rewrite E1c4; unfold u8ro; exact PAY4).
      pose proof (u8_pre_ofA hp F dg st4 m4 c4 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & _ & _).
      rewrite EPg in PRE4.
      (* ==== new_stream's return .. the two reads .. inflateInit2_'s arguments ==== *)
      apply implM_prefix'.
      eapply (wiu_create _ FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) (A + 16) c4 P m4);
        [exact HvA| exact Hhn| exact LO80| exact SP96| exact SPH| clear - BA1 BA4 AH; lia| exact V4| exact PB4| exact MI4| exact PRE4|].
      intros m7 MU47 WM47 MI7 V7 PB7. apply evt_done.
      (* ==== the relation for d7 at m7, in the grant form (minvc_step over librepG) ==== *)
      assert (WB7 : wbelow [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] (ac_lo F) (ac_sp F + P_LOCALS_OFF)).
      { unfold wbelow, P_LOCALS_OFF. repeat constructor; cbn; clear - ALO; lia. }
      assert (BAND7 : PCONSTS_any F m7).
      { eapply (pconsts_transport F m4 m7); [exact BAND4| exact MU47| exact WM47| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]. }
      assert (STF7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact STF4| exact MU47| exact WM47| cbn; clear - ALO; lia]).
      assert (MC7 : MemInvPc (librepG librep) hp F d7 st4 m7 (set_pc (set_pc c4 (u8_pc c4)) (u8_pc (set_pc c4 (u8_pc c4))))).
      { eapply (minvc_step (librepG librep) hp lrG_frame lrG_vm F dg d7 st4 m4 m7 _ c4 _ AOK MC4 BAND7 MU47 WM47 WB7 MI7 STF7 V7 REL7 WF7);
          [reflexivity| reflexivity| exact JA| exact JH| exact JT| exact JB| exact JP| exact JC| exact JS| exact JN]. }
      (* ==== stack, frame, the hn word, the fresh stream's cells at m7 ==== *)
      assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F + -64)).
      { exact (proj1 (stk_split psegs m7 (ac_lo F) (ac_sp F + -64) (ac_sp F) STF7 ltac:(clear - ALO; lia))). }
      assert (WIF7 : rw_cells psegs m7 (ac_sp F + -64) (wi_frameP_r2 scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20)).
      { unfold wi_frameP_r2. unfold wiu_frame in WIF4. eapply rw_cells_transport; [exact WIF4| exact MU47| exact WM47| cbn; clear - ALO; lia]. }
      assert (HN7 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m7 hn [C8 w0])).
      { destruct HN4 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply rw_cells_transport; [exact HC| exact MU47| exact WM47| cbn; clear - E; lia]. }
      assert (EAR7 : mv_arena (set_pc (set_pc c4 (u8_pc c4)) (u8_pc (set_pc c4 (u8_pc c4)))) = A) by (subst c4; unfold zgrow_c; vmcbn; reflexivity).
      assert (QS : Z.of_nat (cells_size ZiStmtDU.fresh_zstream_cells') = 112) by (vm_compute; reflexivity).
      assert (QC7 : rw_cells psegs m7 (mv_arena (set_pc (set_pc c4 (u8_pc c4)) (u8_pc (set_pc c4 (u8_pc c4)))) + 16) ZiStmtDU.fresh_zstream_cells').
      { rewrite EAR7. eapply rw_cells_transport; [exact QC4| exact MU47| exact WM47| rewrite QS; cbn; clear - BA4 CE ALO; lia]. }
      (* ==== D-side facts for d7 ==== *)
      assert (DIg : dinv dg) by (apply zgrant_dinv; [exact DI1| clear; lia| exact LIVE]).
      assert (PCg : d_pc dg <= d_fe dg) by (rewrite G_pc, G_fe; clear - PC1; lia).
      assert (DI7 : dinv d7) by (eapply prstep_dinv; [exact PS47| exact PCg| exact DIg]).
      assert (PC7 : d_pc d7 <= d_fe d7).
      { destruct PS47 as (pc7 & r7 & E7 & B7 & _). rewrite E7, upd_pr_pcW, upd_pr_feW. clear - B7 PCg. lia. }
      assert (MF7 : mf 0 d d7).
      { replace 0 with (0 + (0 + 0)) by reflexivity. eapply mf_trans; [exact MF1| eapply mf_trans; [apply zgrant_mfW; clear - PC1; lia| apply prstep_mf; [exact PS47| exact PCg]| clear; lia| clear; lia]| clear; lia| clear; lia]. }
      assert (TK7 : d_alloc_n d7 + 1 < 2^31) by (rewrite JN, G_an, KN; exact TKR).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite JOB, G_ob, KOB; exact OBR).
      assert (JA' : d_arena d7 = (p, 128) :: d_arena d1) by (rewrite JA, G_ar; reflexivity).
      assert (PR47 : presP F (winVP F) m4 m7).
      { eapply (presP_arm F st4 LA4 LBL4 m4 m7 _ []); [exact HP4| exact AOK| exact MU47| exact WM47| | intros iv []].
        apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
      assert (PR07 : presP F (hnWinO F hn) m m7).
      { eapply presP_weakenO; [exact WVH|]. eapply presP_trans; [exact PR02| eapply presP_trans; [exact PR24| exact PR47]]. }
      (* ==== the tail ==== *)
      replace (A + 16) with (mv_arena (set_pc (set_pc c4 (u8_pc c4)) (u8_pc (set_pc c4 (u8_pc c4)))) + 16) by (rewrite EAR7; reflexivity).
      eapply (want_inf_tail_stmtO_r2 F d d7 st4 m m7 _ (d_arena d1) p hn scr (wi_wb c4 P)
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ _ _ _ _ _ _ _ FR fc);
        first [exact AOK| exact MC7| exact DI7| exact PC7| exact TK7| exact OB7| exact PR07| exact MF7| exact ST7| exact WIF7| exact HN7
              | exact JA'| exact QC7| exact RW| exact FRM0]. }
    (* ======== HIT: a live K_INF stream in slot [slotz] ======== *)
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
    assert (HK : h_kind e = K_INF).
    { rewrite Ee, nthN_nth. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
      rewrite <- (hs_rel_kindW hp (d_h d) (mv_h c)) by (try exact HSR; rewrite LDH; lia). exact HKD. }
    assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite LDH. clear - SLT; lia. }
    destruct (LR_KINDS m d (pws c) LA LBL e LR INe) as (_ & KI & _).
    destruct (proj1 KI HK) as (z & ist & EO).
    rewrite EO. cbv beta iota. apply implMD_ret.
    destruct ev as [[ek ep] en] eqn:EEV. cbn [hget_p hget_n] in N2, WIF2 |- *.
    unfold h_rel in HRe. rewrite EO in HRe. cbn [hpp hnn fst snd] in *.
    destruct HRe as (EK & Hp & EPR & EN).
    pose proof (LR_HP_NZ _ _ Hp) as HP0.
    pose proof (wf_h c WFC) as HWF.
    assert (INv : In (ek, ep, en) (mv_h c)) by (rewrite <- EEV; apply nth_In; rewrite HL16; clear - SLR; lia).
    pose proof (proj1 (Forall_forall _ _) HWF _ INv) as HWv. cbn in HWv. destruct HWv as (_ & HPV & HNV). unfold zu64 in HPV, HNV.
    assert (Hp1 : 1 <= ep < 2^64) by (clear - HP0 HPV; lia).
    assert (HE : nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := h_n e |}).
    { fold e. destruct e as [ek' ep' en']; cbn in HK, EO |- *. subst ek' ep'. reflexivity. }
    assert (PWE : nthN slot (pws (set_pc c (u8_pc c))) 0 = ep).
    { rewrite pws_pwordW. unfold pwordW. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
      cbn [mv_h set_pc]. change (nth (Z.to_nat slotz) (mv_h c) (0, 0, 0)) with ev. rewrite EEV. reflexivity. }
    assert (ENe : h_n e = en) by (symmetry; exact EN).
    (* the common close from a final memory m3 reached from m2 through W (the hn store when hn <> 0) *)
    assert (POST : forall (m3 : mem) (W : list (Z * Z)) (a1 a2 a3 a4 a5 a6 a7 : word),
      munch W m2 m3 -> wmono psegs m2 m3 -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) ->
      PCONSTS_any F m3 -> VAT psegs m3 (ac_sp F + 504) (set_pc c (u8_pc c)) -> mem_inv psegs m3 -> stk psegs m3 (ac_lo F) (ac_sp F) ->
      presP F (hnWinO F hn) m m3 -> (hn <> 0 -> rw_cells psegs m3 hn [C8 (Z_to_bv 64 en)]) ->
      wiA_postO librep hp F d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Some (slot, h_n e, z, ist), d1) st
        (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 ep) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m3 (seg_rom psegs))).
    { intros m3 W a1 a2 a3 a4 a5 a6 a7 MU' WM' WB BAND3 V3 MI3 STF PR3 HC3. unfold wiA_postO. cbn [fst snd].
      assert (MC3 : MemInvPc librep hp F d1 st m3 (set_pc c (u8_pc c))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F d1 d1 st m2 m3 W _ _ AOK MC2 BAND3 MU' WM' WB MI3 STF V3 REL1 WF1); reflexivity. }
      eexists x5, x6, x7, a1, a2, a3, a4, a5, a6, a7, x28, x29, x30, x31, FR, fc, m3, (set_pc c (u8_pc c)), ep.
      split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC3|]. split; [exact PR3|].
      split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| clear; lia]|].
      split; [intros HNZ; exists (Z_to_bv 64 en); split; [exact (HC3 HNZ)| cbv beta iota; rewrite ENe; reflexivity]|].
      split; [clear - Hp1; lia|]. split; [exact SLT|]. split; [rewrite ENe; exact HNV|]. split; [exact HE| exact PWE]. }
    destruct HN as [HN0 | (HNe & w0 & HC0)].
    + (* hn = NULL: return s *)
      eapply (wiu_hit0 FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO80 SPH _ m2 _ ep); [exact HN0| exact Hp1| exact ST2| exact MI2| exact WIF2|].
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
      eapply (wiu_hitN FR fc (ac_sp F) (ac_sp F + 504) hn (ac_lo F) HvA Hhn LO80 SPH _ m2 _ ep en w0);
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
End WantInfSiteU.
