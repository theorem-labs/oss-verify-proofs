(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres USpVm U_u8 P_aflag PA_fr_lib PA_lib PA_model PA_minv PA_hnO PA_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hget P_mut_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2 new_stream_siteA_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require new_stream_siteA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import tr_hget_SU tr_hget_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_inf_site_stmtO_r2_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_inf_site_stmtOSU want_inf_tail_stmtOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3 : DS, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma zgrant_fieldsW : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. destruct d; cbn. repeat split; reflexivity. Qed.

Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma zgrant_dinvW : forall (d : DS) p t, dinv d -> vm_wf (zgrant d p t) -> 16 <= t <= 16 + 65536 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; [exact W'| | | exact H0| exact HB| exact HI].
  - change (d_live (zgrant d p t)) with (d_live d + t). change (d_arena (zgrant d p t)) with ((p, t) :: d_arena d). rewrite L.
    change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - change (d_arena (zgrant d p t)) with ((p, t) :: d_arena d). constructor; [cbn; lia| exact A].
Qed.

 
Definition pwordW (slot : N) (hs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) hs (0, 0, 0))).
Lemma pws_pwordW : forall c slot, nthN slot (pws c) 0 = pwordW slot (mv_h c).
Proof.
  intros c slot. unfold pws, pwordW. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.

 
Section ScanSU.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Lemma hs_rel_kindSU : forall (dh : list (handle DslZlibS.zobj)) mh i, hs_rel hp dh mh -> (i < length dh)%nat ->
    hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.
  Lemma hscan_mscanSU : forall k i b kind (dh : list (handle DslZlibS.zobj)) mh,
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
    rewrite <- (hs_rel_kindSU dh mh) by (try exact R; rewrite L; pose proof (Z.mod_pos_bound (b + i) 16); lia).
    destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((b + i) mod 16)) mh hzero)) kind) as [E|NE]; [reflexivity|].
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. apply IH; auto. lia.
  Qed.

  Lemma hgetD_mscanSU : forall (PAY CFG : Z) (d : DS) (c : vmc) (kind : Z), vm_rel hp PAY CFG d c -> vm_wf d ->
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
    rewrite (hscan_mscanSU 16 0 (u8_val c (to_bytes (d_prog d))) kind (d_h d) (mv_h c) HSR (vw_h_len _ WF) BR ltac:(lia)).
    destruct (mscan 16 0 (u8_val c (to_bytes (d_prog d))) kind (mv_h c)); reflexivity.
  Qed.
End ScanSU.

 
Lemma mscan_hget_scanSU : forall (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)), length hs = 16%nat ->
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

 
Lemma want_inf_mPSU_unfold : want_inf_mPSU =
  (g <- DslPrimD.dsl_hget DslZlib.Lz K_INF ;;
   match g with
   | Some (slot, e) => match h_p e with
                       | Some (DslZlibS.ZO_inf z st) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (Some (slot, h_n e, z, st))
                       | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret None end
   | None =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret None
       else
         bs <- DslPrimD.dsl_choice 8 ;; md <- DslPrimD.dsl_choice 5 ;;
         wi_create_kSU (ZArmsGen.iwb_of (8 + Z.of_N bs) md)
   end).
Proof. reflexivity. Qed.

 
Definition wi_wbSU (v : vmc) (P : list byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

 
Lemma choices2_simSU : forall (hp : option DslZlibS.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (snd (choiceD 5 (snd (choiceD 8 d)))) (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
  /\ vm_wf (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ dkeep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ prstep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ ZArmsGen.iwb_of (8 + Z.of_N (fst (choiceD 8 d))) (fst (choiceD 5 (snd (choiceD 8 d)))) = wi_wbSU c P
  /\ -15 <= wi_wbSU c P <= 47.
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
  - unfold wi_wbSU. fold b1 b2. f_equal.
    + rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    + rewrite Z2N.inj_mod by lia. reflexivity.
  - unfold wi_wbSU, ZArmsGen.iwb_of. fold b1 b2.
    repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; lia.
Qed.

 
 
 
Lemma wiu_createSU : forall (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo q : Z) (v : vmc) (P : list byte) (m : mem)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  zu64 vA -> zu64 hn -> lo + 80 <= sp -> 96 <= sp -> sp + 8 <= 2^64 -> 1 <= q < 2^64 ->
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) P -> mem_inv psegsUS m -> u8_pre vA v P ->
  (forall (m' : mem),
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     VAT psegsUS m' vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegsUS m' (mv_prog v) P ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 U_WIU_RET_INIT) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                      (Z_to_bv 64 q) (Z_to_bv 64 (wi_wbSU v P)) (Z_to_bv 64 U_WIU_VERSION) (Z_to_bv 64 112) x14 x15 x16 x17
                      (Z_to_bv 64 vA) (Z_to_bv 64 (wi_wbSU v P)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_WIU_INFLATEINIT2) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_WIU_RET_NS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros HvA Hhn LO SP96 SPH QR V PB MI PRE K.
  eapply (wiu_nsok F fc sp vA hn lo HvA Hhn LO SPH); [exact QR|].
  eapply evt_cut; [eapply (dsl_u8_spec vA v P m F fc); [exact V| exact PB| exact MI| exact PRE]|].
  intros ms1 (a11 & a12 & a13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U_WIU_RET_U8_1) by (unfold U_WIU_RET_U8_1; cbn; lia).
  pose proof (u8_val_range v P) as B1.
  eapply (wiu_c1 F fc sp vA HvA (conj SP96 SPH)); [exact B1|].
  intros z19 ->.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  eapply evt_cut; [eapply (dsl_u8_spec vA (set_pc v (u8_pc v)) P m1 F fc); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (b11 & b12 & b13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U_WIU_RET_U8_2) by (unfold U_WIU_RET_U8_2; cbn; lia).
  pose proof (u8_val_range (set_pc v (u8_pc v)) P) as B2.
  eapply (wiu_c2 F fc sp vA HvA (conj SP96 SPH)); [exact B2| apply Z.mod_pos_bound; lia|].
  intros w19 ->.
  eapply K; [eapply munch_trans; [exact MU1| exact MU2]| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact V2| exact PB2].
Qed.

 
Lemma In_lib_arena_consSU : forall (x b : block) LA, In b (lib_arena LA) -> In b (lib_arena (x :: LA)).
Proof.
  intros x b LA H. unfold lib_arena in *. cbn [length].
  destruct (Nat.le_gt_cases 3 (length LA)) as [L|L].
  - replace (S (length LA) - 3)%nat with (S (length LA - 3)) by lia. cbn [firstn]. right. exact H.
  - replace (length LA - 3)%nat with 0%nat in H by lia. cbn in H. contradiction.
Qed.

Section WantInfBSU.
  Context {rc : runConstT}.
   
  Lemma wi_presSU : forall F st LA LBL (m m' : mem) lo hi l h,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch [(lo, hi); (l, h)] m m' -> wmono psegsUS m m' ->
    ac_lo F <= lo -> hi <= ac_sp F - SU_DS_FRAME -> ac_sp F + SU_V_OFF <= l -> h <= ac_sp F + SU_V_OFF + 648 ->
    presSU F (winVSU F) m m'.
  Proof.
    intros F st LA LBL m m' lo hi l h HP AOK MU WM LO HI L1 H1 a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, SU_V_OFF, SU_DS_FRAME in *.
    cbn [outside].
    destruct HC as [[H1' H2]|[HC|[HC NU]]].
    - split; [lia| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
End WantInfBSU.

Section WantInfSiteProofU.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
   
  Hypothesis LRF : LR_FRAME_lawSU librep.
  Hypothesis LRV : LR_VM_lawSU librep.
  Hypothesis LRK : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis NS : new_stream_siteA_r2_body librep hp.
   
  Hypothesis WI_TAIL : want_inf_tail_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.

   
  Lemma lrG_frameSU : forall m m' d ps LA LBL, librepG librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepG librep m' d ps LA LBL.
  Proof using LRF.
    intros m m' d ps LA LBL (p & A & n & LA0 & b & ELA & EAR & EH & ET & EB & LR) FR ABO.
    exists p, A, n, LA0, b. split; [exact ELA|]. split; [exact EAR|]. split; [exact EH|]. split; [exact ET|]. split; [exact EB|].
    apply (LRF m m' b ps LA0 LBL LR).
    - intros a Ha. apply FR. destruct Ha as [Ha|[Ha|Ha]]; [left; exact Ha| right; left| right; right; exact Ha].
      subst LA. destruct Ha as (b0 & Hb0 & Hr). exists b0. split; [apply In_lib_arena_consSU; exact Hb0| exact Hr].
    - unfold arena_blocks_of in *. subst LA. rewrite EAR in ABO. apply (f_equal (@tl _)) in ABO. cbn [map tl] in ABO. exact ABO.
  Qed.
  Lemma lrG_vmSU : forall m d d' ps LA LBL, librepG librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librepG librep m d' ps LA LBL.
  Proof using.
    intros m d d' ps LA LBL (p & A & n & LA0 & b & ELA & EAR & EH & ET & EB & LR) E1 E2 E3 E4.
    exists p, A, n, LA0, b. split; [exact ELA|]. split; [rewrite E4; exact EAR|]. split; [rewrite E1; exact EH|].
    split; [rewrite E2; exact ET|]. split; [rewrite E3; exact EB| exact LR].
  Qed.

  Theorem want_inf_site_stmtOSU_proof_body : want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Proof using LRF LRV LRK NS WI_TAIL.
    intros KILL HPUT HPNZ FAR F sp frame d st m c hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC FRM FSZ SP16 SPV3 SPLO DI PCFE TKR OBR HN FRM0 HLOC HTK.
    pose proof SPLO as SPLO0.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                    & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (UPS : forall (x : DS) pq rq, d_steps (upd_pr x pq rq) = d_steps x) by (intros x pq rq; destruct x; reflexivity).
     
    unfold WI_DEPTH_SU, WI_FRAME_SU in SPLO.
    assert (MX1 : 16384 <= Z.max 16384 (Z.max (HPUT_DEPTH_SU GZCLOSE_STACK_SU) (Z.max SU_VNOTE_DEPTH (16 + ZALLOC_STACK)))).
    { apply Z.max_le_iff. left. lia. }
    assert (MX2 : 16 + ZALLOC_STACK <= Z.max 16384 (Z.max (HPUT_DEPTH_SU GZCLOSE_STACK_SU) (Z.max SU_VNOTE_DEPTH (16 + ZALLOC_STACK)))).
    { apply Z.max_le_iff. right. apply Z.max_le_iff. right. apply Z.max_le_iff. right. lia. }
    assert (RZ : ac_lo F + 16 + ZALLOC_STACK <= sp + -64) by lia.
    assert (LOB : ac_lo F + 64 + 16384 <= sp) by lia.
    assert (LO80 : ac_lo F + 80 <= sp) by lia.
    clear MX1 MX2.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    set (P := to_bytes (d_prog d)) in *.
     
    rewrite want_inf_mPSU_unfold. change K_INF with 4.
    eapply (implMD_run_bind (DslPrimD.dsl_hget DslZlib.Lz 4) (hgetD 4)); [intros st0; apply dsl_hget_run|]. cbv beta.
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (U8 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PR1.
    pose proof (u8_val_range c P) as BR.
    rewrite (hgetD_mscanSU hp (ac_pay F) (ac_cfg F) d c 4 REL WF). fold P. cbn [fst snd].
    set (d1 := snd (u8D d)) in *.
    set (c1 := set_pc c (u8_pc c)) in *.
    assert (DI1 : dinv d1) by (eapply prstep_dinv; [exact PR1| exact PCFE| exact DI]).
    assert (MF1 : mf 0 d d1) by (apply prstep_mf; [exact PR1| exact PCFE]).
    assert (PC1 : d_pc d <= d_pc d1 <= Z.max (d_pc d) (d_fe d) /\ d_fe d1 = d_fe d).
    { destruct PR1 as (pc1 & r1 & E1' & B1 & _). rewrite E1'. unfold upd_pr. destruct d; cbn in *. lia. }
    assert (PCFE1 : d_pc d1 <= d_fe d1) by (clear - PC1 PCFE; lia).
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(H1 & H2 & _)]; [lia| clear - H1 H2 ALO AAB AB47 AL CE; lia]).
    assert (Hhn : zu64 hn) by (unfold zu64; clear - HNR; lia).
    assert (HvA : zu64 (ac_sp F + 432)) by (unfold zu64; clear - ALO AAB AB47 AL CE; lia).
    assert (SPH : sp + 8 <= 2^64) by (clear - SPV3 AAB AB47; lia).
    assert (SP96 : 96 <= sp) by (clear - LOB AL CE; lia).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (KST : d_steps d1 = d_steps d) by (destruct PR1 as (pc1 & r1 & E1' & _); rewrite E1', UPS; reflexivity).
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
     
    assert (HNB : hn <> 0 -> sp + Z.of_nat (cells_size frame) <= hn /\ hn + 8 <= ac_sp F /\ hn mod 8 = 0 /\ ac_sp F - 352 <= hn).
    { intros NZ. destruct HN as [E|(H1 & H2 & H3 & H4 & _)]; [contradiction| lia]. }
    assert (HC0 : hn <> 0 -> exists w0, rw_cells psegsUS m hn [C8 w0]).
    { intros NZ. destruct HN as [E|(_ & _ & _ & _ & HC)]; [contradiction| exact HC]. }
     
    apply implM_prefix'.
    eapply (wiu_enter FR fc sp (ac_sp F + 432) hn (ac_lo F) HvA Hhn LO80 SPH); [exact STlo| exact MEMI|].
    intros m1 scr MU1 WM1 MI1 ST1 WFR1.
    assert (V1 : VAT psegsUS m1 (ac_sp F + 432) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (PB1 : u8ro psegsUS m1 (mv_prog c) P).
    { rewrite E1. unfold u8ro. eapply bytes_at_transport; [exact PAY| exact MU1|]. subst P. rewrite to_bytes_length. unfold zlength in *. cbn. lia. }
    unfold wiu_frame in WFR1.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) WFR1) as [S1 WFr1]. cbn [cells_size csize Nat.add] in WFr1. change (Z.of_nat 8) with 8 in WFr1.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) WFr1) as [N1 WFs1]. cbn [cells_size csize Nat.add] in WFs1. change (Z.of_nat 8) with 8 in WFs1.
    replace (sp + -64 + 8) with (sp + -56) in N1, WFs1 by lia.
    replace (sp + -56 + 8) with (sp + -48) in WFs1 by lia.
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv). unfold VSIZE in VBv.
    assert (WIF : forall (m2 : mem) (nv : word),
              munch [(ac_sp F + 432 + 16, ac_sp F + 432 + 24); (sp + -56, sp + -56 + 8); (sp + -64 - 32, sp + -64)] m1 m2 ->
              wmono psegsUS m1 m2 -> rw_cells psegsUS m2 (sp + -56) [C8 nv] ->
              wiu_frame sp m2 scr nv x1 x8 x9 x18 x19 x20).
    { intros m2 nv MU2 WM2 HN'. unfold wiu_frame. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [eapply rw_cells_transport; [exact S1| exact MU2| exact WM2| cbn; lia]|]. replace (sp + -64 + 8) with (sp + -56) by lia.
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [exact HN'|]. replace (sp + -56 + 8) with (sp + -48) by lia.
      eapply rw_cells_transport; [exact WFs1| exact MU2| exact WM2| cbn; lia]. }
     
    eapply evt_cut.
    { eapply (tr_hget_SU_proof (sp + -64) (ac_sp F + 432) (sp + -56) (Z_to_bv 64 0) c P 4 (ac_lo F) m1 FR fc);
        [ exact V1| exact PB1| exact MI1| exact PRE| lia| exact N1| lia| clear - SP16; Z.div_mod_to_equations; lia
        | left; lia| right; lia| right; rewrite E1, E2; clear - PTOP CE LO80; unfold zlength in *; lia
        | exact ST1| lia| lia| rewrite E1, E2; clear - PTOP CE LO80; unfold zlength in *; lia ]. }
    intros ms2 (z1 & z11 & z12 & z13 & z14 & z15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & N2).
    rewrite (ret_pc_even U_WIU_RET_HGET) by (unfold U_WIU_RET_HGET; cbn; lia).
    apply evt_done.
    change (set_pc c (u8_pc c)) with c1 in V2.
    pose proof (WIF m2 _ MU2 WM2 N2) as WIF2.
    assert (WM02 : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (MU02 : munch [(ac_lo F, sp); (ac_sp F + 432 + 16, ac_sp F + 432 + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        clear - LOB; unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WB02 : wbelow [(ac_lo F, sp); (ac_sp F + 432 + 16, ac_sp F + 432 + 24)] (ac_lo F) (ac_sp F + 432 + 648)).
    { unfold wbelow. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor]. }
    assert (SH2 : stk psegsUS m2 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU02| exact WM02| cbn; lia]).
    assert (FRM2 : rw_cells psegsUS m2 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02| cbn; lia]).
    assert (HC2 : hn <> 0 -> exists w0, rw_cells psegsUS m2 hn [C8 w0]).
    { intros NZ. destruct (HC0 NZ) as (w0 & HC). destruct (HNB NZ) as (B1 & B2 & B3 & B4). exists w0.
      eapply rw_cells_transport; [exact HC| exact MU02| exact WM02| cbn; lia]. }
    assert (PR02 : presSU F (winVSU F) m m2).
    { eapply (wi_presSU F st LA LBL m m2 (ac_lo F) sp (ac_sp F + 432 + 16) (ac_sp F + 432 + 24)); [exact HP| exact AOK| exact MU02| exact WM02| ..].
      all: unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    pose proof (wf_h_len c WFC) as HLc.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite HLc; reflexivity).
    pose proof (mscan_hget_scanSU 16 0 (u8_val c P) 4 (mv_h c) HL16) as MSC. rewrite Z.add_0_r in MSC.
    unfold hget_res in N2, WIF2 |- *.
    destruct (mscan 16 0 (u8_val c P) 4 (mv_h c)) as [slotz|] eqn:FD.
    2:{  
      rewrite MSC in N2, WIF2 |- *. cbn [hget_p hget_n] in N2, WIF2 |- *. cbv beta iota.
      assert (STF2 : stk psegsUS m2 (ac_lo F) (ac_sp F)).
      { pose proof WIF2 as X0. unfold wiu_frame in X0.
        pose proof (stk_release psegsUS m2 (ac_lo F) (sp + -64) _ ST2 X0 ltac:(lia)) as X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
        exact (stk_merge _ _ _ _ _ X SH2 ltac:(lia)). }
      assert (SO2 : stdout_file m2 (ps_so st)) by (eapply stdout_file_frame; [exact SO| exact MU02| exact WM02| exact WB02| clear - CE ALO AL AH AAB AB47; lia]).
      assert (SCR2 : scratch_ok m2 d1 LA).
      { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU02| exact WM02| eapply wbelow_scratchW; [exact WB02| exact CE]].
        intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      assert (MC2 : MemInvSUc librep hp F d1 st m2 c1).
      { exact (minvc_close_arm librep hp LRF LRV F d d1 st st m m2 _ [] c c1 LA LBL V REL WF CH HP CBK LR AEF PAY CFG IB1 IB2 IB3 ERR UP UR
                 SYS SB AUX G23 AOK MU02 WM02 (warm_of_wbelow _ _ _ _ WB02) SI MI2 STF2 SO2 eq_refl SCR2 V2 REL1 WF1 eq_refl eq_refl KA KH KT KB KP KC KS KN KST). }
      assert (FAR2 : rw_cells psegsUS m2 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
      { destruct MC2 as (LA2 & LBL2 & _ & _ & _ & _ & _ & _ & _ & LR2 & _). exact (FAR _ _ _ _ _ LR2). }
       
      apply implM_prefix'. eapply (wiu_miss FR fc sp (ac_sp F + 432) hn (ac_lo F) HvA Hhn LO80 SPH). apply evt_done.
      apply implMD_bind_cps.
      eapply implMD_mono.
      { eapply (NS F d1 st m2 c1 (sp + -64) FR fc);
          [ exact AOK| exact MC2| exact DI1| exact FAR2| lia| unfold SU_DS_FRAME; lia
          | clear - SP16; Z.div_mod_to_equations; lia| unfold U_WIU_RET_NS; vm_compute; reflexivity| exact FRM0 ]. }
      cbv beta. intros [ok d2] st4 ms4 PO. cbn [fst snd].
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m4 & -> & SOE4 & FRK4 & PR24 & CASE).
      rewrite (ret_pc_even U_WIU_RET_NS) by (unfold U_WIU_RET_NS; cbn; lia).
      assert (WIF4 : wiu_frame sp m4 scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20).
      { unfold wiu_frame in WIF2 |- *. apply (FRK4 _ _ WIF2); cbn; unfold SU_V_OFF; lia. }
      assert (FRM4 : rw_cells psegsUS m4 sp frame) by (apply (FRK4 _ _ FRM2); unfold SU_V_OFF; lia).
      assert (HC4 : hn <> 0 -> exists w0, rw_cells psegsUS m4 hn [C8 w0]).
      { intros NZ. destruct (HC2 NZ) as (w0 & HC). destruct (HNB NZ) as (B1 & B2 & B3 & B4). exists w0.
        apply (FRK4 _ _ HC); unfold SU_V_OFF; cbn; lia. }
      destruct ok.
      2:{  
        destruct CASE as (Ed2 & Ea0 & MC4). subst d2 a0. cbn [negb]. apply implMD_ret.
        pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & CB4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                           & ERR4 & UP4 & UR4 & SYS4 & SB4 & MI4 & STF4 & AUX4 & G234).
        destruct (stk_split _ _ _ (sp + -64) _ STF4 ltac:(lia)) as [ST4 _].
        eapply (wiu_nnull FR fc sp (ac_sp F + 432) hn (ac_lo F) HvA Hhn LO80 SPH _ m4); [exact ST4| exact MI4| exact WIF4|].
        intros ST5. unfold wiA_postOSU. cbv beta iota.
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m4, c1, 0.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC4|]. split; [exact FRM4|].
        split; [eapply presSU_weakenO; [| eapply presSU_trans; [exact PR02| exact PR24]]; intros a X; unfold hnWinOSU_i; left; exact X|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| unfold GZCLOSE_TICKS_S; lia]|].
        split; [intros NZ; destruct (HC4 NZ) as (w & HC); exists w; split; [exact HC| exact I]|].
        reflexivity. }
       
      destruct CASE as (p & A & Ed2 & Ea0 & RBR & LIVE & MC4 & QC4). subst d2 a0. cbn [negb].
      pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      pose proof (zgrant_fieldsW d1 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      set (dg := zgrant d1 p (16 + 112)) in *.
      set (c4 := zgrow_c c1 A (16 + 112)) in *.
      pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & CB4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                         & ERR4 & UP4 & UR4 & SYS4 & SB4 & MI4 & STF4 & AUX4 & G234).
       
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      pose proof (choices2_simSU hp (ac_pay F) (ac_cfg F) dg c4 REL4 WF4) as CS. cbv zeta in CS.
      assert (EPg : to_bytes (d_prog dg) = P) by (unfold P; rewrite G_pg, KP; reflexivity).
      pose proof PAY4 as PAY4g. rewrite EPg in CS, PAY4.
      destruct CS as (REL7 & WF7 & K47 & PS47 & EQW & RW).
      rewrite EQW.
      set (d7 := snd (choiceD 5 (snd (choiceD 8 dg)))) in *.
      set (c7 := set_pc (set_pc c4 (u8_pc c4)) (u8_pc (set_pc c4 (u8_pc c4)))) in *.
      assert (JST : d_steps d7 = d_steps dg) by (destruct PS47 as (pc7 & r7 & E7 & _); rewrite E7, UPS; reflexivity).
      pose proof K47 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
      assert (E1c4 : mv_prog c4 = ac_pay F) by (unfold c4, c1, zgrow_c; cbn; exact E1).
      assert (PB4 : u8ro psegsUS m4 (mv_prog c4) P) by (rewrite E1c4; unfold u8ro; exact PAY4).
      pose proof (u8_pre_ofA hp F dg st4 m4 c4 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & _ & _).
      rewrite EPg in PRE4.
       
      apply implM_prefix'.
      eapply (wiu_createSU _ FR fc sp (ac_sp F + 432) hn (ac_lo F) (A + 16) c4 P m4);
        [exact HvA| exact Hhn| exact LO80| exact SP96| exact SPH| clear - BA1 BA4 AH; lia| exact V4| exact PB4| exact MI4| exact PRE4|].
      intros m7 MU47 WM47 MI7 V7 PB7. apply evt_done.
       
      assert (WB47 : wbelow [(ac_sp F + 432 + 16, ac_sp F + 432 + 24)] (ac_lo F) (ac_sp F + 432 + 648)).
      { unfold wbelow. constructor; [cbn; lia| constructor]. }
      assert (STF7 : stk psegsUS m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact STF4| exact MU47| exact WM47| cbn; lia]).
      assert (SO7 : stdout_file m7 (ps_so st4)) by (eapply stdout_file_frame; [exact SO4| exact MU47| exact WM47| exact WB47| clear - CE ALO AL AH AAB AB47; lia]).
      assert (SCR7 : scratch_ok m7 d7 LA4).
      { eapply (scratch_ok_frame st4 (ac_lb F ++ LA4 ++ LBL4)); [exact SCR4| exact JT| exact HP4| | exact MU47| exact WM47| eapply wbelow_scratchW; [exact WB47| exact CE]].
        intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      assert (SI4 : scr_ivs LA4 []) by (intros iv []).
      assert (MC7 : MemInvSUc (librepG librep) hp F d7 st4 m7 c7).
      { exact (minvc_close_arm (librepG librep) hp lrG_frameSU lrG_vmSU F dg d7 st4 st4 m4 m7 _ [] c4 c7 LA4 LBL4 V4 REL4 WF4 CH4 HP4 CB4 LR4 AEF4
                 PAY4g CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 AUX4 G234 AOK MU47 WM47 (warm_of_wbelow _ _ _ _ WB47) SI4 MI7 STF7 SO7 eq_refl SCR7
                 V7 REL7 WF7 eq_refl eq_refl JA JH JT JB JP JC JS JN JST). }
       
      destruct (stk_split _ _ _ (sp + -64) _ STF7 ltac:(lia)) as [ST7 _].
      assert (WIF7 : rw_cells psegsUS m7 (sp + -64) (wi_frameSU scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20)).
      { unfold wi_frameSU. unfold wiu_frame in WIF4. eapply rw_cells_transport; [exact WIF4| exact MU47| exact WM47| cbn; lia]. }
      assert (FRM7 : rw_cells psegsUS m7 sp frame) by (eapply rw_cells_transport; [exact FRM4| exact MU47| exact WM47| cbn; lia]).
      assert (HN7 : hn = 0 \/ (ac_sp F - 352 <= hn /\ hn + 8 <= ac_sp F - 352 + 248
                  /\ sp + Z.of_nat (cells_size frame) <= hn /\ hn mod 8 = 0 /\ exists w0, rw_cells psegsUS m7 hn [C8 w0])).
      { destruct HN as [E|(H1 & H2 & H3 & H4 & _)]; [left; exact E| right].
        split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
        assert (NZ : hn <> 0) by (clear - H1 ALO CE AL; lia).
        destruct (HC4 NZ) as (w0 & HC). exists w0. eapply rw_cells_transport; [exact HC| exact MU47| exact WM47| cbn; lia]. }
      assert (EAR7 : mv_arena c7 = A) by (unfold c7, c4, zgrow_c; cbn; reflexivity).
      assert (QS : Z.of_nat (cells_size ZiStmtDU.fresh_zstream_cells') = 112) by (vm_compute; reflexivity).
      assert (QC7 : rw_cells psegsUS m7 (mv_arena c7 + 16) ZiStmtDU.fresh_zstream_cells').
      { rewrite EAR7. eapply rw_cells_transport; [exact QC4| exact MU47| exact WM47| rewrite QS; cbn; clear - BA4 CE ALO AL; lia]. }
       
      assert (DIg : dinv dg) by (apply zgrant_dinvW; [exact DI1| exact WF4| lia]).
      assert (PCg : d_pc dg <= d_fe dg) by (rewrite G_pc, G_fe; exact PCFE1).
      assert (DI7 : dinv d7) by (eapply prstep_dinv; [exact PS47| exact PCg| exact DIg]).
      assert (PC7 : d_pc d7 <= d_fe d7).
      { destruct PS47 as (pc7 & r7 & E7 & B7 & _). rewrite E7, upd_pr_pcW, upd_pr_feW. clear - B7 PCg. lia. }
      assert (MF7 : mf 0 d d7).
      { replace 0 with (0 + (0 + 0)) by reflexivity.
        eapply mf_trans; [exact MF1| eapply mf_trans; [apply zgrant_mfW; exact PCFE1| apply prstep_mf; [exact PS47| exact PCg]| lia| lia]| lia| lia]. }
      assert (TK7 : d_alloc_n d7 + ZI_TICKS_SU < 2^31) by (rewrite JN, G_an, KN; exact TKR).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite JOB, G_ob, KOB; exact OBR).
      assert (JA' : d_arena d7 = (p, 128) :: d_arena d1) by (rewrite JA, G_ar; reflexivity).
      assert (PR47 : presSU F (winVSU F) m4 m7).
      { eapply (wi_presSU F st4 LA4 LBL4 m4 m7 (ac_lo F) (ac_lo F) (ac_sp F + 432 + 16) (ac_sp F + 432 + 24));
          [exact HP4| exact AOK| eapply munch_weaken; [| exact MU47]; unfold sub_fp; cbn [outside]; intros; lia| exact WM47| ..].
        all: unfold SU_V_OFF, SU_DS_FRAME in *; clear - ALO CE AL; lia. }
      assert (PR07 : presSU F (hnWinOSU_i F hn) m m7).
      { eapply presSU_weakenO; [| eapply presSU_trans; [eapply presSU_trans; [exact PR02| exact PR24]| exact PR47]]. intros a X; unfold hnWinOSU_i; left; exact X. }
      pose proof (LocalePresSU.LOCALE_OK_presSU F (hnWinOSU_i F hn) m m7 PR07 HLOC) as HLOC7.
      assert (HTK7 : d_alloc_n d7 + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31) by (rewrite JN, G_an, KN; exact HTK).
       
      replace (A + 16) with (mv_arena c7 + 16) by (rewrite EAR7; reflexivity).
      eapply (WI_TAIL LRF LRV LRK KILL HPUT F sp frame d d7 st4 m m7 c7 (d_arena d1) p hn scr (wi_wbSU c4 P)
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ _ _ _ _ _ _ _ FR fc);
        first [exact AOK| exact MC7| exact DI7| exact PC7| exact TK7| exact OB7| exact PR07| exact MF7| exact FRM7| exact FSZ| exact SP16
              | exact SPV3| exact SPLO0| exact ST7| exact WIF7| exact HN7| exact JA'| exact QC7| exact RW| exact FRM0
              | exact HLOC7| exact HTK7| idtac].
      all: fail "tail side". }
     
    destruct MSC as (HG & SLR & HKD).
    set (ev := nth (Z.to_nat slotz) (mv_h c) hzero) in *.
    rewrite HG in N2, WIF2 |- *. cbv beta iota.
    set (slot := Z.to_N slotz) in *.
    assert (SLT : (slot < 16)%N) by (unfold slot; clear - SLR; lia).
    set (e := nthN slot (d_h d1) h_empty) in *.
    assert (Ee : e = nthN slot (d_h d) h_empty) by (unfold e; rewrite KH; reflexivity).
    assert (LDH : length (d_h d) = 16%nat) by exact (vw_h_len _ WF).
    assert (HRe : h_rel hp (nth (N.to_nat slot) (d_h d) h_empty) ev).
    { unfold ev, slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by (clear - SLR; lia).
      apply hs_rel_nth; [exact HSR| rewrite LDH; clear - SLR; lia]. }
    rewrite <- nthN_nth, <- Ee in HRe.
    assert (HK : h_kind e = K_INF).
    { rewrite Ee, nthN_nth. unfold slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by (clear - SLR; lia).
      rewrite <- (hs_rel_kindSU hp (d_h d) (mv_h c)) by (try exact HSR; rewrite LDH; clear - SLR; lia). exact HKD. }
    assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite LDH. unfold slot in SLT. clear - SLT. lia. }
    destruct (LRK m d (pws c) LA LBL LR) as (KINDS & _ & _).
    destruct (KINDS e INe) as (_ & KI & _).
    destruct (proj1 KI HK) as (z & ist & EO).
    rewrite EO. cbv beta iota. apply implMD_ret.
    destruct ev as [[ek ep] en] eqn:EEV. cbn [hget_p hget_n] in N2, WIF2 |- *.
    unfold h_rel in HRe. rewrite EO in HRe. cbn [hpp hnn fst snd] in *.
    destruct HRe as (EK & Hp & EPR & EN).
    assert (Hp1 : 1 <= ep < 2^64).
    { pose proof (HPNZ _ _ Hp) as HP0. pose proof (wf_h c WFC) as HWF.
      assert (INv : In (ek, ep, en) (mv_h c)) by (rewrite <- EEV; apply nth_In; rewrite HL16; clear - SLR; lia).
      pose proof (proj1 (Forall_forall _ _) HWF _ INv) as HWv. cbn in HWv. destruct HWv as (_ & HPV & _). unfold zu64 in HPV. lia. }
    assert (HNV : 0 <= en < 2^64).
    { pose proof (wf_h c WFC) as HWF.
      assert (INv : In (ek, ep, en) (mv_h c)) by (rewrite <- EEV; apply nth_In; rewrite HL16; clear - SLR; lia).
      pose proof (proj1 (Forall_forall _ _) HWF _ INv) as X. cbn in X. destruct X as (_ & _ & X). unfold zu64 in X. exact X. }
    assert (HE : nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (DslZlibS.ZO_inf z ist); h_n := h_n e |}).
    { fold e. destruct e as [ek' ep' en']; cbn in HK, EO |- *. subst ek' ep'. reflexivity. }
    assert (PWE : nthN slot (pws c1) 0 = ep).
    { rewrite pws_pwordW. unfold pwordW, slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
      unfold c1. cbn [mv_h set_pc]. change (nth (Z.to_nat slotz) (mv_h c) (0, 0, 0)) with ev. rewrite EEV. reflexivity. }
    assert (ENe : h_n e = en) by (symmetry; exact EN).
     
    assert (POST : forall (W : list (Z * Z)) (m3 : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
      munch W m m3 -> wmono psegsUS m m3 -> wbelow W (ac_lo F) (ac_sp F + 432 + 648) ->
      mem_inv psegsUS m3 -> stk psegsUS m3 (ac_lo F) (ac_sp F) -> VAT psegsUS m3 (ac_sp F + 432) c1 -> rw_cells psegsUS m3 sp frame ->
      presSU F (hnWinOSU_i F hn) m m3 -> (hn <> 0 -> rw_cells psegsUS m3 hn [C8 (Z_to_bv 64 en)]) ->
      wiA_postOSU librep hp F sp frame d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Some (slot, h_n e, z, ist), d1) st
        (MS (mkR x1 (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 ep) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (ret_pc x1) fc None m3 (seg_rom psegsUS))).
    { intros W m3 a1 a2 a3 a4 a5 a6 a7 MU' WM' WB MI3 STF V3 FRM3 PR3 HC3. unfold wiA_postOSU. cbv beta iota.
      assert (SO3 : stdout_file m3 (ps_so st)) by (eapply stdout_file_frame; [exact SO| exact MU'| exact WM'| exact WB| clear - CE ALO AL AH AAB AB47; lia]).
      assert (SCR3 : scratch_ok m3 d1 LA).
      { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU'| exact WM'| eapply wbelow_scratchW; [exact WB| exact CE]].
        intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3, c1, ep.
      split; [reflexivity|]. split; [exact FRM0|].
      split; [exact (minvc_close_arm librep hp LRF LRV F d d1 st st m m3 W [] c c1 LA LBL V REL WF CH HP CBK LR AEF PAY CFG IB1 IB2 IB3
                        ERR UP UR SYS SB AUX G23 AOK MU' WM' (warm_of_wbelow _ _ _ _ WB) SI MI3 STF SO3 eq_refl SCR3 V3 REL1 WF1 eq_refl eq_refl
                        KA KH KT KB KP KC KS KN KST)|].
      split; [exact FRM3|]. split; [exact PR3|].
      split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| unfold GZCLOSE_TICKS_S; lia]|].
      split; [intros HNZ; exists (Z_to_bv 64 en); split; [exact (HC3 HNZ)| cbv beta iota; unfold wz; rewrite ENe; reflexivity]|].
      split; [lia|]. split; [exact SLT|]. split; [rewrite ENe; exact HNV|]. split; [exact HE| exact PWE]. }
    destruct (Z.eq_dec hn 0) as [HN0|HNZ].
    +  
      eapply (wiu_hit0 FR fc sp (ac_sp F + 432) hn (ac_lo F) HvA Hhn LO80 SPH _ m2 _ ep); [exact HN0| exact Hp1| exact ST2| exact MI2| exact WIF2|].
      intros ST3. apply (POST _ m2 _ _ _ _ _ _ _ MU02 WM02).
      * exact WB02.
      * exact MI2.
      * exact (stk_merge _ _ _ _ _ ST3 SH2 ltac:(lia)).
      * exact V2.
      * exact FRM2.
      * eapply presSU_weakenO; [intros a X; unfold hnWinOSU_i; left; exact X| exact PR02].
      * intros X. exfalso. exact (X HN0).
    +  
      destruct (HNB HNZ) as (B1 & B2 & B3 & B4). destruct (HC0 HNZ) as (w0 & HC00).
      assert (HC2' : rw_cells psegsUS m2 hn [C8 w0]) by (eapply rw_cells_transport; [exact HC00| exact MU02| exact WM02| cbn; clear - B1 B2; lia]).
      assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2).
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU02| exact WM02|].
        constructor; [left; cbn; clear - CE ALO AL AH LOB SPV3; lia|]. constructor; [left; cbn; clear - CE ALO AL AH LOB SPV3; lia| constructor]. }
      eapply (wiu_hitN FR fc sp (ac_sp F + 432) hn (ac_lo F) HvA Hhn LO80 SPH _ m2 _ ep en w0);
        [clear - B4 ALO CE AL; lia| exact B3| exact Hp1| exact HNV| right; clear - B1; lia| right; clear - B1; lia| exact ST2| exact MI2| exact WIF2| exact HC2'|].
      intros m3 MU3 WM3 MI3 ST3 HC3.
      destruct (stk_split _ _ _ hn _ SH2 ltac:(clear - B1 B2; lia)) as [SHa SHb].
      destruct (stk_split _ _ _ (hn + 8) _ SHb ltac:(clear - B1 B2; lia)) as [_ SHc].
      assert (SHa3 : stk psegsUS m3 sp hn) by (eapply stk_transport_disjoint; [exact SHa| exact MU3| exact WM3| cbn; clear - B1 B2; lia]).
      assert (SHc3 : stk psegsUS m3 (hn + 8) (ac_sp F)) by (eapply stk_transport_disjoint; [exact SHc| exact MU3| exact WM3| cbn; clear - B1 B2; lia]).
      pose proof (stk_release psegsUS m3 sp hn _ SHa3 HC3 ltac:(clear - B1 B2; lia)) as X. cbn [cells_size csize Nat.add] in X. change (Z.of_nat 8) with 8 in X.
      pose proof (stk_merge _ _ _ _ _ X SHc3 ltac:(clear - B1 B2; lia)) as SH3.
      apply (POST [(ac_lo F, sp); (ac_sp F + 432 + 16, ac_sp F + 432 + 24); (hn, hn + 8)] m3).
      * eapply munch_trans; [eapply munch_weaken; [| exact MU02]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; intros; lia.
      * eapply wmono_trans; [exact WM02| exact WM3].
      * unfold wbelow. constructor; [cbn; clear - B1 B2 B4 ALO CE AL LOB; lia|]. constructor; [cbn; clear - ALO CE AL; lia|].
        constructor; [cbn; clear - B1 B2 B4 ALO CE AL LOB; lia| constructor].
      * exact MI3.
      * exact (stk_merge _ _ _ _ _ ST3 SH3 ltac:(lia)).
      * unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold VSIZE; cbn; lia].
      * eapply rw_cells_transport; [exact FRM2| exact MU3| exact WM3| cbn; lia].
      * eapply presSU_trans; [eapply presSU_weakenO; [intros a X'; unfold hnWinOSU_i; left; exact X'| exact PR02]|].
        eapply (presSU_storeO F st (LA ++ LBL) m2 m3 _ hn (hn + 8)); [exact HP2| exact AOK| unfold SU_DS_FRAME; lia| exact MU3| exact WM3|].
        intros a Ha. unfold hnWinOSU_i. right. split; [exact HNZ| exact Ha].
      * intros _. exact HC3.
  Qed.
End WantInfSiteProofU.



Theorem want_inf_site_stmtOSU_proof {rc : runConstT}
    (gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop)
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop)
    (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop) (GZCLOSE_STACK_SU : Z) :
  LR_FRAME_lawSU librep -> LR_VM_lawSU librep -> LR_ARENA_lawSU librep -> RMallocE.rmalloc_stmt_e -> towrite_stmt ->
  LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
  want_inf_tail_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->
  want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
Proof.
  intros LRF LRV LRA MAL TW LRK TAIL.
  exact (want_inf_site_stmtOSU_proof_body gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU LRF LRV LRK
           (new_stream_siteA_r2_proof.new_stream_siteA_r2_proof librep hp LRF LRV LRA MAL TW) TAIL).
Qed.
