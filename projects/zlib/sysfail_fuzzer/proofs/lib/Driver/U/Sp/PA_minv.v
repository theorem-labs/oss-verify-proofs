(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate PA_minv to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma nodup_map_inj : forall {A B} (f : A -> B) (l : list A) x y,
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|b l' NI ND']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; [reflexivity| | | apply IH; assumption].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
Qed.

Lemma nodup_map_split : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1 l2 x y ND Hx Hy E. rewrite map_app in ND. revert ND Hx.
  induction l1 as [|a l1 IH]; intros ND Hx; [destruct Hx|]. cbn in ND. inversion ND as [|b l' NI ND']; subst.
  destruct Hx as [<-|Hx]; [| apply IH; assumption].
  apply NI. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
Qed.

Lemma bptr_eq_dec : forall p q : bptr, {p = q} + {p <> q}.
Proof. intros p q. unfold bptr, Malloc.cptr, Malloc.aptr in *. repeat decide equality. Qed.

 
 
 
 
Definition warm (W : list (Z * Z)) (lo hi : Z) (S : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= hi) \/ (fst iv = AddrUS.d___stdout_FILE /\ snd iv = AddrUS.d___stdout_FILE + 232)
                          \/ (fst iv = (addr! (AddrUS.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.

Definition scr_tail (LA : list block) : list block := skipn (length LA - 3) LA.
Definition scr_ivs (LA : list block) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= blk_addr b + blk_size b.

Lemma lib_arena_scr_tail : forall LA, LA = lib_arena LA ++ scr_tail LA.
Proof. intros LA. unfold lib_arena, scr_tail. symmetry. apply firstn_skipn. Qed.
Lemma In_scr_tail : forall b LA, In b (scr_tail LA) -> In b LA.
Proof. intros b LA H. rewrite (lib_arena_scr_tail LA). apply in_or_app. right. exact H. Qed.

Lemma warm_disjoint : forall W lo hi S A n,
  warm W lo hi S -> (A + n <= lo \/ hi <= A) -> (A + n <= AddrUS.d___stdout_FILE \/ AddrUS.d___stdout_FILE + 232 <= A) -> (A + n <= (addr! (AddrUS.d_stdout__buf + 0x8)) \/ (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) -> disjoint_from W A n.
 
  Proof.
  intros W lo hi S A n WA H1 H2 H3 H4. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|F1]]]; try Lia.lia. destruct (H4 _ F1); cbn in *; Lia.lia.
Qed.    

Lemma warm_outside : forall W lo hi S x,
  warm W lo hi S -> (x < lo \/ hi <= x) -> ~ (AddrUS.d___stdout_FILE <= x < AddrUS.d___stdout_FILE + 232) -> ~ ((addr! (AddrUS.d_stdout__buf + 0x8)) <= x < (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x.
 
  Proof.
  intros W lo hi S x WA H1 H2 H3 H4. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|F1]]]; try Lia.lia. pose proof (H4 _ F1); cbn in *; Lia.lia.
Qed.

Lemma warm_nil : forall lo hi S, warm [] lo hi S.  Proof. intros. constructor. Qed.
Lemma warm_cons_stk : forall l h W lo hi S, lo <= l -> h <= hi -> warm W lo hi S -> warm ((l, h) :: W) lo hi S.
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_file : forall W lo hi S, warm W lo hi S -> warm ((AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232) :: W) lo hi S.
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_buf : forall W lo hi S, warm W lo hi S -> warm (((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) :: W) lo hi S.
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_scr : forall iv W lo hi S, In iv S -> warm W lo hi S -> warm (iv :: W) lo hi S.
Proof. intros. constructor; [right; right; right; assumption| assumption]. Qed.



Definition wpres (splo sp : Z) (S : list (Z * Z)) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (splo <= fst iv /\ snd iv <= sp - SU_DS_FRAME + SU_DS_SAVES_OFF) \/ (sp + SU_V_OFF <= fst iv /\ snd iv <= sp + SU_V_OFF + 648)
                          \/ (fst iv = AddrUS.d___stdout_FILE /\ snd iv = AddrUS.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrUS.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.
Lemma wpres_nil : forall splo sp S, wpres splo sp S [].  Proof. intros. constructor. Qed.
Lemma wpres_cons_stk : forall l h splo sp S W, splo <= l -> h <= sp - SU_DS_FRAME + SU_DS_SAVES_OFF -> wpres splo sp S W -> wpres splo sp S ((l, h) :: W).
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_V : forall l h splo sp S W, sp + SU_V_OFF <= l -> h <= sp + SU_V_OFF + 648 -> wpres splo sp S W -> wpres splo sp S ((l, h) :: W).
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_file : forall splo sp S W, wpres splo sp S W -> wpres splo sp S ((AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232) :: W).
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_buf : forall splo sp S W, wpres splo sp S W -> wpres splo sp S (((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) :: W).
Proof. intros. constructor; [right; right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_scr : forall iv splo sp S W, In iv S -> wpres splo sp S W -> wpres splo sp S (iv :: W).
Proof. intros. constructor; [right; right; right; right; assumption| assumption]. Qed.

Lemma warm_app : forall W1 W2 lo hi S, warm W1 lo hi S -> warm W2 lo hi S -> warm (W1 ++ W2) lo hi S.
Proof. intros. apply Forall_app. auto. Qed.
Lemma warm_of_wbelow : forall W lo hi S, wbelow W lo hi -> warm W lo hi S.
Proof. intros W lo hi S H. eapply Forall_impl; [| exact H]. intros [l h] [A B]. left. cbn in *. Lia.lia. Qed.
Lemma warm_weakS : forall W lo hi S S', warm W lo hi S -> incl S S' -> warm W lo hi S'.
Proof. intros W lo hi S S' H I. eapply Forall_impl; [| exact H]. intros iv [X|[X|[X|X]]]; [left| right; left| right; right; left| right; right; right; apply I]; exact X. Qed.

Section AMinv.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  #[local] Abbreviation mem := (word -> option byte).

   
  Record scr_facts (L LA : list block) (S : list (Z * Z)) : Prop := mkScrFacts {
    sf_img : forall iv, In iv S -> (AddrUS.img_hi <= fst iv \/ snd iv <= AddrUS.img_lo) /\ snd iv <= ATOP /\ fst iv <= snd iv /\ 0 < fst iv;
    sf_blk : forall iv b', In iv S -> In b' L -> ~ In b' (scr_tail LA) ->
             snd iv <= blk_addr b' \/ blk_addr b' + blk_size b' <= fst iv;
    sf_hdr : forall iv b', In iv S -> In b' LA -> snd iv <= blk_addr b' \/ blk_addr b' + 16 <= fst iv }.

  Lemma scr_facts_of : forall st (LB LA LBL : list block) S m,
    RHEAP st (LB ++ LA ++ LBL) m -> scr_ivs LA S -> scr_facts (LB ++ LA ++ LBL) LA S.
   
  Proof.
    intros st LB LA LBL S m HP SI.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (INL : forall b, In b (scr_tail LA) -> In b (LB ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tail. exact Hb. }
    constructor.
    - intros iv Hiv. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INL _ Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    - intros iv b' Hiv Hb' NT. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : blk_id b' <> blk_id b).
      { intros E. apply NT. rewrite <- (nodup_map_inj blk_id (LB ++ LA ++ LBL) b b' ND (INL _ Hb) Hb' (eq_sym E)). exact Hb. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb' (INL _ Hb) NE) as D. Lia.lia.
    - intros iv b' Hiv Hb'. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (Hb'L : In b' (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb').
      destruct (bptr_eq_dec (blk_id b') (blk_id b)) as [E|NE].
      + pose proof (nodup_map_inj blk_id (LB ++ LA ++ LBL) b' b ND Hb'L (INL _ Hb) E) as ->. Lia.lia.
      + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb'L (INL _ Hb) NE) as D.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb'L) as (_ & _ & R3 & _). Lia.lia.
  Qed.    

  Lemma nodup_mid : forall {B} (l1 l2 l3 l4 : list B), List.NoDup (l1 ++ (l2 ++ l3) ++ l4) -> List.NoDup (l2 ++ l3).
  Proof.
    intros B l1 l2 l3 l4 ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. exact ND.
  Qed.

  Lemma lib_arena_not_tail : forall st (LB LA LBL : list block) m b,
    RHEAP st (LB ++ LA ++ LBL) m -> In b (lib_arena LA) -> ~ In b (scr_tail LA).
   
  Proof.
    intros st LB LA LBL m b HP Hb Ht. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite (lib_arena_scr_tail LA) in ND. rewrite !map_app in ND.
    pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- map_app in ND2.
    exact (nodup_map_split blk_id _ _ b b ND2 Hb Ht eq_refl).
  Qed.
  Lemma lbl_not_tail : forall st (LB LA LBL : list block) m b,
    RHEAP st (LB ++ LA ++ LBL) m -> In b LBL -> ~ In b (scr_tail LA).
   
  Proof.
    intros st LB LA LBL m b HP Hb Ht. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite !map_app in ND. apply NoDup_app_remove_l in ND. rewrite <- map_app in ND.
    exact (nodup_map_split blk_id _ _ b b ND (In_scr_tail _ _ Ht) Hb eq_refl).
  Qed.
  Lemma lb_not_tail : forall st (LB LA LBL : list block) m b,
    RHEAP st (LB ++ LA ++ LBL) m -> In b LB -> ~ In b (scr_tail LA).
   
  Proof.
    intros st LB LA LBL m b HP Hb Ht. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite app_assoc, map_app in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. rewrite <- map_app in ND.
    exact (nodup_map_split blk_id _ _ b b ND Hb (In_scr_tail _ _ Ht) eq_refl).
  Qed.

  Lemma scr_last_sep : forall st (LB LA LBL LA0 : list block) m (b4 b3 b2 b1 : block) b,
    RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] -> In b (LA0 ++ [b4; b3; b2]) ->
    blk_addr b + blk_size b <= blk_addr b1 \/ blk_addr b1 + blk_size b1 <= blk_addr b.
   
  Proof.
    intros st LB LA LBL LA0 m b4 b3 b2 b1 b HP ELA Hb. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ELA' : LA = (LA0 ++ [b4; b3; b2]) ++ [b1]) by (rewrite ELA, <- app_assoc; reflexivity).
    assert (HbLA : In b LA) by (rewrite ELA'; apply in_or_app; left; exact Hb).
    assert (H1LA : In b1 LA) by (rewrite ELA'; apply in_or_app; right; left; reflexivity).
    assert (NE : blk_id b <> blk_id b1).
    { rewrite ELA' in ND. rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
      exact (nodup_map_split blk_id _ _ b b1 ND2 Hb (or_introl eq_refl)). }
    eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | | exact NE];
      apply in_or_app; right; apply in_or_app; left; assumption.
  Qed.

   
   
   
  Section Transports.
    Variables (W : list (Z * Z)) (lo hi : Z) (S : list (Z * Z)) (st : PState) (LB LA LBL : list block) (m m' : mem).
    #[local] Notation L := (LB ++ LA ++ LBL) (only parsing).
    Hypothesis WA : warm W lo hi S.
    Hypothesis HP : RHEAP st L m.
    Hypothesis SI : scr_ivs LA S.
    Hypothesis CE : ATOP <= lo.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegsUS m m'.
    Let SF : scr_facts L LA S := scr_facts_of st LB LA LBL S m HP SI.    

    Lemma warm_disjoint_img : forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n ->
      (A + n <= AddrUS.d___stdout_FILE \/ AddrUS.d___stdout_FILE + 232 <= A) -> (A + n <= (addr! (AddrUS.d_stdout__buf + 0x8)) \/ (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= A) -> disjoint_from W A n.
     
  Proof.
      intros A n H1 H2 H3 H4 H5. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. eapply warm_disjoint; [exact WA| Lia.lia| exact H4| exact H5|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.
    Lemma warm_outside_img : forall x, AddrUS.img_lo <= x < AddrUS.img_hi -> ~ (AddrUS.d___stdout_FILE <= x < AddrUS.d___stdout_FILE + 232) -> ~ ((addr! (AddrUS.d_stdout__buf + 0x8)) <= x < (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) -> outside W x.
     
  Proof.
      intros x H1 H2 H3. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. eapply warm_outside; [exact WA| Lia.lia| exact H2| exact H3|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.

    Lemma warm_disjoint_blk : forall b' A n, In b' L -> ~ In b' (scr_tail LA) ->
      blk_addr b' <= A -> A + n <= blk_addr b' + blk_size b' -> 0 <= n -> disjoint_from W A n.
     
  Proof.
      intros b' A n Hb' NT H1 H2 H3. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (R1 & R2 & R3 & R4 & R5).
      eapply warm_disjoint; [exact WA| Lia.lia| Lia.lia| Lia.lia|].
      intros iv Hiv. destruct (sf_blk _ _ _ SF iv b' Hiv Hb' NT); Lia.lia.
    Qed.
    Lemma warm_outside_blk : forall b' x, In b' L -> ~ In b' (scr_tail LA) -> blk_addr b' <= x < blk_addr b' + blk_size b' -> outside W x.
     
  Proof.
      intros b' x Hb' NT Hx. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (R1 & R2 & R3 & R4 & R5).
      eapply warm_outside; [exact WA| Lia.lia| Lia.lia| Lia.lia|].
      intros iv Hiv. destruct (sf_blk _ _ _ SF iv b' Hiv Hb' NT); Lia.lia.
    Qed.

    Lemma arena_chain_frame_arm : forall head ar LA',
      (forall b, In b LA' -> In b LA) -> arena_chain psegsUS m head ar LA' -> arena_chain psegsUS m' head ar LA'.
     
  Proof.
      intros head ar LA'. revert head LA'. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
        assert (HbL : In (b', A, sz) L) by (apply in_or_app; right; apply in_or_app; left; apply SUB; left; reflexivity).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
        eapply warm_disjoint; [exact WA| cbn; Lia.lia| cbn; Lia.lia| cbn; Lia.lia|].
        intros iv Hiv. destruct (sf_hdr _ _ _ SF iv (b', A, sz) Hiv (SUB _ (or_introl eq_refl))); cbn in *; Lia.lia.
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma aef_cells_frame_arm : forall (d : DS), aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
     
  Proof.
      intros d (A1 & A2 & A3 & rest & LR & A4). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
         
        change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
        apply warm_disjoint_img; cbn; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_frame_arm : stdout_ptr_cells m -> stdout_ptr_cells m'.
     
  Proof.
      intros [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
    Qed.

    Lemma prelro_cells0_frame_arm : prelro_cells0 m -> prelro_cells0 m'.
     
  Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU.
      unfold wz. rewrite unsigned_lit by Lia.lia. apply warm_outside_img; Lia.lia.
    Qed.

    Lemma errno_frame_arm : forall errv, rw_cells psegsUS m RERRNO [C4 errv] -> rw_cells psegsUS m' RERRNO [C4 errv].
     
  Proof. intros errv ERR. unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia]. Qed.

     
    Lemma sys_cells_frame_arm : forall (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
    Proof.
       
      intros z SC. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
      destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
      pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
      assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; Lia.lia]. }
      assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. Lia.lia. }
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
      split; [| split; [| split; [| split; [| split]]]].
      - eapply rw_cells_transport; [exact S1| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
        rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn.
        apply warm_disjoint_img; Lia.lia.
      - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity.
        apply warm_disjoint_img; Lia.lia.
      - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity).
        apply warm_disjoint_img; Lia.lia.
      - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. apply warm_disjoint_img; Lia.lia.
      - exact WF.
    Qed.
    Lemma sbufs_cellsSU_frame_arm : sbufs_cellsSU m -> sbufs_cellsSU m'.
    Proof.
       
      intros ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)). unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). apply warm_disjoint_img; Lia.lia.
      - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). apply warm_disjoint_img; Lia.lia.
      - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). apply warm_disjoint_img; Lia.lia.
      - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). apply warm_disjoint_img; Lia.lia.
    Qed.
     
    Lemma astr_okSU_frame_arm : astr_okSU m -> astr_okSU m'.
    Proof.
      intros (saK & CK & AOKK). exists saK. split; [| exact AOKK]. unfold SU_SC_ASTR in *.
      eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). apply warm_disjoint_img; Lia.lia.
    Qed.

    Lemma ssp_cells_frame_arm : forall can, ssp_cells m can -> ssp_cells m' can.
     
  Proof.
      intros can SS. unfold ssp_cells, got_ssp, ssp_guard in *. destruct SS as [G1 G2]. split.
      - eapply rw_cells_transport; [exact G1| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - eapply rw_cells_transport; [exact G2| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
    Qed.

    Lemma statics_ptrs_frame_arm : forall cs, rw_cells psegsUS m (PDSL_STATICS + 8) cs -> Z.of_nat (cells_size cs) <= 80 ->
      rw_cells psegsUS m' (PDSL_STATICS + 8) cs.
     
  Proof. intros cs SC SZ. unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SC| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia]. Qed.

    Lemma rauxv_ok_frame_arm : forall ab, hi <= ab -> rauxv_ok m ab -> rauxv_ok m' ab.
     
  Proof.
      intros ab AB AUX. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof CE as CE'.
      assert (AA : ATOP <= ab) by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbn in X |- *. unfold RAUXV_CELL.
      destruct X as [X|[X|[X|X]]]; [Lia.lia| Lia.lia| Lia.lia|]. destruct (sf_img _ _ _ SF _ X) as (X1 & X2 & X3 & X4). cbn in *. Lia.lia.
    Qed.

    Lemma bytes_at_blk_frame_arm : forall b A bs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A ->
      A + zlength bs <= blk_addr b + blk_size b -> bytes_at psegsUS m A bs -> bytes_at psegsUS m' A bs.
     
  Proof.
      intros b A bs Hb NT H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply warm_disjoint_blk; [exact Hb| exact NT| exact H1| unfold zlength in H2; Lia.lia| Lia.lia].
    Qed.

    Lemma RHEAP_frame_arm : RHEAP st L m'.
     
  Proof.
      pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbn in X. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn.
      destruct X as [X|[X|[X|X]]]; [left; Lia.lia| right; left; Lia.lia| right; left; Lia.lia|].
      right; right. destruct (SI _ X) as (b & Hb & B1 & B2 & B3). exists b. split; [| cbn in *; Lia.lia].
      apply in_or_app. right. apply in_or_app. left. apply In_scr_tail. exact Hb.
    Qed.

    Lemma librep_frame_arm : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
     
  Proof.
      intros d ps LR ABO. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
      destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Ha]].
      - assert (HbL : In b L) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
        rewrite wa_unsigned by Lia.lia. eapply warm_outside_blk; [exact HbL| eapply lbl_not_tail; [exact HP| exact Hb]| exact Hr].
      - assert (HbL : In b L) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
        rewrite wa_unsigned by Lia.lia. eapply warm_outside_blk; [exact HbL| eapply lib_arena_not_tail; [exact HP| exact Hb]| exact Hr].
      - unfold PLIB_W_LO, PLIB_W_HI in Ha. rewrite wa_unsigned by Lia.lia. apply warm_outside_img; Lia.lia.
    Qed.
  End Transports.

   
   
   
   
  Lemma minvc_close_arm : forall F (d d' : DS) st st' m m' W S (c c' : vmc) LA LBL,
     
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m -> rauxv_ok m (ac_ab F) ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
    suactx_ok F ->
     
    munch W m m' -> wmono psegsUS m m' -> warm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S -> scr_ivs LA S ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    scratch_ok m' d' LA ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->    
    MemInvSUc librep hp F d' st' m' c'.
   
  Proof.
    intros F d d' st st' m m' W S c c' LA LBL V REL WF CH HP CB LR AEF PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
           AOK MU WM WA SI MI' ST' SO' HEQ SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (EM : ps_m st' = ps_m st) by (unfold ps_heap in HEQ; congruence).
    #[local] Ltac side WA HP SI CE MU WM := try first [exact WA| exact HP| exact SI| exact CE| exact MU| exact WM].
    exists LA, LBL.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM; [intros b Hb; exact Hb| exact CH]. }
    split; [exact SCR'|].
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply (RHEAP_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. }
    split; [rewrite EM; exact CB|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply (librep_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM; [exact LR| eapply arena_chain_blocks_of; exact CH]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply (aef_cells_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact AEF. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_blk_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM;
               first [exact INBL| exact BNT| exact PAY| (unfold zlength in *; rewrite ?to_bytes_length; Lia.lia)]. }
    split. { rewrite EC. eapply (bytes_at_blk_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM;
               first [exact INBL| exact BNT| exact CFG| (unfold zlength in *; rewrite ?to_bytes_length; Lia.lia)]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. eapply (errno_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact ERR. }
    split. { eapply (stdout_ptr_cells_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact UP. }
    split. { eapply (prelro_cells0_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact UR. }
    split. { rewrite ET. eapply (sys_cells_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact SYS. }
    split. { eapply (sbufs_cellsSU_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact SB. }
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply (rauxv_ok_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM; [unfold SU_V_OFF; Lia.lia| exact AUX]. }
    destruct G23 as [G23 ASTRK].
    split; [rewrite EH, EST; exact G23|].    
    eapply (astr_okSU_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM.
    exact ASTRK.    
  Qed.

   
  Lemma presSU_arm : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' ->
    wpres (ac_lo F) (ac_sp F) S W -> scr_ivs LA S ->
    presSU F (winArmSU F) m m'.
   
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
     
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by Lia.lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF <= x /\ ~ (ac_sp F + SU_V_OFF <= x < ac_sp F + SU_V_OFF + 648))) ->
                  ~ (AddrUS.d___stdout_FILE <= x < AddrUS.d___stdout_FILE + 232) -> ~ ((addr! (AddrUS.d_stdout__buf + 0x8)) <= x < (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H2 H3 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|[F1|F1]]]]; try (unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia). pose proof (H4 _ F1). cbn in *. Lia.lia. }
    unfold pclientSU, winArmSU, winVSU, winDSU, plib_wSU, GLOBALS_TOP, wpres, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI,
      SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
    - unfold ralloc_static in NU. apply OUT; [Lia.lia| Lia.lia| Lia.lia|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  Qed.
End AMinv.
