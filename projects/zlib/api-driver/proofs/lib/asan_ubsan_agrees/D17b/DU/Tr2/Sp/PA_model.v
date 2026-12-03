(*                         (api r2          UBSAN, lps         ;                       , for       ): D17b/DU/Tr2/Sp/PA_model.v = the UBSan (DU)
   twin of       's                           (md5                                 , below): the SAME text, same names, with the image and
   vocabulary imports swapped to D17b/DU (DUImg; DU/Tr2 PSpFrame, ArmStmtP; DU/Tr2/Sp P_aflag (            , which Exports
   sites/du/dsl_flag_spec_r2's flag_bits / flag_nbits / flag_pc / flag_val / flag_vmc / flag_ok,    ), U_hclear (      's DU
   twin of P_hclear: hclear_list), PA_fr_lib (         )). The only image mention stays [psegs] (implM_dsl_vnote_v). *)
(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/PA_model.v = the 11-15 D17b/DP/Sp/PA_model.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(* mmap-port             the D-model / vm_rel lemmas a P arm walk needs, extracted VERBATIM (with their same-tier closure)
   from the UBSan-bound DU/Sp files by                          (driver                     ): those files import DUImg, so
   a P file cannot import them. Each block below is marked with its source file and md5. No AddrU / AddrP; the only image
   mention is [psegs] in implM_dsl_vnote_v's statement (from DPImg here). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag U_hclear PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


(* ---- from A26_sim.v (md5         ) ---- *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the D-fields an arm's staging steps never touch (what minv_reframe asks to be equal) *)
Definition dkeep (d d' : DS) : Prop :=
  d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_fe d' = d_fe d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_arena d' = d_arena d
  /\ d_blocks d' = d_blocks d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_out_bytes d' = d_out_bytes d
  /\ d_out_written d' = d_out_written d /\ d_digest d' = d_digest d /\ d_terse d' = d_terse d.
Lemma dkeep_refl : forall d, dkeep d d. Proof. intros d. repeat split; reflexivity. Qed.
Lemma dkeep_trans : forall d1 d2 d3, dkeep d1 d2 -> dkeep d2 d3 -> dkeep d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeep in *. intuition congruence. Qed.

Section Sim.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

  Lemma u8_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d)) /\ REL (snd (u8D d)) (set_pc c (u8_pc c)) /\ vm_wf (snd (u8D d)) /\ dkeep d (snd (u8D d)).
  Proof.
    intros d c R WF. pose proof R as (E1 & E2 & E3 & E4 & E5 & Erest). pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    unfold u8D, u8_val, u8_pc. rewrite E3, E5.
    destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      split; [reflexivity|]. split; [vm_rel_from R| split; [exact WF| apply dkeep_refl]].
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|].
      split; [vm_rel_from R|]. split; [| repeat split; reflexivity].
      destruct WF; constructor; dvcbn; try assumption. lia.
  Qed.
End Sim.

(* ---- from U_fr_note.v (md5         ) ---- *)
Open Scope dmd_scope.

(* ====================================================================== *)
(** ** Length facts of the kit's renderers (the lines are short: vsnprintf's int result, the 239 clip) *)
(* ====================================================================== *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(* ====================================================================== *)
(** ** The D-state after a note, and the bridge to the P-monad core *)
(* ====================================================================== *)
Definition vnote_d (fold : bool) (l : list Z) (d : DS) : DS :=
  let n := zlength l in
  let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
  if d_terse d then d1
  else if 262144 <? d_out_written d + n then d1
  else sd_out (sd_out_written d1 (d_out_written d1 + n)) (l :: d_out d1).

Definition vnote_em (d : DS) (n : Z) : bool := negb (d_terse d) && (d_out_written d + n <=? 262144).

Lemma vnote_d_same : forall fold l (d : DS),
  d_arena (vnote_d fold l d) = d_arena d /\ d_h (vnote_d fold l d) = d_h d /\ d_t (vnote_d fold l d) = d_t d
  /\ d_blocks (vnote_d fold l d) = d_blocks d /\ d_prog (vnote_d fold l d) = d_prog d /\ d_cfg (vnote_d fold l d) = d_cfg d
  /\ d_sched32 (vnote_d fold l d) = d_sched32 d /\ d_alloc_n (vnote_d fold l d) = d_alloc_n d
  /\ d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_live (vnote_d fold l d) = d_live d.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

  Section WithLimits.
  Variable L : dsl_limits.
  Hypothesis LLINE : DSL_LINE_MAX L = 240%N.
  Hypothesis LOUT : DSL_OUT_MAX L = 262144%N.

  (** the monadic bridge: gs's dsl_vnote_v over the P-monad core U_vnote proves *)
  Lemma implM_dsl_vnote_v : forall (fold : bool) (line : list Z) (d : DS) (st : PState) (em : bool)
      (Q : unit * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    em = vnote_em d (zlength (firstn 239 line)) ->
    implM psegs (if em then stdout_fwritex ps_so set_so_ps (firstn 239 line) else mret tt) st
          (fun _ st' ms' => Q (tt, vnote_d fold (firstn 239 line) d) st' ms') ms ->
    implM psegs (DslPrimD.dsl_vnote_v ps_so set_so_ps L fold line d) st Q ms.
  Proof.
    intros fold line d st em Q ms EM H.
    unfold DslPrimD.dsl_vnote_v, DslPrimD.note_clip. rewrite LLINE, LOUT.
    change (N.pred 240%N) with 239%N. rewrite KitFacts.ltakeN_firstn. change (N.to_nat 239%N) with 239%nat.
    change (Z.of_N 262144%N) with 262144.
    apply implMD_getD. apply implMD_modify_bind.
    unfold vnote_d, vnote_em in *.
    destruct (d_terse d) eqn:TE.
    - cbn [negb andb] in EM. subst em. apply implMD_ret. exact H.
    - cbn [negb andb] in EM.
      destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 line)) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with false in * by (symmetry; apply Z.ltb_ge; lia).
        subst em. apply implMD_modify_bind. unfold DslPrimD.emitD. eapply implMD_liftP; [exact H|].
        intros [] s' ms' HQ. apply evt_done. dvcbn_in HQ. dvcbn. exact HQ.
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with true in * by (symmetry; apply Z.ltb_lt; lia).
        subst em. apply implMD_ret. exact H.
  Qed.
  End WithLimits.

(* ---- from A26_model.v (md5         ) ---- *)
Implicit Types (d : DS).

(* ===================================================================== *)
(** ** The staging primitives move only the cursor and the rng          *)
(* ===================================================================== *)
Definition upd_pr d (pc rng : Z) : DS := sd_rng (sd_pc d pc) rng.

Lemma upd_pr_id : forall d, upd_pr d (d_pc d) (d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

(** "d' is d with the cursor moved forward inside the frame and some rng" *)
Definition prstep d (d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ d_pc d <= pc <= Z.max (d_pc d) (d_fe d) /\ (0 <= d_rng d < 2^64 -> 0 <= rng < 2^64).

Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.

Lemma u8D_prstep : forall d, prstep d (snd (u8D d)).
Proof.
  intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.

(** a [prstep] is a 0-graded frame and keeps [dinv] *)
Lemma prstep_mf : forall d d', prstep d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma prstep_dinv : forall d d', prstep d d' -> d_pc d <= d_fe d -> dinv d -> dinv d'.
Proof.
  intros d d' (p & r & -> & B & R) LE [W L A H00 HB HI]. pose proof (vw_rng _ W) as RR. specialize (R RR).
  destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.

(* ===================================================================== *)
(** ** A note: su's [vnote_d] is a 1-graded frame and keeps [dinv] with headroom *)
(* ===================================================================== *)
Lemma vnote_d_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

Lemma vnote_d_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(* ---- from U_mutD.v (md5         ) ---- *)

(* ===================================================================== *)
(** ** dsl_flag, closed                                                  *)
(* ===================================================================== *)
(** the refill (reservoir empty: one program byte becomes the 8-bit reservoir) *)
Definition flag_refill d : DS :=
  if d_nbits d =? 0 then (let '(b, d1) := u8D d in sd_nbits (sd_bits d1 b) 8) else d.
Definition flagD d : bool * DS :=
  let d1 := flag_refill d in (Z.odd (d_bits d1), sd_nbits (sd_bits d1 (Z.shiftr (d_bits d1) 1)) (d_nbits d1 - 1)).

Section Run.
  Context {St : Type}.
  #[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD St bptr DslZlib.zt DslZlib.zobj).
  Lemma dsl_flag_run : forall d (st : St), (DslPrimD.dsl_flag : MDS bool) d st = mret (flagD d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_flag, flagD, flag_refill, u8D, DslPrimD.dsl_u8.
    unfold bindD, pureD, retD, getD, modifyD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, mbind, mret, mget. cbn [ITree.ebind ITree.bind fst snd].
    destruct (d_nbits d =? 0); cbn [ITree.ebind ITree.bind fst snd]; [destruct (d_fe d <=? d_pc d); cbn [ITree.ebind ITree.bind fst snd]|]; reflexivity.
  Qed.
End Run.

Lemma sd_bits_fields : forall d b, d_pc (sd_bits d b) = d_pc d /\ d_fe (sd_bits d b) = d_fe d /\ d_prog (sd_bits d b) = d_prog d /\ d_bits (sd_bits d b) = b /\ d_nbits (sd_bits d b) = d_nbits d.
Proof. intros d b. destruct d; repeat split; reflexivity. Qed.
Lemma sd_nbits_fields : forall d k, d_pc (sd_nbits d k) = d_pc d /\ d_fe (sd_nbits d k) = d_fe d /\ d_prog (sd_nbits d k) = d_prog d /\ d_bits (sd_nbits d k) = d_bits d /\ d_nbits (sd_nbits d k) = k.
Proof. intros d k. destruct d; repeat split; reflexivity. Qed.

Lemma land1_b2z_odd : forall x, 0 <= x -> Z.b2z (Z.odd x) = Z.land x 1.
Proof.
  intros x Hx. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.

(** the simulation: gs's [flagD] vs pf's H_flag [flag_val] / [flag_vmc] *)
Lemma flag_sim : forall hp PAY CFG d c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.b2z (fst (flagD d)) = flag_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (flagD d)) (flag_vmc c (to_bytes (d_prog d)))
  /\ vm_wf (snd (flagD d)) /\ dkeep d (snd (flagD d)).
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
  pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
  unfold flagD, flag_refill, flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite ENB, EB, E3, E5.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - (* refill *)
    pose proof (u8_sim hp PAY CFG d c REL WF) as (A1 & R1 & W1 & K1). destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in A1, R1, W1, K1.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A1 in BR.
    rewrite (u8_val_obyte c (to_bytes (d_prog d))) in A1. rewrite (u8_pc_obyte c (to_bytes (d_prog d))) in R1. rewrite E3, E5 in A1, R1.
    rewrite <- A1. cbn [fst snd].
    pose proof (sd_bits_fields d1 b) as (P1 & F1 & G1 & B1 & N1).
    pose proof (sd_nbits_fields (sd_bits d1 b) 8) as (P2 & F2 & G2 & B2 & N2).
    rewrite B2, B1, N2.
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof R1 as RR. unfold vm_rel in RR |- *. destruct d1; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct K1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); destruct d1; cbn in *; subst; repeat split; reflexivity].
      destruct W1; destruct d1; cbn in *; subst; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - (* reservoir non-empty *)
    cbn [fst snd].
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof REL as RR. unfold vm_rel in RR |- *. destruct d; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct d; cbn; repeat split; reflexivity].
      destruct WF; destruct d; cbn in *; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

(** the frame facts of a flag read: a 0-graded frame, dinv kept *)
Lemma flagD_mf : forall d, d_pc d <= d_fe d -> mf 0 d (snd (flagD d)).
Proof.
  intros d LE. unfold flagD, flag_refill.
  destruct (d_nbits d =? 0).
  - pose proof (u8D_prstep d) as PS. destruct (u8D d) as [b d1]. cbn [fst snd] in PS |- *.
    pose proof (prstep_mf _ _ PS LE) as M. destruct M. destruct d1; cbn in *. constructor; cbn; try assumption; try lia.
  - cbn [fst snd]. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma flagD_dinv : forall d, dinv d -> dinv (snd (flagD d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _).
  pose proof (vw_bits _ (di_wf _ DI)) as RB. pose proof (vw_nbits _ (di_wf _ DI)) as RNB.
  unfold flagD, flag_refill.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - pose proof (u8D_prstep d) as PS. pose proof (u8D_range d) as BR || idtac.
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in PS |- *.
    pose proof (prstep_dinv _ _ PS LE DI) as D1.
    assert (Hb : 0 <= b < 256).
    { unfold u8D in EU. destruct (d_fe d <=? d_pc d); [injection EU as <- _; lia|]. injection EU as E _. rewrite <- E.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      pose proof (bytes_ok_nthN (N.of_nat (Z.to_nat (d_pc d))) (d_prog d) 0 (vw_prog _ (di_wf _ DI)) ltac:(lia)) as R.
      rewrite nthN_nth, Nat2N.id in R. exact R. }
    destruct D1 as [W1 L1 A1 H1 B1 I1]. destruct W1. destruct d1; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - cbn [fst snd]. destruct DI as [W L A H0 HB HI]. destruct W. destruct d; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma flagD_keep : forall d, dkeep d (snd (flagD d)).
Proof.
  intros d. unfold flagD, flag_refill. destruct (d_nbits d =? 0).
  - pose proof (proj2 (proj2 (proj2 (u8_keep d)))) as K || idtac.
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd].
    assert (K1 : dkeep d d1).
    { unfold u8D in EU. destruct (d_fe d <=? d_pc d); injection EU as _ <-; [apply dkeep_refl| destruct d; repeat split; reflexivity]. }
    eapply dkeep_trans; [exact K1|]. destruct d1; repeat split; reflexivity.
  - cbn [fst snd]. destruct d; repeat split; reflexivity.
Qed.

Lemma flagD_keep' : forall d kf d1, flagD d = (kf, d1) -> dkeep d d1.
Proof. intros d kf d1 E. pose proof (flagD_keep d) as K. rewrite E in K. exact K. Qed.
Lemma sd_h_mf : forall d hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma kill_frame_mf : forall d d', kill_frame d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' [E _] LE. rewrite E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_pcfe : forall k d d', mf k d d' -> d_pc d' <= d_fe d'.
Proof. intros k d d' M. destruct M. lia. Qed.
Lemma sd_h_pcfe : forall d hs, d_pc (sd_h d hs) = d_pc d /\ d_fe (sd_h d hs) = d_fe d /\ d_out_bytes (sd_h d hs) = d_out_bytes d.
Proof. intros d hs. destruct d; repeat split; reflexivity. Qed.
Lemma kill_frame_pcfe : forall d d', kill_frame d d' -> d_pc d' = d_pc d /\ d_fe d' = d_fe d /\ d_out_bytes d' = d_out_bytes d /\ d_h d' = d_h d /\ d_arena d' = d_arena d.
Proof. intros d d' [E _]. rewrite E. destruct d; repeat split; reflexivity. Qed.

(* ---- from U_fr_td.v (md5         ) ---- *)

Section FrTd.
  Context {rc : runConstT}.

  (** the handle ADDRESS words of V ([pws]) across the slot-i clear *)
  Lemma hclear_list_set_nth : forall (hs : list (Z * Z * Z)) i, (i < length hs)%nat -> hclear_list hs i = set_nth i hs hzero.
  Proof.
    induction hs as [|e hs IH]; intros [|i] Hi; cbn in Hi |- *; try lia; unfold hclear_list; cbn; [reflexivity|].
    f_equal. rewrite <- (IH i) by lia. unfold hclear_list. reflexivity.
  Qed.
  Lemma map_set_nth : forall {A B} (f : A -> B) (l : list A) i v, map f (set_nth i l v) = set_nth i (map f l) (f v).
  Proof. induction l as [|x l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
  Lemma set_nth_set_nth : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
  Proof. induction l as [|x l IH]; intros [|i] a b; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
  Lemma set_nth_nth_error : forall {A} (l : list A) i a, nth_error l i = Some a -> set_nth i l a = l.
  Proof. induction l as [|x l IH]; intros [|i] a H; cbn in H |- *; try discriminate; [inversion H; reflexivity| rewrite (IH i a H); reflexivity]. Qed.
  Lemma pws_hclear : forall c i, (i < length (mv_h c))%nat -> pws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (hclear_list (mv_h c) i)) = set_nth i (pws c) 0.
  Proof. intros c i Hi. unfold pws. cbn [mv_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h]. rewrite hclear_list_set_nth by exact Hi. rewrite map_set_nth. reflexivity. Qed.
  Lemma pws_hclear_restore : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i ->
    set_nthN (Z.to_N i) (pws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (hclear_list (mv_h c) (Z.to_nat i)))) p = pws c.
  Proof.
    intros c i kd p n E Hi. assert (L : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
    rewrite pws_hclear by exact L. rewrite set_nthN_set_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia. rewrite set_nth_set_nth. apply set_nth_nth_error.
    unfold pws. rewrite nth_error_map, E. reflexivity.
  Qed.
End FrTd.
