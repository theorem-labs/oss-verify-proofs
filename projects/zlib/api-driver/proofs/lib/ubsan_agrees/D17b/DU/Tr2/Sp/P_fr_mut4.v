(*                          for        (                      ;            ,    ,    ): D17b/DU/Tr2/Sp/P_fr_mut4.v = the UBSan
   twin of       's                            (md5                                 ), by                        the imports only
   (D17b/DU/Tr2/{PSpFrame, PSpInv, ArmStmtP}, D17b/DU/Sp/USpPres, the DU Tr2/Sp twins,       's DU Tr2/Sp/P_fr_lib for the DP
   Tr2/Pf/P_fr_lib, the UBSan image modules). No statement changed; same names, same proofs.
        implMD_run_bind has an 11-15 UBSan original with the same statement (                   l.39, the source the DP twin's
   comment names); it imports the 11-15 UBSan frame (D17b/DU/Sp/USpVm) and is not built on r2 (                built no), so it
   is restated as in the DP twin. boxed: as in the DP twin (                 's boxed, same body, is not imported here). *)
(*                   (api r2         , lps         ): D17b/DP/Tr2/Sp/P_fr_mut4.v = the GENERIC part of the 11-15
   D17b/DP/Sp/P_fr_mut4.v (md5                                 ) over the r2 vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv}. Kept verbatim
   (11-15 lines 47-129, 151-168, 302-310, 333-334): implMD_run_bind, dsl_flag_run0, zgrantP (+ _dinv, _mf, _fields),
   rd_fields, hbytes_of_dinv, the d_*_sd_* projections, u16_fun_eq, rd5_eq, boxed, b2z_odd_mod2, presP_of_rheap_pres,
   lengthN_zfirstn. NOT here:
   - dproj, m1_views, scr_split3, scratch_ok_keep, presP_of_m34, dup_refuse, dup_site, mut_skip, mut_ph1, mutate_okP,
     OPMUT: arm 27 only (they use the 11-15 tr_M walks or the 11-15 scratch band):          's segment files.
   - hn_recast2, hn2_recast: about the 11-15 248-byte hn+line band [SPF+288, +536), which r2 does not have (hn word
     [SPF+P_HN_OFF, +8), prime @P_PRIME_OFF, line [SPF+P_S_OFF, +240)): use Tr2/Sp/PA_minvRS's band lemmas.
   - ainv_reframe: the AMP form of P_fr_core.ainv_reframeL (same statement over the LR_FRAME / LR_VM laws): use that.
   The Section FrMut4 over AMP (ArmLawsP) is dropped: the two kept Section lemmas use no law. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_vop_lib P_mut_lib P_tr_M P_mut_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (MD PState bptr DslZlib.zt DslZlib.zobj).

(* ====================================================================== *)
(** ** D-monad stepping by run equations (pf DU/Sp/A_lib.implMD_run_bind, P copy) and dsl_flag at nbits = 0 *)
(* ====================================================================== *)
Section Run.
  Context {rc : runConstT}.
  Lemma implMD_run_bind : forall {A B} (f : MDP A) (g : DS -> A * DS) (k : A -> MDP B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.
End Run.

Lemma dsl_flag_run0 : forall (d : DS) (st : PState), d_nbits d = 0 -> (DslPrimD.dsl_flag : MDP bool) d st = mret (flagD d) st.
Proof.
  intros d st NB. unfold DslPrimD.dsl_flag, flagD, u8D, DslPrimD.dsl_u8.
  unfold bindD, pureD, retD, getD, modifyD, DslPrimD.modify, DslPrimD.ret, mbind, mret, mget. cbn [ITree.ebind ITree.bind fst snd].
  rewrite NB. cbn [Z.eqb ITree.ebind ITree.bind fst snd].
  destruct (d_fe d <=? d_pc d); cbn [ITree.ebind ITree.bind fst snd]; reflexivity.
Qed.

(** the grant of dsl_zalloc on the D-state *)
Definition zgrantP (d : DS) (p : bptr) (t : Z) : DS :=
  sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).
Lemma zgrantP_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrantP d p t).
Proof.
  intros d p t DI TR LV. destruct DI as [W L A H0 HB HID]. unfold zgrantP. constructor; dvcbn; try assumption.
  - destruct W; constructor; dvcbn; try assumption. lia.
  - rewrite L. unfold arena_total. cbn [fold_right snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.
Lemma zgrantP_mf : forall k (d d1 : DS) p t, mf k d d1 -> mf k d (zgrantP d1 p t).
Proof.
  intros k d d1 p t MF. destruct MF as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 [nw Q24] [na Q25] Q26].
  unfold zgrantP. constructor; dvcbn; try assumption; try lia.
  - exists nw. exact Q24.
  - exists ((p, t) :: na). rewrite Q25. reflexivity.
Qed.

Lemma zgrantP_fields : forall (d : DS) p t,
  d_sched32 (zgrantP d p t) = d_sched32 d /\ d_alloc_n (zgrantP d p t) = d_alloc_n d /\ d_cfg (zgrantP d p t) = d_cfg d /\ d_prog (zgrantP d p t) = d_prog d
  /\ d_h (zgrantP d p t) = d_h d /\ d_t (zgrantP d p t) = d_t d /\ d_blocks (zgrantP d p t) = d_blocks d /\ d_arena (zgrantP d p t) = (p, t) :: d_arena d
  /\ d_live (zgrantP d p t) = d_live d + t /\ d_out_bytes (zgrantP d p t) = d_out_bytes d.
Proof. intros d p t. destruct d; repeat split; reflexivity. Qed.
(** the D-state after the arm's eight operand reads: only pc / bits / nbits moved *)
Lemma rd_fields : forall (d : DS) a x n b,
  d_sched32 (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_sched32 d /\ d_alloc_n (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_alloc_n d
  /\ d_cfg (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_cfg d /\ d_prog (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_prog d
  /\ d_h (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_h d /\ d_t (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_t d
  /\ d_blocks (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_blocks d /\ d_arena (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_arena d
  /\ d_live (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_live d /\ d_out_bytes (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_out_bytes d
  /\ d_pc (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = b /\ d_fe (sd_pc (sd_nbits (sd_bits (sd_pc d a) x) n) b) = d_fe d.
Proof. intros d a x n b. destruct d; repeat split; reflexivity. Qed.

(** a handle the VM itself filed holds bytes *)
Lemma hbytes_of_dinv : forall (d : DS) i o bs, dinv d -> h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
  Forall (fun b => 0 <= b < 256) bs.
Proof.
  intros d i o bs DI EP OK. rewrite nthN_nth in EP.
  destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [LT|GE].
  - pose proof (proj1 (Forall_forall _ _) (di_bytes _ DI) _ (nth_In _ h_empty LT)) as HB. apply (HB bs). destruct OK as [-> | ->]; [left| right]; exact EP.
  - rewrite nth_overflow in EP by lia. discriminate EP.
Qed.

Lemma d_fe_sd_nbits : forall (d : DS) x, d_fe (sd_nbits d x) = d_fe d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_fe_sd_bits : forall (d : DS) x, d_fe (sd_bits d x) = d_fe d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_prog_sd_nbits : forall (d : DS) x, d_prog (sd_nbits d x) = d_prog d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_prog_sd_bits : forall (d : DS) x, d_prog (sd_bits d x) = d_prog d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_pc_sd_nbits : forall (d : DS) x, d_pc (sd_nbits d x) = d_pc d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_pc_sd_bits : forall (d : DS) x, d_pc (sd_bits d x) = d_pc d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_h_sd_pc : forall (d : DS) x, d_h (sd_pc d x) = d_h d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_h_sd_nbits : forall (d : DS) x, d_h (sd_nbits d x) = d_h d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_h_sd_bits : forall (d : DS) x, d_h (sd_bits d x) = d_h d. Proof. intros d x; destruct d; reflexivity. Qed.

Lemma d_live_sd_pc : forall (d : DS) x, d_live (sd_pc d x) = d_live d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_live_sd_nbits : forall (d : DS) x, d_live (sd_nbits d x) = d_live d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_live_sd_bits : forall (d : DS) x, d_live (sd_bits d x) = d_live d. Proof. intros d x; destruct d; reflexivity. Qed.

Lemma u16_fun_eq : forall fe P pc,
  u16_fun fe P pc = (fst (obyte fe P pc) + 256 * fst (obyte fe P (snd (obyte fe P pc))), snd (obyte fe P (snd (obyte fe P pc)))).
Proof. intros fe P pc. unfold u16_fun. destruct (obyte fe P pc) as [a p1]. cbn [fst snd]. destruct (obyte fe P p1) as [b p2]. reflexivity. Qed.
Lemma rd5_eq : forall fe P pc,
  let o1 := obyte fe P pc in let o2 := obyte fe P (snd o1) in let o3 := obyte fe P (snd o2) in let o4 := obyte fe P (snd o3) in let o5 := obyte fe P (snd o4) in
  rd5 fe P pc = (fst o1, fst o2, fst o3, fst o4, fst o5, snd o5).
Proof.
  intros fe P pc. cbv zeta. unfold rd5.
  destruct (obyte fe P pc) as [a1 p1]. cbn [fst snd]. destruct (obyte fe P p1) as [a2 p2]. cbn [fst snd]. destruct (obyte fe P p2) as [a3 p3]. cbn [fst snd].
  destruct (obyte fe P p3) as [a4 p4]. cbn [fst snd]. destruct (obyte fe P p4) as [a5 p5]. reflexivity.
Qed.

(** equations kept out of [lia]'s sight (its zify pass explodes on the arm's chain of [mod] definitions) *)
Definition boxed (P : Prop) : Prop := P.

Lemma b2z_odd_mod2 : forall b, Z.b2z (Z.odd b) = b mod 2.
Proof. intros b. rewrite Zmod_odd. destruct (Z.odd b); reflexivity. Qed.


Section FrMut4.
  Context {rc : runConstT}.
  (** the client's view through the allocator ([rheap_pres] at sp = SPF) *)
  Lemma presP_of_rheap_pres : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> rheap_pres (ac_lb F ++ L) (ac_sp F) m m' -> presP F W m m'.
  Proof.
    intros F st L m m' W HP PR a Ha HC. apply PR; [exact Ha|]. unfold rclient_addr.
    unfold pclient, plib_w, PRELRO_LO, GLOBALS_TOP in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right| right; left].
    - destruct HC as (b & Hb & Hr). exists b. split; [apply in_or_app; left; exact Hb| exact Hr].
    - split; [lia|]. intros R. apply NU. right. left. exact R.
  Qed.

  Lemma lengthN_zfirstn : forall n (src : list Z), 0 <= n <= zlength src -> lengthN (zfirstn n src) = Z.to_N n.
  Proof. intros n src H. unfold zfirstn, zlength in *. rewrite KitFacts.lengthN_length, length_firstn. lia. Qed.
End FrMut4.
