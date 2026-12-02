(*                          (api r2         , ASan pin          =                            , lps         ;                        ,
             's assignment       ): D17b/DUA/Tr2/Pf/A_Vchk_lib.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Pf.A_Vchk_lib,
   the ASan twin of                                  helpers the A_V rows (A_V1_HEAD .. A_V6_SUB6, A_S06_VOP) share.
   - [vsregsA] / [jregsA_vs]: the VM frame's register file, A_SegBase.jregsA (target_run+0x56cc's file) with sp free (the
     VM lines' calls with stacked words run at sp = s1 - 16) and the frame values as numbers (GP gp, SPE s0, SP sp, S1 s1,
     S7 s7 = the fake frame's shadow, S8 s8 = FB + 160, V s10; s9 = V + 576, s11 = V + 192; s6 the shadow base; s2 .. s5
     free); [jregsA_vs] ties it to jregsA by reflexivity (lregsA = jregsA with s5 = 1: A_SegBase.jregsA_l).
   - image-free helpers of the image-dependent 11-15 modules (        D17b/DUA/Sp, replay count 0) that r2 does not build,
     under their 11-15 names: liveA_hit / liveA_count / liveA_count_range (A_tr_V2A.v:72-77), obj_closeA / wz_modV
     (A_tr_V3A.v:49, :54), snez_liveA (A_tr_V4A.v:44).
   v2 adds the 11-15 VM frame files' image-free monadic and cell helpers (see the v2 section); v3 the VM lines' pure facts
   (string lengths, the serializer's close, a note's D-state, the live count, stacked words; see the v3 section); v4
   implMDA_modify_bindU0 (A_fr_U0p.v:79, for               's A_Vfr_lib); v5 the reads' pure facts u32_fun_u16V,
   u32_fun_inV, neqb_zV (A_fr_V1A.v, for              ; the ArmKitM2A-level reads are in A_Vchk_lib2).
   Definitions and lemmas only; no Section hypothesis. Symbol plus offset only (no address appears). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import String.   (* the " trunc" literal; before List, so that [length] stays the list one *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u32 H_u16.   (* v5: Require only, used qualified (they load DUImg) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DriverD DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* LAST: jregsA *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).

(** ** the live count (11-15 A_tr_V2A.v:72-77) *)
Definition liveA_hit (kind : Z) (e : Z * Z * Z) : bool :=
  let '(k, _, _) := e in negb (k =? 0) && ((kind =? 0) || (k =? kind)).
Fixpoint liveA_count (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | e :: hs' => (if liveA_hit kind e then 1 else 0) + liveA_count kind hs' end.
Lemma liveA_count_range : forall kind hs, 0 <= liveA_count kind hs <= Z.of_nat (length hs).
Proof. induction hs as [|e hs IH]; cbn [liveA_count length]; [lia|]. destruct (liveA_hit kind e); lia. Qed.

(** ** the close of S.h: (h ^ trunc) * the FNV prime (11-15 A_tr_V3A.v:49, :54) *)
Definition obj_closeA (h t : Z) : Z := (Z.lxor h t * 1099511628211) mod 2^64.
Lemma wz_modV : forall x, Z_to_bv 64 (x mod 2^64) = Z_to_bv 64 x.
Proof.
  intros x. rewrite <- (Z_to_bv_land64 x). f_equal. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

(** ** the     's count step: snez of a kind word (11-15 A_tr_V4A.v:44) *)
Lemma snez_liveA : forall hk, 0 <= hk -> Z.b2z (0 <? hk) = (if liveA_hit 0 (hk, 0, 0) then 1 else 0).
Proof. intros hk H. unfold liveA_hit. destruct (Z.ltb_spec 0 hk); destruct (Z.eqb_spec hk 0); cbn; lia. Qed.

(** ** the VM frame's register file (see the header) *)
Definition vsregsA (GP SPE SP S1 S7 S8 V : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz SP) (wz GP) (wz RATP_A) x5 x6 x7 (wz SPE) (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 (wz SHB) (wz S7) (wz S8) (wz (V + 576)) (wz V) (wz (V + 192)) x28 x29 x30 x31.

Lemma jregsA_vs : forall {rc : runConstT} F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31,
  jregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31
  = vsregsA (ac_gp F) SPE (ac_s1 F) (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
      x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31.
Proof. reflexivity. Qed.

(** lregsA (a VM piece's entry file) is vsregsA with sp = s1 and s5 = 1 *)
Lemma lregsA_vs : forall {rc : runConstT} F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31,
  lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31
  = vsregsA (ac_gp F) SPE (ac_s1 F) (ac_s1 F) (shadow_of (ac_fr F)) (ac_fr F + 160) (V_A F)
      x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 1) x28 x29 x30 x31.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(** ** v2: the 11-15 VM frame files' image-free monadic and cell helpers, under their 11-15 names (        D17b/DUA/Sp:
    A_fr_V0A.v:69-130 rw_cells_skipV / rw_cells_takeV / implMDA_pure_bindV / implMDA_post_evtV / implMDA_bindDV /
    implMDA_bind_retV / implMDA_bind_assocV, A_fr_U0p.v:70 implMDA_bind_evalA, A_fr_V1A.v:123-126 fst_pairV / snd_pairV,
    A_fr_V0A.v:237 note_s1_premsA). The A_V rows and A_S06_VOP import them from here (one copy). *)
(* ------------------------------------------------------------------ *)
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

(** one slot cell out of a list (A_fr_V0A.v:69, :75) *)
Lemma rw_cells_skipV : forall `{rc : runConstT} m A cs k, rw_cells psegs m A cs ->
  rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) (skipn k cs).
Proof.
  intros rc m A cs k H. rewrite <- (firstn_skipn k cs) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj2 H).
Qed.
Lemma rw_cells_takeV : forall `{rc : runConstT} m A cs k, rw_cells psegs m A cs -> rw_cells psegs m A (firstn k cs).
Proof.
  intros rc m A cs k H. rewrite <- (firstn_skipn k cs) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj1 H).
Qed.

(** the pair projections, as lemmas (A_fr_V1A.v:123-126: a conversion over the u64 read unfolds it, a rewrite does not) *)
Lemma fst_pairV : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_pairV : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.

Section PureV.
  Context {rc : runConstT}.

  (** a pure MD step evaluated: continue with its value (A_fr_U0p.v:70) *)
  Lemma implMDA_bind_evalA : forall {A B} RNG (m0 : MD PStateA aptrA DslZlib.zt DslZlib.zobj A)
      (k : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = Monad.mret (a, d') st -> ImplA.implMDA RNG (k a d') st Q ms -> ImplA.implMDA RNG (bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H. unfold ImplA.implMDA, bindD, Monad.mbind in *. rewrite E.
    cbn [Monad.mret ebind fst snd]. exact H.
  Qed.

  (** a pure head (A_fr_V0A.v:84) *)
  Lemma implMDA_pure_bindV : forall {A B} RNG (f : DS -> A * DS) (k : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B)
      (d : DS) s Q ms,
    ImplA.implMDA RNG (k (fst (f d)) (snd (f d))) s Q ms -> ImplA.implMDA RNG (bindD (pureD f) k d) s Q ms.
  Proof.
    intros A B RNG f k d s Q ms H.
    eapply (implMDA_bind_evalA RNG (pureD f) k d (fst (f d)) (snd (f d)) s); [| exact H].
    unfold pureD, Monad.mret. destruct (f d) as [a d']. reflexivity.
  Qed.

  (** a callee's post continued by more machine steps (A_fr_V0A.v:94) *)
  Lemma implMDA_post_evtV : forall {A} RNG (c : Monad.M PStateA A) s (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    ImplA.implMDA RNG c s Q' ms ->
    (forall a s' RNG' ms', Q' a s' RNG' ms' -> ExecF.evtF psegs RNG' (Q a s' RNG') ms') ->
    ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q Q' ms H HQ. unfold ImplA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.SysStepF.implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
  Qed.

  (** a D-level bind (A_fr_V0A.v:105) *)
  Lemma implMDA_bindDV : forall {A B} RNG (ma : MD PStateA aptrA DslZlib.zt DslZlib.zobj A)
      (f : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    ImplA.implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> ImplA.implMDA RNG' (f a d') s' Q ms') ->
    ImplA.implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply ImplAKit.implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

  (** v4 (              's request       ): a modify step, then the rest (A_fr_U0p.v:79) *)
  Lemma implMDA_modify_bindU0 : forall {B} RNG (f : DS -> DS) (k : unit -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B)
      (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt (f d)) s Q ms -> ImplA.implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H.
    unfold bindD, DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  (** a bind on a returned value (A_fr_V0A.v:117) *)
  Lemma implMDA_bind_retV : forall {A B} RNG (a : A) (k : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k a d) s Q ms -> ImplA.implMDA RNG (bindD (DslPrimD.ret a) k d) s Q ms.
  Proof. intros A B RNG a k d s Q ms H. exact H. Qed.

  (** D-level binds re-associated (A_fr_V0A.v:122) *)
  Lemma implMDA_bind_assocV : forall {A B C} RNG (m0 : MD PStateA aptrA DslZlib.zt DslZlib.zobj A)
      (g : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (f : B -> MD PStateA aptrA DslZlib.zt DslZlib.zobj C) (d : DS) s Q ms,
    ImplA.implMDA RNG (bindD m0 (fun a => bindD (g a) f) d) s Q ms -> ImplA.implMDA RNG (bindD (bindD m0 g) f d) s Q ms.
  Proof.
    intros A B C RNG m0 g f d s Q ms H. unfold ImplA.implMDA, bindD, Monad.mbind, ebind in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.MonadF.implF_bind_assoc.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.MonadF.implF_bind_cong; [| exact H].
    intros [|[[a d'] s']] RNG' ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
  Qed.

  (** the four stack premises of a note called at the frame base with no stacked word (A_fr_V0A.v:237) *)
  Lemma note_s1_premsA : forall F K SPE (m : mem), spctx_okA F K SPE ->
    ac_sp F - ARM_STACK_A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A <= ac_s1 F
    /\ ac_s1 F + 8 * zlength (@nil word) <= ac_s1 F
    /\ ac_s1 F mod 16 = 0 /\ bytes_at psegs m (ac_s1 F) (u64s []).
  Proof.
    intros F K SPE m SP.
    pose proof SP as (AOK & _ & ESP & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    unfold A_TRF_SIZE in ESP.
    split; [clear - ESP; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A; lia|].
    split; [unfold zlength; cbn [length]; lia|].
    split; [clear - A32 ESP; Z.div_mod_to_equations; lia|].
    cbn [u64s]. split; [clear - ALS ALO AL ESP; unfold ARM_STACK_A in *; lia|].
    split; [cbn [length Z.of_nat]; clear - AAB AB47 ESP; lia|]. intros i Hi. cbn in Hi. clear - Hi. lia.
  Qed.
End PureV.

(* ------------------------------------------------------------------ *)
(** ** v3: the VM lines' pure facts, under their 11-15 names (        D17b/DUA/Sp: A_fr_U0p.v:55-65 udigits_aux_lenU0 /
    udecZ_lenU0; A_fr_V1A.v:77-91 hex_aux_lenV / hex16_lenV / sdecZ_lenV / pf_staticV; A_fr_V2A.v:74-118 stk2_bytesA /
    stk_rw_joinA / ser_trA / ser_close_eqA / ser_acc_lengthA / fnv64_rangeA, :152 sfx_staticV, :188 ser_refusesA,
    :1011-1029 vnote_out_bytesA / vnote_keepsA / liveA0_rel (hp a binder here), :1085 stk1_bytesA) *)
(* ------------------------------------------------------------------ *)
Lemma udigits_aux_lenU0 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lenU0 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lenU0 23 (v / 10)). lia.
Qed.
Lemma hex_aux_lenV : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lenV : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lenV. reflexivity. Qed.
Lemma sdecZ_lenV : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof.
  intros v. unfold sdecZ. pose proof (udecZ_lenU0 (- v)). pose proof (udecZ_lenU0 v).
  destruct (v <? 0); cbn [length]; lia.
Qed.

(** the pass / FAIL argument of a want/got line: its slot holds dsl.c's .str.7 / .str.8 *)
Lemma pf_staticV : forall ok : bool,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.strs_hasA
    (bv_unsigned (Z_to_bv 64 (if ok then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8)))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.
(** the suffix argument of the      / obj lines: its slot holds target_run's .str.28 ("") / .str.27 (" trunc") *)
Lemma sfx_staticV : forall b : bool,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.strs_hasA
    (bv_unsigned (Z_to_bv 64 (if (if b then 0 else 1) =? 0 then AddrA.d___str__28 else AddrA.d___str__27)))
    (if negb b then DslBytes.s " trunc" else []) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** stacked words as the note site reads them *)
Lemma stk1_bytesA : forall `{rc : runConstT} m A w cs, rw_cells psegs m A (C8 w :: cs) -> bytes_at psegs m A (u64s [w]).
Proof. intros rc m A w cs H. destruct (rw_cells_takeV m _ _ 1 H) as [[_ B] _]. exact B. Qed.
Lemma stk2_bytesA : forall `{rc : runConstT} m A w0 w1,
  rw_cells psegs m A [C8 (Z_to_bv 64 w0); C8 (Z_to_bv 64 w1)] -> bytes_at psegs m A (u64s [Z_to_bv 64 w0; Z_to_bv 64 w1]).
Proof. intros rc m A w0 w1 [[_ B] _]. exact B. Qed.
(** the stack fact below some cells, extended over them *)
Lemma stk_rw_joinA : forall `{rc : runConstT} m lo A cs, stk psegs m lo A -> rw_cells psegs m A cs ->
  stk psegs m lo (A + Z.of_nat (cells_size cs)).
Proof.
  intros rc m lo A cs (T0 & T1 & T2) [[Hwf (B0 & B1 & B2)] (W0 & W1 & W2)].
  rewrite cells_bytes_length in B1 by exact Hwf.
  split; [exact T0|]. split; [exact W1|]. intros a Ha.
  destruct (Z_lt_le_dec a A) as [LT|GE]; [apply T2; lia|].
  split; [replace a with (A + (a - A)) by lia; apply W2; lia|].
  assert (LB : (Z.to_nat (a - A) < Datatypes.length (cells_bytes cs))%nat) by (rewrite cells_bytes_length by exact Hwf; lia).
  pose proof (B2 _ LB) as B. rewrite Z2Nat.id in B by lia. replace (A + (a - A)) with a in B by lia.
  destruct (nth_error (cells_bytes cs) (Z.to_nat (a - A))) as [bb|] eqn:NE.
  - exists bb. exact B.
  - apply nth_error_None in NE. lia.
Qed.

(** ser_close, opened (never [change] / [cbn] a term holding [Z.to_nat 4194304]) *)
Definition ser_trA (stream : list Z) : Z := if zlength stream <=? 4194304 then 0 else 1.
Lemma ser_close_eqA : forall (stream : list Z),
  sr_n (ser_close Lz stream) = lengthN (@firstn Z (Z.to_nat 4194304) stream)
  /\ sr_h (ser_close Lz stream) = obj_closeA (fnv64 (@firstn Z (Z.to_nat 4194304) stream)) (ser_trA stream)
  /\ sr_trunc (ser_close Lz stream) = negb (zlength stream <=? 4194304).
Proof.
  intros stream. unfold ser_close, ser_trA. rewrite lsplitN_firstn_skipn. cbn [DSL_SER_MAX Lz].
  replace (N.to_nat 4194304) with (Z.to_nat 4194304) by lia.
  assert (T : match @skipn Z (Z.to_nat 4194304) stream with [] => false | _ :: _ => true end = negb (zlength stream <=? 4194304)).
  { unfold zlength. pose proof (length_skipn (Z.to_nat 4194304) stream) as L.
    destruct (skipn (Z.to_nat 4194304) stream) as [|x l] eqn:E; cbn [Datatypes.length] in L;
      destruct (Z.leb_spec (Z.of_nat (Datatypes.length stream)) 4194304); try reflexivity; exfalso; lia. }
  cbn [sr_n sr_h sr_trunc]. unfold DslBytes.byte in *. rewrite T. split; [reflexivity|]. split; [| reflexivity].
  unfold obj_closeA. rewrite fnv_step_spec. unfold fnv_prime, DslBytes.two64.
  destruct (zlength stream <=? 4194304); cbn [negb]; reflexivity.
Qed.
Lemma ser_acc_lengthA : forall (stream : list Z),
  zlength (@firstn Z (Z.to_nat 4194304) stream) <= 4194304 /\ zlength (@firstn Z (Z.to_nat 4194304) stream) <= zlength stream.
Proof. intros stream. unfold zlength. rewrite length_firstn. lia. Qed.
Lemma fnv64_rangeA : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_range. unfold fnv_basis. lia. Qed.
(** the serializer's model refuses only a K_DEF stream where patch 13's window check fires *)
Definition ser_refusesA (o : DslZlib.zobj) : bool :=
  match o with DslZlib.ZO_def _ ds => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.dslp_win13 ds | _ => false end.

(** a VM line's note: what it changes of the D-state *)
Lemma vnote_out_bytesA : forall l (d : DS),
  d_out_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA false l d) = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA.
  destruct (d_terse d); [| destruct (262144 <? _)]; reflexivity.
Qed.
Lemma vnote_keepsA : forall l (d : DS), let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA false l d in
  d_live d' = d_live d /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_blocks d' = d_blocks d /\ d_alloc_n d' = d_alloc_n d
  /\ d_n_fail d' = d_n_fail d.
Proof.
  intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA. cbv zeta.
  destruct (d_terse d); [| destruct (262144 <? _)]; repeat split.
Qed.

(** the      state line's live count (11-15: [hp] a Section variable) *)
Lemma liveA0_rel : forall (hp : option DslZlib.zobj -> Z -> Prop) (hs : list (handle DslZlib.zobj)) cs,
  hs_rel hp hs cs -> Z.of_N (count_live hs) = liveA_count 0 cs.
Proof.
  intros hp. unfold count_live. induction hs as [|e hs IH]; intros [|[[k p] n] cs] HR; cbn [hs_rel] in HR; try contradiction.
  - reflexivity.
  - destruct HR as [HR1 HR']. cbn in HR1. destruct HR1 as (Ek & _ & _ & En).
    specialize (IH cs HR'). rewrite stdpp.list_basics.list.filter_cons. cbn [liveA_count]. subst k. unfold liveA_hit.
    rewrite lengthN_length in IH |- *. destruct (h_kind e =? 0); cbn [negb andb orb Z.eqb].
    + destruct (decide (Is_true false)) as [HFF|?]; [destruct HFF|]. lia.
    + destruct (decide (Is_true true)) as [?|NE]; [| exfalso; apply NE; exact I]. cbn [length]. lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** v5 (             's request       ): the VM reads' pure facts, under their 11-15 names (        D17b/DUA/Sp/A_fr_V1A.v
    l.109 u32_fun_u16V, l.136 u32_fun_inV, l.183 neqb_zV). U_u32 / H_u16 (the 11-15 U32 / HU) are used fully qualified.
    The reads over ArmKitM2A (u32f_inV, u32f_at_pcV, u8f_at_pcV, u64f_*V, u64_simA) go in D17b/DUA/Tr2/Pf/A_Vchk_lib2 *)
(* ------------------------------------------------------------------ *)
(** a u32 read as two u16 reads *)
Lemma u32_fun_u16V : forall fe P pc,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_fun fe P pc
  = (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe P pc)
     + 65536 * fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe P
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe P pc))),
     snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe P
            (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe P pc)))).
Proof.
  intros fe P pc.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_fun, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.obyte fe P pc) as [a p1]. cbn [fst snd].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.obyte fe P p1) as [b p2]. cbn [fst snd].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.obyte fe P p2) as [c p3]. cbn [fst snd].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.obyte fe P p3) as [e p4]. cbn [fst snd].
  f_equal. lia.
Qed.
(** an in-frame u32 read (pc + 4 <= fe): the four bytes, the cursor 4 on *)
Lemma u32_fun_inV : forall fe P pc, 0 <= pc -> pc + 4 <= fe ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_fun fe P pc
  = (zbyte_at P pc + 256 * zbyte_at P (pc + 1) + 65536 * zbyte_at P (pc + 2) + 16777216 * zbyte_at P (pc + 3), pc + 4).
Proof.
  intros fe P pc H0 H4.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_fun, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.obyte.
  rewrite (proj2 (Z.ltb_lt pc fe)) by lia. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_lt (pc + 1) fe)) by lia. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1) fe)) by lia. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_lt (pc + 1 + 1 + 1) fe)) by lia. cbv beta iota zeta.
  replace (pc + 1 + 1 + 1 + 1) with (pc + 4) by lia. replace (pc + 1 + 1 + 1) with (pc + 3) by lia.
  replace (pc + 1 + 1) with (pc + 2) by lia. reflexivity.
Qed.
(** a slot index read as a word against an N counter *)
Lemma neqb_zV : forall w (n : N), 0 <= w -> (Z.to_N w =? n)%N = (Z.of_N n =? w).
Proof.
  intros w n W. destruct (N.eqb_spec (Z.to_N w) n) as [E|E]; destruct (Z.eqb_spec (Z.of_N n) w) as [E'|E']; try reflexivity; lia.
Qed.
