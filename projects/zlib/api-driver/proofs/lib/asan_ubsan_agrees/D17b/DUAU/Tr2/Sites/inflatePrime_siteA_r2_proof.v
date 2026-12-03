(*                      (                                                  ;                         "PROOF OWNER: you, as a
   piece of AU_A19"): PROOF of the AU site                                          (         ,         ).
   Tree path D17b/DUAU/Tr2/Sites/inflatePrime_siteA_r2_proof.v.
   Route:          's AU site proof sites/au/deflateTune_siteA_r2_proof.v (        ; the form my statement follows, the same
   kind of site: a pure library call on a slot's stream, then the slot re-filed), carried to the inflate side:
   - the call by IPR :                                  (the placed AU call law of inflatePrime, A_irwStmt's pure-call form
     zi_preA / zi_apartA / zi_fpA / zi_retA), from sp = ac_sp F with its free stack [ac_lo F, ac_sp F) (callpreI: the slot's
     stream and the call's premises, as callpre5 with the inflate predicates; the footprint as             's
     sites/au/inflateMark_siteA_r2_proof does it, A_ksiteA.blk_factsK);
   - the frame and the heap through the call: callframeI / callheapI = callframe5 / callheap5 word for word (    copies);
              's cells by                     (=                   );
   - the slot re-filed at hn by REFILE_S :                                 (             ; proved by the placed
     Sp/A_refileIA.refile_infSA): inflatePrime keeps the stream's blocks, CARS and the header id (iprime_fieldsI:
     inflatePrime_m changes only is_hold / is_bits; CAR by spec/zmodel InflateCarrier.car_prime, CARt by
     InflateCarT.prime_ctq / InflateCarReq.cart_ctq), as the DU twin's proof (                                             ,
     iprime_ikp) uses the same field facts.
   Section hypotheses (deflateTune_siteA_r2_proof's three, carried): REFILE_S, IPR, SREP_IA (the representation's inflate
   streams are ZiRepA's; an instance with srep_infA := ZiRepA.srep_infA gives it by iff_refl).
   The theorem is at LibRepA.librepA srep_defA srep_infA trepA tfpA, hp / AI / glob_shzA free. Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateCarReq InflateCarrier InflateCarT.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA CalleeF6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_ksiteA LibRepAP A_refileIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA A_irwStmt A_iprwStmt A_primeStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import inflatePrime_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** inflatePrime_m changes only is_hold / is_bits (the DU twin's iprime_ikp, wider) *)
Lemma iprime_fieldsI : forall s bits value s' rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflatePrime_m s bits value = (s', rc) ->
  is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_head s' = is_head s
  /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s /\ is_wrap s' = is_wrap s /\ is_flags s' = is_flags s.
Proof.
  intros s bits value s' rc E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflatePrime_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.inflateStateCheck s); [injection E as <- _; repeat split|].
  destruct (bits =? 0); [injection E as <- _; repeat split|].
  destruct (bits <? 0); [injection E as <- _; repeat split|].
  destruct (_ || _); injection E as <- _; repeat split.
Qed.

Lemma iprime_blksI : forall s bits value s' rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflatePrime_m s bits value = (s', rc) ->
  inf_blksA s' = inf_blksA s.
Proof.
  intros s bits value s' rc E. destruct (iprime_fieldsI _ _ _ _ _ E) as (E1 & E2 & _).
  unfold inf_blksA. rewrite E1, E2. reflexivity.
Qed.

Lemma iprime_carsI : forall s bits value s' rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflatePrime_m s bits value = (s', rc) ->
  CARS s -> CARS s'.
Proof.
  intros s bits value s' rc E (C & Q & W).
  destruct (iprime_fieldsI _ _ _ _ _ E) as (_ & _ & _ & R1 & R2 & R3 & R4).
  split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarrier.car_prime _ _ _ _ _ E C)|].
  split.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq in *. rewrite R1, R2. exact Q.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw in *. rewrite R2, R3, R4.
    destruct W as (W1 & W2 & W3 & W4). split; [exact W1|]. split; [exact W2|]. split; [exact W3|].
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.cart_ctq _ _
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarT.prime_ctq _ _ _ _ _ E) W4).
Qed.

(** a payload arena block is an arena block (deflateTune_siteA_r2_proof.pay_arena_InA5) *)
Lemma pay_arena_InI : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

(** deflateTune_siteA_r2_proof.outside_app5 *)
Lemma outside_appI : forall W1 W2 x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W1 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W2 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (W1 ++ W2) x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; cbn [app outside] in *; [exact H2| split; [exact (proj1 H1)| exact (IH _ _ (proj2 H1) H2)]]. Qed.

(** deflateTune_siteA_r2_proof.blk_ivlsA5 at A_irwStmt.blk_ivlsIA *)
Lemma blk_ivlsI : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

(** deflateTune_siteA_r2_proof.wd_disjoint_from_above /                    *)
Lemma wd_disjoint_from_aboveI : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B ->
  disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

Lemma wd_aef_cells_munchI : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrAU.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (wd_disjoint_from_aboveI W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (wd_disjoint_from_aboveI W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (wd_disjoint_from_aboveI W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (wd_disjoint_from_aboveI W _ _ _ FW)].
  match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end. lia.
Qed.

Section IPrimeSiteAProof.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).

  (** the slot's re-file after an in-place inflate-family call keeping its blocks (             ; A_refileIA.refile_infSA) *)
  Hypothesis REFILE_S : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.refile_infSA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  (** the call (Zi/A_iprwStmt.inflatePrime_stmtA); the library's inflate streams are ZiRepA's *)
  Hypothesis IPR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iprwStmt.inflatePrime_stmtA.
  Hypothesis SREP_IA : forall m L HA pv z st,
    srep_infA m L HA pv z st <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st.

  (** a whole library call on a K_INF slot with its free stack [lo, sp) (deflateTune_siteA_r2_proof.callpre5, inflate side) *)
  Lemma callpreI : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ist hn pv lo sp STK (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    librepAx srep_defA srep_infA trepA tfpA m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> ac_sp F - ARM_STACK_A + STK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z ist
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_preA m lo (wz sp) ra fc STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist lo (wz sp)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_fpA RNG m (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist (wz sp) STK
    /\ (exists bi, In bi (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr bi + 16 /\ 16 + 112 <= ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ist hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InI; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (inf_blksA ist) -> bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact (proj1 (SREP_IA _ _ _ _ _ _) SRD)|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegs m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsI. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_fpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_strm_fpA.
      rewrite unsigned_lit by lia.
      split; [exact FIMG|]. split; [exact FIMGS|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    exact ILA.
  Qed.

  (** deflateTune_siteA_r2_proof.callframe5, word for word *)
  Lemma callframeI : forall F RNG s LA LBL m m' (X : Z -> Prop) (W : list (Z * Z)) lo sp,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    munch (W ++ [(lo, sp)]) m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> X a) W -> ac_lo F <= lo -> sp <= ac_sp F ->
    forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
  Proof.
    intros F RNG s LA LBL m m' X W lo sp AOK HP MU WM FW LO1 SPS a Ha HC NX.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    split; [| intros Y; exact (WM _ Y)].
    apply MU. rewrite Mem.wa_unsigned by lia. apply outside_appI.
    - clear - FW NX. induction FW as [|[l h] W' H1 _ IH]; cbn [outside]; [exact I|].
      split; [intros R; exact (NX (H1 a R))| exact IH].
    - cbn [outside]. split; [| exact I]. intros R.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr in HC.
      destruct HC as [H|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      + lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in *. lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (_ & _ & X1).
        lia.
      + assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X1|[(iv & Hiv & Hr)|(cls & FA & fn & Hin & Hr)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (X1 & _ & X2).
            cbn in X1, X2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in R.
        rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R. unfold HIGHMEM_LO in *.
        clear - R A47 ALO AL LO1. Z.div_mod_to_equations. lia.
  Qed.

  (** deflateTune_siteA_r2_proof.callheap5, word for word *)
  Lemma callheapI : forall F RNG s LA LBL m m' (W : list (Z * Z)) lo sp,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    munch (W ++ [(lo, sp)]) m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ab3_addr b <= fst iv /\ snd iv <= ab3_addr b + ab3_size b) W ->
    ac_lo F <= lo <= sp -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m'.
  Proof.
    intros F RNG s LA LBL m m' W lo sp AOK HP MU WM FW LO1 SPS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
    apply Forall_app. split.
    - eapply Forall_impl; [| exact FW]. intros [l h] (b & Hb & B1 & B2). cbn [fst snd] in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range. right; left.
      exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; right; exact Hb|].
      destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - constructor; [| constructor]. cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range. left. left. unfold ARM_STACK_A in *. lia.
  Qed.

  (** THE SITE: inflatePrime from sp = ac_sp F, its free stack [ac_lo F, ac_sp F), then the slot re-filed at hn *)
  Theorem inflatePrime_siteA_r2_proof : inflatePrime_siteA_r2_stmt LIB hp AI glob_shzA.
  Proof.
    intros F RNG d s m c slot z ist hnv bits value
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MC DI SLT NTH BR VR SZ0 RA FC.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (pv := nthN slot (pws c) 0).
    (* ---- the slot's stream at m, and what the call asks of it (callpreI) ---- *)
    destruct (callpreI F RNG d s m c LA LBL errv HA slot z ist hnv pv (ac_lo F) (ac_sp F)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iprwStmt.IPR_STACK_A x1 fc AOK FP MO LX SLT NTH eq_refl)
      as (SR & ZP & SA & ZF & (bi & Hbi & Epv & Hsz));
      [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iprwStmt.IPR_STACK_A; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iprwStmt.IPR_STACK_A, ARM_STACK_A in *; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iprwStmt.IPR_STACK_A, ARM_STACK_A in *; lia
      | lia | clear - A32; Z.div_mod_to_equations; lia | exact RA | exact FC | ].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EIP.
    (* ==== inflatePrime(s, bits, value) (IPR) ==== *)
    replace (wz A_INFLATEPRIME_r2) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_primeStmt.A_IPR)
      by (apply bv_eq; vm_compute; reflexivity).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (IPR RNG m (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA FR fc
                x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) pv bits value z ist);
        [ exact SR | exact ZP | exact SA | exact ZF | exact BR | exact VR ]. }
    cbv beta. intros ms9 PO9. rewrite EIP in PO9. cbv beta iota in PO9.
    destruct PO9 as (t0p & t1p & t2p & a1p & a2p & a3p & a4p & a5p & a6p & a7p & t3p & t4p & t5p & t6p & fc9 & m9
                     & -> & FRM9 & RCR9 & MUK9 & WMK9 & MI9 & RT9 & ST9 & SZ9 & SREP9).
    rewrite (MState.unsigned_lit (ac_sp F)) in MUK9, ST9, SZ9
      by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia).
    set (LK := bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) in *.
    (* ---- the call's write set: the z_stream, the stream's blocks, the free stack [ac_lo F, ac_sp F) ---- *)
    assert (BLKK : forall b blk, In b (inf_blksA ist) -> LK b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
    assert (BIL : In bi LA) by (apply pay_arena_InI; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP ltac:(apply in_or_app; right; apply in_or_app; left; exact BIL))
      as (BI1 & BI2 & BI3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BI1.
    assert (FWP : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.strm_XIA LK pv ist a)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA LK pv ist)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA. constructor.
      - intros a Ha. left. unfold fp_strmA. cbn [fst snd] in Ha. exact Ha.
      - apply blk_ivlsI. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
        split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (FWBP : Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ab3_addr b <= fst iv /\ snd iv <= ab3_addr b + ab3_size b)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA LK pv ist)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA. constructor.
      - exists bi. split; [apply in_or_app; left; exact BIL|]. cbn [fst snd]. lia.
      - apply blk_ivlsI. intros b blk Hb E. exists blk.
        split; [apply in_or_app; right; exact (BLKK b blk Hb E)| cbn [fst snd]; lia]. }
    assert (FWLP : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrAU.img_hi <= fst iv)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA LK pv ist)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA. constructor.
      - cbn [fst snd]. clear - BI1 BI3 Epv Hsz. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsI. intros b blk Hb E. cbn [fst snd].
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLKK b blk Hb E))) as (X1 & _ & X2).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in X1. clear - X1 X2. lia. }
    pose proof (callframeI F RNG s LA LBL m m9 _ _ (ac_lo F) (ac_sp F) AOK HP MUK9 WMK9 FWP
                  ltac:(lia) ltac:(lia)) as ZPC9.
    pose proof (callheapI F RNG s LA LBL m m9 _ (ac_lo F) (ac_sp F) AOK HP MUK9 WMK9 FWBP
                  ltac:(clear - ALS; unfold ARM_STACK_A in *; lia) ltac:(lia)) as HP9.
    assert (AEF9 : aef_cells psegs PAEF_BLOCK PAEF_EXT m9 d).
    { eapply (wd_aef_cells_munchI _ m m9 d AEF MUK9 WMK9).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWLP]; intros iv X; exact (proj2 X)|].
      constructor; [cbn [fst snd]; lia| constructor]. }
    (* ---- the slot re-filed at hnv (REFILE_S) ---- *)
    destruct (iprime_fieldsI _ _ _ _ _ EIP) as (_ & _ & EHD & _).
    destruct (REFILE_S F RNG d s m m9 c LA LBL errv HA slot z z ist ist' hnv pv (ac_sp F)
                AOK MO LX DI SLT NTH eq_refl
                ltac:(clear - ALS; unfold ARM_STACK_A in *; lia) ltac:(lia)
                ZPC9 HP9 AEF9 MI9 RT9 ST9 (proj2 (SREP_IA _ _ _ _ _ _) SREP9)
                (iprime_blksI _ _ _ _ _ EIP) (iprime_carsI _ _ _ _ _ EIP) (or_intror EHD))
      as (MO9 & PRK9 & DI9 & LX9).
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG _ s m9 c)
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO9)))) as MC9.
    (* ---- the post ---- *)
    unfold iprime_postA_r2. rewrite EIP. cbv beta iota zeta.
    exists t0p, t1p, t2p, a1p, a2p, a3p, a4p, a5p, a6p, a7p, t3p, t4p, t5p, t6p, FR, fc9, m9.
    split; [reflexivity|]. split; [exact FRM9|]. split; [exact RCR9|].
    split; [exact MC9|]. split; [exact DI9| exact PRK9].
  Qed.
End IPrimeSiteAProof.
