(*          (               )             RETARGET to the r2 ASan pin (api r2         , ASan         , lps         ) of
           D17b/DUA/Sp/A_zallocA.v (md5                                 ); names and statements kept (   (c)).
   Made by           's                     +              (       step 3), then by hand: the imports of ShzHeapA and A_u16
   (and the one qualified ShzHeapA name) point at their r2 twins D17b/DUA/Tr2/{ShzHeapA, A_u16}.
   Relabel rows (symbol + offset): A_ZALLOC_RA = dsl_zalloc+0x68 (r2 dsl_zalloc+0x64 is the jal to tramp_alloc_raw_malloc;
                   same 73 instructions, only the malloc trampoline renamed); the image window = AddrA.img_lo /
   AddrA.img_hi / (AddrA.img_hi - AddrA.img_lo), and by hand the decimal image top in the block-bound fact A0 (line
   `assert (A0 : AddrA.img_hi <= A)`,    ). 4194304 (the arena bound) and the shadow offset are not addresses. *)
(* reloc14 57b8d8b5c1078160368ff5d184cb6cbb *)
(*           (ASan family (c), r1           , proved): dsl_zalloc on the set-16 dsl ASan image in the footprint form
   (                     , a heap-calling action:                  ), the twin of               's dsl_zalloc_spec.
   The ASan body (asan/arm/dsl_zalloc-asan.dis, [a1115], 73 insns) checks V+184 / V+176 and the fresh block's first two
   words through the shadow, calls                      (= j __interceptor_trampoline_malloc = AMALLOC_SYM) and
   __asan_memset. The 65536 cap of DSL_BUF_MAX is hoisted into dsl_zalloc's callers on ASan, so n <= 65536 is a
   premise. The malloc call is made with s0 = V + 184: V lies in target_run's fake frame below the stack (the TL's
          option (A)), so the unwinder stops at once and the recorded trace is [AMALLOC_PC; [a1115]] (two al_U
   premises). malloc is AMalloc_iface.AI_malloc through D6A/ImplAKit.implMDA_amalloc; __asan_memset is mmap-port's
   D6A/CalleeF6a.asan_memset_run6aF (a Section hypothesis until its proof is laid); the runtime cells come back after
   malloc by D6A/RtCellsHeapA.rt_cellsA_heap. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA RtCellsHeapA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.   (* shr3_lit, vsh, fix0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import A_u16.                   (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_ZALLOC : Z := AddrA.f_dsl_zalloc.
(** the return address of dsl_zalloc's call into malloc: the unwinder's second frame *)
Definition A_ZALLOC_RA : Z := (AddrA.f_dsl_zalloc + 0x68).
(** dsl_zalloc's own frame (64) and malloc's stack below it *)
Definition ZALLOC_STACK_A : Z := 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation FKB c A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) A n).

(* ===================================================================== *)
(** ** Kit                                                                *)
(* ===================================================================== *)
Section Kit.
  Context {rc : runConstT}.

  (** a silent machine prefix inside an implMDA goal *)
  Lemma implMDA_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) s Q ms,
    evtF psegs RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q ms H. unfold implMDA in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'. Qed.

  Lemma implMDA_getD : forall {A} RNG (f : DS -> MD PStateA aptrA DslZlib.zt DslZlib.zobj A) (d : DS) s Q ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof.
    intros A RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma implMDA_retD : forall {A} RNG (a : A) (d : DS) s Q ms,
    evtF psegs RNG (Q (a, d) s RNG) ms -> implMDA RNG (DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold DslPrimD.ret, retD. apply implMDA_ret. exact H. Qed.

  Lemma implMDA_modify_ret : forall {B} RNG (f : DS -> DS) (b : B) (d : DS) s Q ms,
    evtF psegs RNG (Q (b, f d) s RNG) ms ->
    implMDA RNG (bindD (DslPrimD.modify f) (fun _ => DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B RNG f b d s Q ms H. unfold bindD, DslPrimD.modify, modifyD, DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. apply implMDA_ret. exact H.
  Qed.

  Lemma implMDA_liftP_bind : forall {A B} RNG (ma : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) (f : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B)
      (d : DS) s (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMDA RNG' (f a d) s' Q ms') ->
    implMDA RNG (bindD (liftP ma) f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD, liftP.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => snd p = d /\ Q1 (fst p) s' RNG' ms')).
    - eapply implMDA_bind; [exact H|]. intros a s' RNG' ms' HQ. apply implMDA_ret. apply evtF_done.
      split; [reflexivity| exact HQ].
    - intros [a d'] s' RNG' ms' [E HQ]. cbn [fst snd] in E, HQ |- *. subst d'. apply K. exact HQ.
  Qed.

  (** the unwinder's trace when the frame pointer lies below sp: it stops at once (u2's ADriver_iface.aunw_drv) *)
  Lemma aunw_low : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp < 2^47 ->
    In [PC; bv_unsigned ra] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    In [PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra [].
  Proof.
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 U1 R. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw.
    destruct (Z.lt_ge_cases (bv_unsigned sp + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L)) as [LT|GE].
    - left. split; [exact LT|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop; lia|].
      split; [cbn; lia|]. split; [exact U2| exact R].
    - right. split; [lia|]. split; [exact Hsp| exact U1].
  Qed.

  (** cells / read facts carried by a per-byte keep (RtCellsHeapA.rd_keep) *)
  Lemma rd_keep_eq : forall m m' x,
    m' (wa x) = m (wa x) -> (wview psegs m (wa x) <> None -> wview psegs m' (wa x) <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
  Proof. intros m m' x E W. split; [unfold mrd; rewrite E; reflexivity| exact W]. Qed.

  Lemma bytes_at_keep : forall m m' A bs,
    bytes_at psegs m A bs ->
    (forall i, (i < length bs)%nat -> mrd psegs m' (wa (A + Z.of_nat i)) = mrd psegs m (wa (A + Z.of_nat i))) ->
    bytes_at psegs m' A bs.
  Proof. intros m m' A bs (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite K by exact Hi. apply H. exact Hi. Qed.

  (** a franges agreement is a munch over the same ranges as intervals *)
  Fixpoint fr_ivs (F : list (Z * Z)) : list (Z * Z) :=
    match F with [] => [] | (s, l) :: F' => (s, s + l) :: fr_ivs F' end.
  Lemma agree_out_munch : forall F m m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' -> munch (fr_ivs F) m m'.
  Proof.
    intros F m m' H x Hx. apply H. clear H. induction F as [|[s l] F IH]; cbn in *; [tauto|].
    destruct Hx as [H1 H2]. intros [H3|H3]; [lia| exact (IH H2 H3)].
  Qed.

  (** memset's filled range as one zero chunk *)
  Lemma filled_cells : forall m A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.filled m A (A + n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) ->
    wr_at psegs m A n -> 0 <= A -> 0 <= n -> A + n <= 2^64 ->
    rw_cells psegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros m A n FL WR HA HN HAN. split; [split|].
    - cbn. split; [rewrite repeat_length; reflexivity| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact HA|]. split; [rewrite repeat_length; lia|].
      intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
      unfold mrd. rewrite FL; [reflexivity|]. rewrite wa_unsigned by lia. lia.
    - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact WR.
  Qed.

  (** the fresh zeroed block as header cells + payload chunk *)
  Lemma zero_block_splitA : forall m A n, 0 <= n ->
    rw_cells psegs m A [CB (Z.to_nat (16 + n)) (repeat (Z_to_bv 8 0) (Z.to_nat (16 + n)))] ->
    rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
    /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros m A n N0 H0.
    assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
                                    ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
    { eapply rw_cells_recast; [exact H0| | |].
      - cbn. repeat split; try reflexivity. apply repeat_length.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite <- !repeat_app. f_equal. lia.
      - cbn [cells_size csize app]. lia. }
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)) in R.
    destruct R as [R1 R2]. split; [exact R1|].
    cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
  Qed.

  (** a stack fact's bytes above the image are the memory's own: mapped *)
  Lemma stk_mapped : forall m lo hi a n,
    stk psegs m lo hi -> AddrA.img_hi <= lo -> lo <= a -> a + n <= hi ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m a n.
  Proof.
    intros m lo hi a n (S0 & S1 & S2) HI L1 L2 x Hx.
    destruct (S2 (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
    unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
    rewrite ref_mrd_overlay in Hb by lia. rewrite Hb. discriminate.
  Qed.

  (** two all-zero read facts over the same window, above the image: the bytes are equal *)
  Lemma zero_window_eq : forall m m' P len a,
    u8ro psegs m P (repeat (Z_to_bv 8 0) len) -> u8ro psegs m' P (repeat (Z_to_bv 8 0) len) ->
    P <= a < P + Z.of_nat len -> AddrA.img_hi <= P -> a < 2^64 -> m' (wa a) = m (wa a).
  Proof.
    intros m m' P len a (_ & _ & H) (_ & _ & H') Ha HI H64.
    assert (Hi : (Z.to_nat (a - P) < length (repeat (Z_to_bv 8 0) len))%nat) by (rewrite repeat_length; lia).
    specialize (H _ Hi). specialize (H' _ Hi). replace (P + Z.of_nat (Z.to_nat (a - P))) with a in H, H' by lia.
    rewrite ref_mrd_overlay in H, H' by (rewrite wa_unsigned by lia; lia). rewrite H, H'. reflexivity.
  Qed.

  Lemma cells_mapped : forall m A cs,
    rw_cells psegs m A cs -> AddrA.img_hi <= A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m A (Z.of_nat (cells_size cs)).
  Proof.
    intros m A cs ((WF & B0 & B1 & B) & _) HI x Hx.
    pose proof (cells_bytes_length cs WF) as BL.
    assert (Hi : (Z.to_nat (bv_unsigned x - A) < length (cells_bytes cs))%nat) by (rewrite BL; lia).
    specialize (B _ Hi). replace (A + Z.of_nat (Z.to_nat (bv_unsigned x - A))) with (bv_unsigned x) in B by lia.
    unfold wa in B. rewrite (Z_to_bv_bv_unsigned x) in B. rewrite ref_mrd_overlay in B by lia.
    destruct (nth_error_Some (cells_bytes cs) (Z.to_nat (bv_unsigned x - A))) as [_ NE].
    specialize (NE Hi). rewrite B. exact NE.
  Qed.
End Kit.

(*          r2 (    speed): lia with the hidden placement facts kept hidden; only if that fails (logged LIAB), lia with every
   hidden fact shown (the change is local: lia closes the goal) *)
Local Ltac liab := first [ lia | (idtac "LIAB"; unfold id in *; lia) ].

(* a byte outside what __asan_memset changed: the block, its stack window and that window's shadow (StackA.stk_out) *)
Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia;
  Z.div_mod_to_equations; liab.

(* a disjunctive placement fact, out of lia's sight and back: every lia the store tactic runs splits on each visible
   disjunction, so a walk shows only the ones its next store needs *)
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(* ===================================================================== *)
(** ** The contract                                                       *)
(* ===================================================================== *)
Section ZallocA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (** mmap-port's __asan_memset in the footprint form (D6A/CalleeF6a d87ed72e, frozen; discharged by
      D6A/AsanCalleeF6a.asan_memset_run6aF_ok) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** the D-state after a granted allocation of [t] bytes at model pointer [p] (DslPrimD.dsl_zalloc's update) *)
  Definition zgrantA (d : DS) (p : aptrA) (t : Z) : DS :=
    sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

  (** V inside a live fake frame of the heap's block list (target_run's class-5 frame) *)
  Definition v_in_fake (LB : list ablock) (vA : Z) : Prop :=
    exists c FA fn, In (FKB c FA fn) LB /\ FA <= vA /\ vA + VSIZE <= FA + fn.

  (** what the call keeps for its caller: every client address of the heap interface at the caller's sp, except V's
      arena / live fields [vA + 176, vA + 192) *)
  Definition zpresA (LB : list ablock) (sp vA : Z) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
      ~ (vA + 176 <= a < vA + 192) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

  (** what the caller gets back; [r] = (granted?, d') of the model *)
  Definition dsl_zalloc_postA (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (ra : word) (L : alayout) (sp vA n : Z) (v : vmc) (d : DS) (s : PStateA) (LB : list ablock) (lo : Z) (m : mem)
      (r : bool * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ psa_so s' = psa_so s
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' /\ shz0 psegs m' vA VSIZE /\ zpresA LB sp vA m m'
      /\ match r with
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = zgrantA d p (16 + n) /\ a0 = Z_to_bv 64 (A + 16)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n) /\ mv_live v + (16 + n) <= 4194304
             /\ AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m'
             /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n));
                                     CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena v A (mv_live v + (16 + n)))
             /\ rng RNG' A (16 + n)
             /\ rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (16 + n + 7))
         | (false, d') => 4194304 < mv_live v + (16 + n) /\ d' = d /\ a0 = Z_to_bv 64 0 /\ s' = s
             /\ AHEAPa L RNG' (psa_m s') LB m' /\ VAT psegs m' vA v
         end.

  (** every client address lies at/above sp or below the heap top *)
  Lemma client_lo : forall L RNG st LB m sp a,
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    sp <= a \/ a < ATOP.
  Proof.
    intros L RNG st LB m sp a HA HC. pose proof (@ATOP_lo rc) as ALO.
    destruct HC as [HC|[HC|[HC|HC]]].
    - left; lia.
    - right. destruct HC as (iv & Hin & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
    - right. destruct HC as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb) as (_ & _ & HB).
      lia.
    - right. destruct HC as (a' & Ha' & ->).
      assert (A47 : a' < 2 ^ 47).
      { destruct Ha' as [X|[(iv & Hin & Hr)|(c & A & k & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hin) as (_ & _ & HB).
          cbn in HB. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  (** a block new to the list is no client address of the old list below sp *)
  Lemma blk_not_client : forall L RNG st LB m p A k sp a,
    AHEAPa L RNG st (HB p A k :: LB) m -> A <= a < A + k -> a < sp ->
    ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a.
  Proof.
    intros L RNG st LB m p A k sp a HA Ha Hs HC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA (or_introl eq_refl))
      as (_ & (BK & B0 & BT & BM) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    destruct HC as [HC|[HC|[HC|HC]]].
    - lia.
    - destruct HC as (iv & Hin & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
      apply NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : HB p A k <> b) by (intros E; subst b; contradiction).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA
                    (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJ.
      lia.
    - destruct HC as (a' & Ha' & ->).
      assert (A47 : 0 <= a' < 2 ^ 47).
      { pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
        destruct Ha' as [X|[(iv & Hin & Hr)|(c & A' & k' & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA (or_intror Hin))
            as (HB0 & _ & HB).
          cbn in HB0, HB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      pose proof (@ATOP_hi rc) as AHI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Ha.
      rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha. Z.div_mod_to_equations. lia.
  Qed.

  (** the shadow of the 64-byte-aligned window around any part of a heap block is in the footprint: AI_block's
      page-aligned (RLO, RHI) holds the block with 64 bytes to spare on each side, and its shadow is in RNG *)
  Lemma win_shad_rng_blk : forall L RNG st LB m p A k P len,
    AHEAPa L RNG st LB m -> In (HB p A k) LB -> A <= P -> P + len <= A + k -> 0 <= len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (_ & BN0 & _ & _) & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & _)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng. eapply rng_sub; [exact RRW| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
      rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Lemma dsl_zalloc_specA : forall (RNG : footprint) (L : alayout) (sp vA n lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n <= 65536 ->
    AHEAPa L RNG (psa_m s) LB m -> v_in_fake LB vA -> amem_rng vA VSIZE ->
    mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - ZALLOC_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; A_ZALLOC_RA] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> shz0 psegs m vA VSIZE -> stk_shz0 psegs m sp ZALLOC_STACK_A ->
    (* the footprint: the stack from the run's floor to its top, the image, V and its shadow *)
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
         /\ dsl_zalloc_postA x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA n v d s LB lo m r s' RNG' ms')
      (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V WF AL LIVE LR NR HA VF VR MI ST LOA LOS SP16 STOP U2 U1 RV RT SZV SZS FSTK FIMG FV FVS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FB.
    unfold ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, VSIZE in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FB.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the store tactic's disjointness checks need sp's bounds stated against sp itself *)
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    assert (SPI : AddrA.img_hi + 4096 <= sp - 4160) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
    (* V's 81 shadow bytes, at its aligned base *)
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZV0.
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in VR; lia).
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVS : Z.shiftr vA 3 + SHB + 81 <= lo).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the model's head: getD, then the two caps *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply implMDA_getD.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    apply implMDA_prefix.
    vat_open V. unfold A_DSL_ZALLOC.
    (* add sp,-64 ; 7 saves *)
    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* auipc ; ld GOT ; ld s5 = shadow base ; mv s3,a0 ; addi s0,a0,184 ; srl s4 ; add s4 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* lbu shadow(V+184) ; bnez *)
    vsh vA 184 SV ESV. shz_rd SZV 23.
    zstep. zstep. if_false.
    (* ld live ; addi s1,a1,16 ; add ; lui 0x400 ; bgeu *)
    zstep. zstep. zstep. zstep. zstep.
    (* the frame stores hit the thread stack, a client range of the heap interface *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (HA1 : AHEAPa L RNG (psa_m s) LB m1)
        by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m m1 [(sp + -64, sp)] HA MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; lia) end.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    - (* the live cap is exceeded: NULL without calling malloc *)
      assert (LB2 : 4194304 < mv_live v + (16 + n))
        by (apply N2Z.inj_lt in LBIG; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia; cbn in LBIG; lia).
      brF_f K. clear K.
      apply evtF_done. cbv beta iota. apply implMDA_retD.
      (* li a0,0 ; j ; 7 loads ; addi sp ; ret *)
      zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl|].
      unfold dsl_zalloc_postA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [reflexivity|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG (psa_m s) LB mf)
          by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mf [(sp + -64, sp)] HA MU WM _);
              constructor; [|constructor]; cbn [fst snd]; left; left; lia) end.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|].
      split.
      { intros a Ha HC _. destruct (client_lo _ _ _ _ _ _ _ HA HC) as [HS|HS].
        - split; [apply MU; rewrite wa_unsigned by lia; cbn; split; [lia| exact I]| apply WM].
        - split; [apply MU; rewrite wa_unsigned by lia; cbn; split; [lia| exact I]| apply WM]. }
      split; [exact LB2|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HAf|]. vat_close. exact V.
    - (* the grant path *)
      assert (LOK2 : mv_live v + (16 + n) <= 4194304)
        by (apply N2Z.inj_le in LOK; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia; cbn in LOK; lia).
      brF_t K. clear K.
      (* mv a0,s1 ; jal                      ; [there] j __interceptor_trampoline_malloc *)
      zstep. zstep. zstep.
      apply evtF_done. cbv beta iota.
      replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia.
      clear GOT SHV.
      (* the shadow window of memset's stack, [sp - 4160, sp - 64): zero at entry, untouched by the frame stores *)
      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        assert (SZW1 : shz0 psegs m1 (sp - 4160) 4096)
          by (unfold stk_shz0 in SZS;
              pose proof (shz0_sub psegs m (sp - (64 + 4096)) (64 + 4096) (sp - 4160) 4096 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as W0;
              unfold shz0, u8ro in W0 |- *; eapply bytes_at_munch; [exact W0| exact MU|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; split; [|exact I];
              unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia;
              change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) end.
      (* malloc(16 + n), through the heap interface *)
      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        eapply (implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d s
                  (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                     match r with
                     | Some p => psa_so s' = psa_so s
                         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                              (Z_to_bv 64 A_ZALLOC_RA) (Z_to_bv 64 (sp + -64)) x3 (Z_to_bv 64 RATP_A)
                              (Z_to_bv 64 (vA + 184)) (Z_to_bv 64 (n + 16)) x18 (Z_to_bv 64 vA) (Z_to_bv 64 (SV + 23))
                              (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 F fc (psa_m s) LB (16 + n) lo m1 (psa_m s', Some p) RNG' ms'
                     | None => False
                     end)) end.
      { apply implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB (16 + n) lo [] RESV);
            rewrite ?unsigned_lit by (unfold A_ZALLOC_RA; lia);
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX, A_ZALLOC_RA,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
          all: first [ exact HA1 | exact MI | exact ST | exact RV | reflexivity | (f_equal; lia)
                     | (apply aunw_low; rewrite ?unsigned_lit by lia; [lia| lia| exact U2| exact U1| exact FSTK])
                     | (eapply rng_sub; [exact FSTK| lia| lia])
                     | (Z.div_mod_to_equations; lia) | lia ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
      (* after malloc: the new block A of 16 + n bytes *)
      intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
      destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                       & EMS & MI2 & ST2 & HPR & RR).
      subst ms'. cbn [snd] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
      cbv beta iota. apply implMDA_modify_ret.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
      replace (ret_pc (Z_to_bv 64 A_ZALLOC_RA)) with (Z_to_bv 64 A_ZALLOC_RA)
        by (symmetry; apply ret_pc_even; [unfold A_ZALLOC_RA; lia| reflexivity]).
      unfold A_ZALLOC_RA.
      rewrite unsigned_lit in HPR, ST2 by lia.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & WRB & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in WRB, WRW.
      assert (NEV : HB p A (16 + n) <> FKB cV FA fn) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl) (or_intror INV) NEV) as DJV.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJV.
      assert (BV : vA + 648 <= A \/ A + (16 + n) <= vA) by lia.
      unfold amem_rng, HIGHMEM_LO, SHB in VR.
      (*          r2 (    speed): BK's linear consequence now; BK itself only where a step needs the block's region *)
      assert (A0 : AddrA.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
      clear DJV. hide BK. hide SVV.
      (* what malloc kept: every client address at its sp *)
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m0 m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E W]; apply rd_keep_eq; [exact E| exact W]).
      assert (V0 : VAT psegs m0 vA v) by (vat_close; exact V). clear V.
      assert (V2 : VAT psegs m2 vA v).
      { unfold VAT in V0 |- *. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs m0 m2 vA _ V0).
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. apply KP; [lia|].
        right; right; left. exists (FKB cV FA fn). split; [exact INV| cbn; lia]. }
      lazymatch type of FR with rw_cells _ _ _ ?cs =>
        assert (FR2 : rw_cells psegs m2 (sp + -64) cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs m0 m2 _ cs FR);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| left; lia]) end.
      clear FR.
      assert (SZV2 : u8ro psegs m2 SV (repeat (Z_to_bv 8 0) 81)).
      { unfold u8ro in SZV |- *. apply (bytes_at_keep m0 m2 SV _ SZV). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (SV + Z.of_nat i) ltac:(lia) _)).
        right; right; right. exists (8 * (SV + Z.of_nat i - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
        split; [| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.shad_unshad].
        right; right. exists cV, FA, fn. split; [exact INV|].
        unfold id in ESV. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite ESV. unfold SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      clear SZV.
      assert (SZW2 : u8ro psegs m2 (shadow_of (sp - 4160)) (repeat (Z_to_bv 8 0) (nshz (sp - 4160) 4096))).
      { unfold shz0, u8ro in SZW1 |- *. apply (bytes_at_keep m0 m2 _ _ SZW1). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (shadow_of (sp - 4160) + Z.of_nat i) _ _)).
        - first [ (clear - Hi SPR SPI; unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia;
                   change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                | (idtac "SLOW SZW2a"; unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia;
                   change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ].
        - right; right; right. exists (8 * (shadow_of (sp - 4160) + Z.of_nat i - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
          split; [| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.shad_unshad].
          left.
          first [ (clear - Hi SPR SPI LOS LOA LO0 STOP TOP47 ALO AHI;
                   unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *;
                   rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                | (idtac "SLOW SZW2b"; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *;
                   rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]. }
      clear SZW1 KP V0 HA1.
      (* beqz a0 (A > 0) ; mv s2,a0 ; li a1,0 ; mv a2,s1 ; jal __asan_memset *)
      zstep. brF_f K. clear K. zstep. zstep. zstep. zstep.
      (* __asan_memset(A, 0, 16 + n): mmap-port's footprint contract *)
      pose proof (cells_mapped m2 A _ BLK ltac:(lia)) as MAPA.
      cbn [cells_size csize] in MAPA. rewrite Nat.add_0_r, Z2Nat.id in MAPA by lia.
      assert (A8 : A mod 8 = 0) by (Z.div_mod_to_equations; lia). clear BM16.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any psegs m2 A (16 + n) A (16 + n) ABS
                    ltac:(lia) ltac:(lia) A8 ltac:(lia) ltac:(lia) ltac:(lia)) as SHZA.
      assert (AWIN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m2 A (16 + n)).
      { unhide BK. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
        split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
        replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
          by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
        replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
        unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      clear RL0 RH0 RLA RHA RRW WRW.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT) as RT2.
      assert (SZW2' : stk_shz0 psegs m2 (sp + -64) 4096)
        by (unfold stk_shz0, shz0; replace (sp + -64 - 4096) with (sp - 4160) by lia; exact SZW2).
      pose proof (stk_mapped m2 lo (sp + -64) (sp + -64 - 4096) 4096 ST2 ltac:(lia) ltac:(lia) ltac:(lia)) as MAPS.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FIMG) as FIMG2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FV) as FV2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FVS) as FVS2.
      assert (RSW : rng RNG' (sp + -64 - 4096) 4096) by (eapply rng_sub; [exact FSTK2| lia| lia]).
      pose proof (win_shad_rng_blk _ _ _ _ _ p A (16 + n) A (16 + n) HA2 (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)) as WSR.
      eapply evtF_cut.
      { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 A 0 (16 + n));
          rewrite ?unsigned_lit by lia;
          change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
        all: first [ assumption | reflexivity | (f_equal; lia) | (intros _; split; assumption) | (intros _; assumption)
                   | (unfold HIGHMEM_LO; lia) | lia ]. }
      intros ms' POST.
      destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR & MI3).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ3, MI3.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite unsigned_lit in AG, SZ3 by lia.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in AG, SZ3.
      unfold stk_shz0, shz0 in SZ3. replace (sp + -64 - 4096) with (sp - 4160) in SZ3 by lia.
      (* what memset left alone: V, the frame, V's shadow, the block's shadow
         (         r2,     speed: each subproof shows lia only the placement facts its byte range needs) *)
      assert (V3 : VAT psegs m3 vA v).
      { unfold VAT in V2 |- *. eapply rw_cells_agree; [exact V2| exact AG|].
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. notin_fr. }
      lazymatch type of FR2 with rw_cells _ _ _ ?cs =>
        assert (FR3 : rw_cells psegs m3 (sp + -64) cs)
          by (hide BV; hide VR; eapply rw_cells_agree; [exact FR2| exact AG|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx;
              notin_fr) end.
      assert (SVB : SV + 81 <= A \/ A + (16 + n) <= SV).
      { unhide BK. unfold id in ESV. rewrite ESV. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SVSS : SV + 81 <= (sp - 4160) / 2 ^ 3 + 2147450880).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SZV3 : u8ro psegs m3 SV (repeat (Z_to_bv 8 0) 81)).
      { hide BV; hide VR. unfold u8ro in SZV2 |- *. eapply bytes_at_agree; [exact SZV2| exact AG|]. intros i Hi.
        rewrite repeat_length in Hi. notin_fr. }
      clear SVSS. hide SVB.
      assert (SAZ2 : u8ro psegs m2 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
        pose proof (ABS (Z.of_nat i) ltac:(lia) ltac:(lia)) as E.
        replace (8 * Z.of_nat i + 8 <=? 16 + n) with true in E by (symmetry; apply Z.leb_le; lia).
        unfold mrd.
        replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + Z.of_nat i))
          by (f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
        rewrite E. reflexivity. }
      assert (SAZ3 : u8ro psegs m3 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unhide BK. hide BV; hide VR. unfold u8ro in SAZ2 |- *. eapply bytes_at_agree; [exact SAZ2| exact AG|]. intros i Hi.
        rewrite repeat_length in Hi. notin_fr. }
      assert (ST3 : stk psegs m3 lo (sp + -64)).
      { destruct ST2 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
        destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
        assert (NN : m3 (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
        split.
        - unfold wview. destruct (m3 (wa a)) eqn:E; [discriminate| contradiction].
        - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
          destruct (m3 (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
      pose proof (wr_at_transport psegs m2 m3 A (16 + n) WRB (wmono_grow psegs m2 m3 GR)) as WRB3.
      pose proof (filled_cells m3 A (16 + n) FL WRB3 ltac:(lia) ltac:(lia) ltac:(lia)) as FLC.
      destruct (zero_block_splitA m3 A n ltac:(lia) FLC) as [BH BP].
      clear V2 FR2 SZV2 SAZ2 ST2 MAPA SHZA AWIN SZW2' MAPS RSW WSR WRB WRB3 FLC FL BLK RT2 MI2 FIMG2.
      pose proof (munch_refl [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] m3) as MU2.
      pose proof (wmono_refl psegs m3) as WM2.
      (* the block's shadow base as an atom, with what the store checks need of it *)
      assert (SAB : Z.shiftr A 3 + SHB + 2 <= A \/ A + (16 + n) <= Z.shiftr A 3 + SHB).
      { unhide BK. hide BV; hide VR. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. liab. }
      hide SAB.
      assert (SAV : Z.shiftr A 3 + SHB + 2 <= vA \/ vA + 648 <= Z.shiftr A 3 + SHB).
      { unhide BK. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. liab. }
      hide SAV.
      assert (SAS : Z.shiftr A 3 + SHB + 2 <= SV \/ SV + 81 <= Z.shiftr A 3 + SHB).
      { unhide BK. unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. liab. }
      hide SAS.
      assert (SAL : 0 <= Z.shiftr A 3 + SHB /\ Z.shiftr A 3 + SHB + 2 <= lo).
      { unhide BK. hide BV; hide VR. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. liab. }
      assert (RSA : rng RNG' (Z.shiftr A 3 + SHB) 2).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
      set (SA := Z.shiftr A 3 + SHB) in *. assert (ESA : id (SA = Z.shiftr A 3 + SHB)) by reflexivity. clearbody SA.
      (* memset's own stack shadow window is kept for the post only: hidden from the store tactic *)
      lazymatch type of SZ3 with ?T => change (id T) in SZ3 end.
      lazymatch type of SZW2 with ?T => change (id T) in SZW2 end.
      clear VR BK SAS SAV.
      hide BV. hide SVB. hide SAB. hide SVV.
      vat_open V3.
      (* addi a0,s3,176 ; srl a1,a0,3 ; add a1,a1,s5 ; lbu shadow(V+176) ; bnez *)
      (zstep; zstep; zstep; vsh vA 176 SV ESV; shz_rd SZV3 22;
      zstep; zstep; if_false).
      (* srl a1,s2,3 ; add a1,a1,s5 ; lbu shadow(A) ; bnez *)
      (zstep; zstep; replace (Z.shiftr A 3 + SHB) with SA by (unfold id in ESA; rewrite ESA; reflexivity);
      shz_rd SAZ3 0; fix0; zstep; zstep; if_false).
      (* ld a2,0(a0) : the old arena ; addi a1,s2,8 ; sd a2,0(s2): V, V's shadow and the block's shadow stay *)
      (zstep; zstep; unhide BV; unhide SVB; unhide SAB; zstep; hide BV; hide SVB).
      (* srl a2,a1,3 ; add a2,a2,s5 ; lbu shadow(A+8) ; bnez: the block's shadow is not read again *)
      (zstep; zstep; shr3_lit A 8; replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (unfold id in ESA; rewrite ESA; ring);
      shz_rd SAZ3 1; zstep; zstep; if_false).
      clear SAZ3 SAB.
      (* sd s1,8(s2) : the size ; sd s2,0(a0) : V's arena := the block *)
      (unhide BV; unhide SVB; zstep; hide SVB; unhide SVV; zstep; hide BV; hide SVV).
      (* lbu shadow(V+184) through s4 ; bnez *)
      (shz_rd SZV3 23; zstep; zstep; if_false).
      (* ld live ; add ; sd ; addi a0,s2,16 *)
      (zstep; zstep; unhide BV; unhide SVV; zstep; hide BV; hide SVV; zstep).
      (* 7 loads ; addi sp ; ret *)
      (*          r2 (   ): one sentence per step (each step leaves one goal) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide BV. unhide SVB. unhide SVV. unfold id in SZ3, SZW2.
      (* the post *)
      apply evtF_done. split; [exact LE|]. unfold dsl_zalloc_postA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact SOE|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HA3 : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m3);
        [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 m3
                    (fr_ivs ((A, 16 + n) :: stk_out (sp + -64) 4096)) HA2 (agree_out_munch _ _ _ AG) (wmono_grow psegs _ _ GR) _);
          cbn [fr_ivs stk_out fst snd];
          constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia]|];
          constructor; [left; left; cbn [fst snd]; lia|];
          constructor; [|constructor];
          right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
          rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
        | assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) mf)
            by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m3 mf
                          [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] HA3 MU2 WM2 _);
                constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia]|];
                constructor; [left; right; right; exists cV, FA, fn; split; [right; exact INV| cbn [fst snd]; lia]|];
                constructor; [left; left; cbn [fst snd]; lia| constructor]) ] end.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV3|].
      split.
      { (* what the caller keeps: four stages, the frame stores, malloc, memset, the stores after memset *)
        intros a Ha HC NV.
        pose proof (client_lo _ _ _ _ _ _ _ HA HC) as HS.
        assert (HC' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) a)
          by (destruct HC as [H|H]; [left; lia| right; exact H]).
        destruct (HPR a Ha HC') as [E2 W2].
        assert (NB : ~ (A <= a < A + (16 + n)))
          by (intros HB'; exact (blk_not_client _ _ _ _ _ _ _ _ sp a HA2 HB' ltac:(lia) HC)).
        assert (E01 : m0 (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]).
        assert (E23 : m3 (wa a) = m2 (wa a)).
        { destruct (Z_lt_le_dec a (shadow_of (sp - 4160))) as [L1|L1];
            [| destruct (Z_lt_le_dec a (shadow_of (sp - 4160) + Z.of_nat (nshz (sp - 4160) 4096))) as [L2|L2]].
          - apply AG. rewrite wa_unsigned by lia. cbn [stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia. intros [HH|[HH|[HH|[]]]]; lia.
          - eapply zero_window_eq; [exact SZW2| exact SZ3| lia| | lia].
            unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          - apply AG. rewrite wa_unsigned by lia. cbn [stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia. intros [HH|[HH|[HH|[]]]]; lia. }
        lazymatch goal with M : munch _ m3 ?mf |- ?mf' (wa a) = m (wa a) /\ _ =>
          assert (E3f : mf (wa a) = m3 (wa a))
            by (apply M; rewrite wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia) end.
        split; [rewrite E3f, E23, E2, E01; reflexivity|].
        intros W0. apply WM2. apply (wmono_grow psegs _ _ GR). apply W2. apply WM. exact W0. }
      exists p, A. split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|]. split; [exact HAf|].
      split.
      { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ A
                        [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n))]
                        [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
        split; [replace (16 + n) with (n + 16) by lia; exact BH|].
        cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
      split; [vat_close; replace (mv_live v + (16 + n)) with (mv_live v + (n + 16)) by lia; exact V3|].
      split; [exact RA| exact RAS].
  Qed.
End ZallocA.
