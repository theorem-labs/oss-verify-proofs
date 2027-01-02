(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_hookF.v (       , md5                                 ) by           's               (the stack bound's image top -> AddrA.img_hi; 2           -> tramp_armed renames) +              (19 paths, 50 qualified names); claim                   Imports Zi/A_allocinjDenyA (my port).     (      ): new lemma hookA_ext_size (vm_compute) rewrites the
   4096-byte extension's size in its two transports (`cbn` over CB 4096 took 2.15 s u each). *)
(* pc-inflate (ASan (B), the hooks): the proofs of A_hookStmt's zalloc_hookA / zfree_hookA on the set-16 dsl ASan
   image, in the footprint form: DU/Zi/HookUProof's walks over the ASan bodies (asanB/A-hooks.s), with
                                   for the schedule tick, the heap interface's AI_malloc / AI_free for malloc and free
   (through D6A/ImplAKit.implMDA_amalloc and implMDA_afree below), and A_zallocA's kit (aunw_low, implMDA_*,
   client_lo, blk_not_client). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.                   (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.   (* fix0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt A_allocinjDenyA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(* ===================================================================== *)
(** ** Kit                                                                *)
(* ===================================================================== *)
(** HookUProof's helpers over the ASan image *)
Lemma rw_cells_C4_of_bytesA : forall (m : mem) (a : Z) (b0 b1 b2 b3 : byte),
  0 <= a -> a + 4 <= 2^64 ->
  mrd psegs m (wa a) = Some b0 -> mrd psegs m (wa (a + 1)) = Some b1 ->
  mrd psegs m (wa (a + 2)) = Some b2 -> mrd psegs m (wa (a + 3)) = Some b3 ->
  wr_at psegs m a 4 ->
  rw_cells psegs m a [C4 (le_bytes_to_word [b0; b1; b2; b3])].
Proof.
  intros m a b0 b1 b2 b3 A0 A4 R0 R1 R2 R3 W. split; [| exact W].
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.le4_of_bytes by reflexivity.
  split; [exact A0|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi.
  destruct i as [|[|[|[|i]]]]; cbn [nth_error Z.of_nat];
    [rewrite Z.add_0_r; exact R0| | | | lia].
  - replace (a + Z.pos 1) with (a + 1) by lia. exact R1.
  - replace (a + Z.pos 2) with (a + 2) by lia. exact R2.
  - replace (a + Z.pos 3) with (a + 3) by lia. exact R3.
Qed.

Lemma mrd_some_of_romA : forall (m : mem) x, seg_rom psegs x <> None -> exists b, mrd psegs m x = Some b.
Proof.
  intros m x H. unfold mrd. destruct (m x) as [b|]; [eauto|].
  destruct (seg_rom psegs x) as [b|]; [eauto| congruence].
Qed.

Lemma wview_some_of_segA : forall (m : mem) x,
  match find_segment psegs (bv_unsigned x) 1 with
  | Some seg => if seg_writable seg then segment_byte_at (seg_bytes seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)))
                else None
  | None => None
  end <> None -> wview psegs m x <> None.
Proof. intros m x H. unfold wview. destruct (m x); [discriminate| exact H]. Qed.

(** dsl.c's fa_n always has a 4-byte cell: it lies in the writable data segment, so every byte reads (overlay or
    image) and is writable, whatever the memory *)
Lemma fa_n_cellA : forall m : mem, exists v, rw_cells psegs m AddrA.d_fa_n [C4 v].
Proof.
  intros m.
  destruct (mrd_some_of_romA m (wa AddrA.d_fa_n)) as [b0 B0]; [vm_compute; discriminate|].
  destruct (mrd_some_of_romA m (wa (AddrA.d_fa_n + 1))) as [b1 B1]; [vm_compute; discriminate|].
  destruct (mrd_some_of_romA m (wa (AddrA.d_fa_n + 2))) as [b2 B2]; [vm_compute; discriminate|].
  destruct (mrd_some_of_romA m (wa (AddrA.d_fa_n + 3))) as [b3 B3]; [vm_compute; discriminate|].
  eexists. apply rw_cells_C4_of_bytesA; try lia; try eassumption.
  split; [lia|]. split; [lia|]. intros i Hi.
  assert (HC : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
  destruct HC as [E|[E|[E|E]]]; subst i; apply wview_some_of_segA; vm_compute; discriminate.
Qed.

Lemma Forall_firstnA {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (firstn n l).
Proof. induction n as [|n IH]; intros [|x l] H; cbn; try constructor; inversion H; subst; [assumption| apply IH; assumption]. Qed.

Lemma sched_ext_okA : forall cfg, Forall (fun b => 0 <= b < 256) cfg -> Forall (fun b => 0 <= b < 256) (sched_ext cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn [sched_ext]; try constructor.
  inversion H as [|? ? _ H1]; subst. inversion H1 as [|? ? _ H2]; subst.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.KitFacts.ltakeN_firstn. apply Forall_firstnA. exact H2.
Qed.

(** the hook's 64-bit product of two uInts: slli 32 both, mulhu *)
Lemma mulhu32A : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^32 ->
  Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615 * Z.land (Z.shiftl y 32) 18446744073709551615) 64 = x * y.
Proof.
  intros x y Hx Hy.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite Z.shiftr_div_pow2 by lia. rewrite !Z.mod_small by (split; nia).
  replace (x * 2 ^ 32 * (y * 2 ^ 32)) with (x * y * 2 ^ 64) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.

(** a byte cell is its first k bytes and the rest *)
Lemma rw_cells_split_CBA : forall (m : mem) A n k bs, (k <= n)%nat ->
  rw_cells psegs m A [CB n bs] ->
  rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
Proof.
  intros m A n k bs Hk H.
  assert (L : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
  assert (R : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact I].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)) in R.
  destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. exact R2.
Qed.

Lemma outside_app_invA : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W IH]; intros W2 x H; cbn in *; [split; [exact I| exact H]|].
  destruct H as [H0 H]. apply IH in H. tauto.
Qed.
Lemma munch_app2A : forall W1 W2 (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof. intros W1 W2 m1 m2 m3 H1 H2 x Hx. apply outside_app_invA in Hx as [O1 O2]. rewrite (H2 x O2). apply H1, O1. Qed.

Lemma sd_blocks_idA : forall (d : DS), sd_blocks d (d_blocks d) = d.
Proof. intros []; reflexivity. Qed.
Lemma sd_alloc_n_selfA : forall (d : DS) X, sd_alloc_n (sd_blocks d X) (d_alloc_n d) = sd_blocks d X.
Proof. intros [] X; reflexivity. Qed.

Section Kit.
  Context {rc : runConstT}.

  (** the D-monad's bind as a side-2 action *)
  Lemma implMDA_bindD : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

  (** [ret tt ;;; X] at d is X at d *)
  Lemma implMDA_ret_then : forall {B} RNG (X : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (X tt d) s Q ms -> implMDA RNG (bindD (DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B RNG X d s Q ms H. unfold bindD, DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  (** free as a side-2 action, from the implS of the heap model's afree (AMalloc_iface.AI_free's form) *)
  Lemma implMDA_afree : forall RNG (p : aptrA) (s : PStateA)
      (Q : unit -> PStateA -> footprint -> machine_state -> Prop) ms,
    implS psegs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.aembed ATOP (afree (psa_m s) (Some p)))
          (epostF (fun (r : astate) RNG' ms' => Q tt (set_ma r s) RNG' ms')) ms ->
    implMDA RNG (afreeD p) s Q ms.
  Proof.
    intros RNG p s Q ms H. unfold afreeD.
    eapply (implMDA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    { apply implMDA_get. apply evtF_done. repeat split; reflexivity. }
    cbv beta. intros s0 s1 RNG1 ms1 (-> & -> & -> & ->).
    eapply (implMDA_bind RNG (amembed _) _ s (fun (x : astate) s' RNG' ms' => s' = s /\ Q tt (set_ma x s) RNG' ms')).
    { unfold implMDA. apply implS_amembed. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono; [exact H|].
      cbv beta. intros r RNG' ms' Hr. split; [reflexivity| exact Hr]. }
    cbv beta. intros st' s2 RNG2 ms2 [-> H2].
    apply implMDA_upd. apply evtF_done. exact H2.
  Qed.
End Kit.

(* ===================================================================== *)
(** ** The hooks                                                          *)
(*     (          ): the size of          ' 4096-byte extension, so that no sentence unfolds CB 4096 in unary *)
Lemma hookA_ext_size : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. intros l. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
Section HookF.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable garb : Z -> Z -> Z.

  Theorem zalloc_hookA_ok : zalloc_hookA AI RESV garb.
  Proof.
    unfold zalloc_hookA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo items size HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH AN CFG HI HS HN FSTK FIMG.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the store tactic's disjointness checks need sp's bounds stated against sp itself *)
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    assert (SPI : AddrA.img_hi + 4096 <= sp - 4128) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    destruct CIH as ((ivf & Hivf & Fv1 & Fv2) & (iva & Hiva & Av1 & Av2) & (ivx & Hivx & Xv1 & Xv2)).
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in Av1, Av2, Xv1, Xv2.
    assert (IS : 0 <= items * size < 2 ^ 32) by (unfold HOOK_HDR_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX in HN; nia).
    pose proof (munch_refl [(sp - 32, sp); (AddrA.d_fa_n, AddrA.d_fa_n + 4)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the model's head: getD, then hooksD's zalloc at the D-state's tick *)
    unfold zliftD. apply A_zallocA.implMDA_getD.
    cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log].
    apply A_zallocA.implMDA_prefix.
    unfold A_FA_ZALLOC.
    (* add sp,-32 ; 4 saves ; mv s0,a2 ; mv s1,a1 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    (* auipc ; ld a0 = &shadow base (GOT) ; auipc ; lw fa_n ; ld s2 = shadow base ; addi ; sw fa_n *)
    zstep. zstep. zstep.
    match goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => destruct (fa_n_cellA mm) as [fan FAN] end.
    zstep. zstep. zstep. zstep.
    (* jal                *)
    zstep.
    eapply evtF_cut.
    { eapply aef_alloc_deny_specA; [exact AR | exact NC | exact EL | exact EXT | exact SCH | exact AN
                                   | apply sched_ext_okA; exact CFG | exact MI | exact FIMG]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & E1 & MUD & WMD & MID & NCD).
    subst ms1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    unfold PAEF_BLOCK in MUD, NCD.
    (* the facts at the call carried across               's munch (the tick cell only) *)
    assert (ST2 : stk psegs mD lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegs mD AddrA.d_tramp_armed [C1 (Z_to_bv 8 1)])
      by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?X ?cs =>
      assert (EL2 : rw_cells psegs mD X cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?X ?cs =>
      assert (EXT2 : rw_cells psegs mD X cs)
        by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| rewrite hookA_ext_size; cbn; lia]) end.
    match type of FR with rw_cells _ _ ?X ?cs =>
      assert (FR2 : rw_cells psegs mD X cs) by (eapply rw_cells_transport; [exact FR| exact MUD| exact WMD| cbn; lia]) end.
    clear AR EL EXT FR ST GOT SHV FAN.
    pose proof (munch_app2A _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegs _ _ _ WM WMD) as WMA.
    clear MU MUD WM WMD.
    (* the heap at mD: the frame, fa_n and the tick are client ranges of the heap interface *)
    assert (HAD : AHEAPa L RNG (psa_m s) LB mD).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mD _ HA MUA WMA _).
      cbn [app]. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left; left; lia.
      - left; right; left. exists ivf. split; [exact Hivf| lia].
      - left; right; left. exists iva. split; [exact Hiva| lia]. }
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    - (* DENIED: beqz not taken ; li a0,0 ; j ; 4 loads ; addi sp ; ret *)
      cbn [Z.b2z].
      zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep. zstep.
      apply evtF_done.
      cbn [rev app zg_log replayD].
      apply implMDA_ret_then. apply A_zallocA.implMDA_modify_ret. apply evtF_done.
      unfold zalloc_hook_postA. cbv beta iota.
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl|].
      do 15 eexists. exists (@nil (N * (aptrA * Z))), (@nil ablock).
      split; [reflexivity|].
      split; [cbn [app]; rewrite sd_blocks_idA; reflexivity|].
      split; [split; reflexivity|].
      split; [cbn [app]; exact HAD|].
      split; [reflexivity|].
      split; [intros ? []|].
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [exact AR2|]. split; [exact NCD|]. split; [exact EL2|]. exists rest. split; [exact RL| exact EXT2]. }
      split; [exact MID|]. split; [exact ST2|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAD RT)|].
      intros a Ha HC HX. unfold hook_XA, PAEF_BLOCK in HX.
      destruct (A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as [HS'|HS'];
        (split; [apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia| apply WMA]).
    - (* GRANTED: beqz taken ; slli ; slli ; mulhu ; addi a0 = n + 32 ; jal                      ; [there] j malloc *)
      cbn [Z.b2z].
      zstep. brF_t Br. clear Br.
      zstep. zstep. zstep. zstep.
      rewrite !(mulhu32A size items) by lia.
      zstep. zstep.
      apply evtF_done.
      cbn [rev app zg_log replayD].
      set (RQ := req_fa items size) in *.
      assert (HQ : 1 <= RQ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX)
        by (unfold RQ, req_fa; unfold HOOK_HDR_A in HN; lia).
      assert (RQ32 : RQ = items * size + 32) by (unfold RQ, req_fa; lia).
      (* malloc's post at the call's registers *)
      pose (MP := fun (st' : astate) (RNG' : footprint) (ms' : machine_state) (p : aptrA) =>
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
          (Z_to_bv 64 A_HOOK_MRA) (Z_to_bv 64 (sp + -32)) gp (Z_to_bv 64 RATP_A)
          (Z_to_bv 64 (size * items)) (Z_to_bv 64 (Z.shiftl items 32)) (Z_to_bv 64 SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
          F fc (psa_m s) LB RQ lo mD (st', Some p) RNG' ms').
      eapply (implMDA_bindD RNG _ _ d s (fun pr s' RNG' ms' => exists p,
        snd pr = sd_blocks d ((Z.to_N (d_alloc_n d), (p, RQ)) :: d_blocks d) /\ psa_so s' = psa_so s
        /\ MP (psa_m s') RNG' ms' p)).
      { eapply (A_zallocA.implMDA_liftP_bind RNG (amallocD RESV RQ) _ d s
                 (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                    match r with
                    | Some p => psa_so s' = psa_so s /\ MP (psa_m s') RNG' ms' p
                    | None => False
                    end)).
      { apply implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB RQ lo [] RESV);
            rewrite ?unsigned_lit by lia;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
          all: first [ exact HAD | exact MID | exact ST2 | exact RV | reflexivity | (f_equal; lia)
                     | (apply A_zallocA.aunw_low; rewrite ?unsigned_lit by lia; [lia| lia| exact U2| exact U1| exact FSTK])
                     | (eapply rng_sub; [exact FSTK| lia| lia])
                     | (Z.div_mod_to_equations; lia) | lia ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
      { intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction]. destruct HQ1 as [SOE PO].
        apply A_zallocA.implMDA_modify_ret. apply evtF_done. exists p. split; [reflexivity|]. split; [exact SOE| exact PO]. } }
      (* after malloc: the new block A of RQ bytes *)
      intros u d1 s' RNG' ms' (p & E & SOE & PO). unfold MP in PO. clear MP.
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST3 & HPR & RR).
      subst ms'. cbn [snd] in RR, E. subst d1.
      destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0m.
      apply A_zallocA.implMDA_modify_ret.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST3, BLK.
      unfold A_HOOK_MRA.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite unsigned_lit in HPR, ST3 by lia.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & _).
      (* what malloc kept: every client address at its sp *)
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -32) x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs mD m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E2 W2]; apply A_zallocA.rd_keep_eq; [exact E2| exact W2]).
      lazymatch type of FR2 with rw_cells _ _ _ ?cs =>
        assert (FR3 : rw_cells psegs m2 (sp + -32) cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ cs FR2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| left; lia]) end.
      assert (AR3 : rw_cells psegs m2 AddrA.d_tramp_armed [C1 (Z_to_bv 8 1)])
        by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ AR2);
            intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]).
      match type of NCD with rw_cells _ _ ?X ?cs =>
        assert (NC3 : rw_cells psegs m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ NCD);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of EL2 with rw_cells _ _ ?X ?cs =>
        assert (EL3 : rw_cells psegs m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ EL2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of EXT2 with rw_cells _ _ ?X ?cs =>
        assert (EXT3 : rw_cells psegs m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs mD m2 _ _ EXT2);
              intros x Hx; rewrite hookA_ext_size in Hx; apply KP; [lia| right; left; exists ivx; split; [exact Hivx| lia]]) end.
      clear FR2 AR2 NCD EL2 EXT2 KP.
      (* the block's first shadow byte is 0 (RQ >= 32) *)
      assert (SAZ : u8ro psegs m2 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 1)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
        pose proof (ABS (Z.of_nat i) ltac:(lia) ltac:(lia)) as E0.
        replace (8 * Z.of_nat i + 8 <=? RQ) with true in E0 by (symmetry; apply Z.leb_le; lia).
        unfold mrd.
        replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + Z.of_nat i))
          by (f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
        rewrite E0. reflexivity. }
      assert (RSA : rng RNG' (Z.shiftr A 3 + SHB) 1).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      assert (SAL : 0 <= Z.shiftr A 3 + SHB /\ Z.shiftr A 3 + SHB + 1 <= lo).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      assert (SAB : Z.shiftr A 3 + SHB + 1 <= A \/ A + RQ <= Z.shiftr A 3 + SHB).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      (* the block as header + gap + body *)
      apply rw_cells_split_CBA with (k := 8%nat) in BLK; [| lia].
      destruct BLK as [HDR BODY0].
      apply rw_cells_split_CBA with (k := 24%nat) in BODY0; [| lia].
      destruct BODY0 as [GAP BODY].
      replace (A + Z.of_nat 8 + Z.of_nat 24) with (A + 32) in BODY by lia.
      replace (A + Z.of_nat 8) with (A + 8) in GAP by lia.
      replace (Z.to_nat RQ - 8 - 24)%nat with (Z.to_nat (items * size)) in BODY by lia.
      pose proof (munch_refl [(A, A + 8)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
      assert (A0 : AddrA.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
      set (SA := Z.shiftr A 3 + SHB) in *. assert (ESA : id (SA = Z.shiftr A 3 + SHB)) by reflexivity. clearbody SA.
      hide SAB. clear BK.
      (* beqz a0 (A > 0) ; srl a1,a0,3 ; add a1,a1,s2 ; lbu shadow(A) ; bnez *)
      zstep. brF_f Br. clear Br.
      zstep. zstep. replace (Z.shiftr A 3 + SHB) with SA by (unfold id in ESA; rewrite ESA; reflexivity).
      shz_rd SAZ 0. fix0. zstep. zstep. if_false.
      (* sd s0,0(a0): the header ; addi a0,a0,32 *)
      unhide SAB. zstep. hide SAB. zstep.
      (* 4 loads ; addi sp ; ret: the stack in the footprint after malloc *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
      zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide SAB.
      (* the post *)
      apply evtF_done. unfold zalloc_hook_postA. cbv beta iota.
      split; [exact LE|].
      do 15 eexists. exists [(Z.to_N (d_alloc_n d), (p, RQ))], [HB p A RQ].
      split; [reflexivity|].
      split; [reflexivity|].
      split; [split; [reflexivity| exists p, A; split; reflexivity]|].
      lazymatch goal with |- AHEAPa _ _ _ _ ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A RQ :: LB) mf)
          by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 mf
                        [(A, A + 8)] HA2 MU2 WM2 _);
              constructor; [right; left; exists (HB p A RQ); split; [left; reflexivity| cbn; lia]| constructor]) end.
      split; [cbn [app]; exact HAf|].
      split; [exact SOE|].
      split.
      { intros blk [<-|[]]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr].
        split; [rewrite Z.mul_comm; exact HDR|]. split; [eexists; unfold HOOK_HDR_A; exact BODY|].
        split; [exact RA| exact RAS]. }
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
        split; [exact AR3|]. split; [exact NC3|]. split; [exact EL3|]. exists rest. split; [exact RL| exact EXT3]. }
      split; [exact MI2|]. split; [exact ST3|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      (* what the caller keeps: the stores before malloc, malloc, the header store *)
      intros a Ha HC HX. unfold hook_XA, PAEF_BLOCK in HX.
      pose proof (A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as HS'.
      assert (HC' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -32) a)
        by (destruct HC as [H|H]; [left; lia| right; exact H]).
      destruct (HPR a Ha HC') as [E2 W2].
      assert (NB : ~ (A <= a < A + RQ))
        by (intros HB'; exact (A_zallocA.blk_not_client AI _ _ _ _ _ _ _ _ sp a HA2 HB' ltac:(lia) HC)).
      assert (E01 : mD (wa a) = m (wa a))
        by (apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia).
      lazymatch goal with M : munch _ m2 ?mf |- ?mf' (wa a) = m (wa a) /\ _ =>
        assert (E2f : mf (wa a) = m2 (wa a))
          by (apply M; rewrite wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia) end.
      split; [rewrite E2f, E2, E01; reflexivity|].
      intros W0. apply WM2. apply W2. apply WMA. exact W0.
  Qed.

  Theorem zfree_hookA_ok : zfree_hookA AI RESV garb.
  Proof.
    unfold zfree_hookA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo A n rq b p tr HA INB LK MI ST LOA LOS SP16 STOP UNW S0N RA4 RAN RT FSTK FIMG.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (SPR : 0 <= sp <= 2 ^ 47)
      by (destruct ST as [? _]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA INB)
      as (BN & BR & _).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (A0 : AddrA.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the model: getD ; hooksD's zfree logs ZF b ; the replay frees b's block and drops it ; the tick is kept *)
    unfold zliftD. apply A_zallocA.implMDA_getD.
    cbn [zfree hooksD zg_tick zg_sched32 zg_cfg zg_log rev app replayD].
    (* beqz a1 (A + 32 > 0) ; addi a0,a1,-32 ; j free *)
    apply A_zallocA.implMDA_prefix.
    unfold A_FA_ZFREE, HOOK_HDR_A.
    zstep. brF_f Br. clear Br. zstep. zstep.
    apply evtF_done.
    (* the replay of ZF b: getD ; b's entry ; free its pointer ; drop it *)
    eapply (implMDA_bindD RNG _ _ d s (fun pr s' RNG' ms' => snd pr = sd_blocks d (blk_remove b (d_blocks d))
      /\ psa_so s' = psa_so s
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
           ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (psa_m s) LB p lo m
           (psa_m s') RNG' ms')).
    { apply A_zallocA.implMDA_getD. cbv beta. rewrite LK.
      eapply (A_zallocA.implMDA_liftP_bind RNG (afreeD p) _ d s
                (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so s
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
                        ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (psa_m s) LB p lo m
                        (psa_m s') RNG' ms')).
      - apply implMDA_afree.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
        + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_free AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB p A n lo tr);
            rewrite ?unsigned_lit by lia;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
          all: first [ exact HA | exact INB | exact MI | exact ST | exact UNW | exact S0N | exact RA4 | exact RAN
                     | exact FSTK | reflexivity | (f_equal; lia) | lia ].
        + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
      - intros [] s' RNG' ms' [SOE PO]. apply A_zallocA.implMDA_modify_ret. apply evtF_done. cbn [fst snd].
        split; [reflexivity|]. split; [exact SOE| exact PO]. }
    intros u d1 s' RNG' ms' (E & SOE & PO). cbn [snd] in E. subst d1.
    destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & MI2 & ST2 & HPR & HA2).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs) in *.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2.
    rewrite unsigned_lit in HPR, ST2 by lia.
    apply A_zallocA.implMDA_modify_ret. apply evtF_done.
    unfold zfree_hook_postA. cbv beta iota.
    split; [exact LE|].   (* release path: afree_post's AFpZone.fpk *)
    do 16 eexists.
    split; [reflexivity|].
    split; [apply sd_alloc_n_selfA|].
    split; [exact HA2|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT)|].
    exact HPR.
  Qed.
End HookF.
