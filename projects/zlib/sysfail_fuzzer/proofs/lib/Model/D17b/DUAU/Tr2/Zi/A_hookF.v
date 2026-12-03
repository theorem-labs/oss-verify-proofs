(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import A_u16.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require Import A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require Import A_aefDenyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

 
 
 
 
Lemma rw_cells_C4_of_bytesA : forall (m : mem) (a : Z) (b0 b1 b2 b3 : byte),
  0 <= a -> a + 4 <= 2^64 ->
  mrd psegs m (wa a) = Some b0 -> mrd psegs m (wa (a + 1)) = Some b1 ->
  mrd psegs m (wa (a + 2)) = Some b2 -> mrd psegs m (wa (a + 3)) = Some b3 ->
  wr_at psegs m a 4 ->
  rw_cells psegs m a [C4 (le_bytes_to_word [b0; b1; b2; b3])].
Proof.
  intros m a b0 b1 b2 b3 A0 A4 R0 R1 R2 R3 W. split; [| exact W].
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.le4_of_bytes by reflexivity.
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



Lemma fa_n_cellA : forall m : mem, exists v, rw_cells psegs m AddrAU.d_fa_n [C4 v].
Proof.
  intros m.
  destruct (mrd_some_of_romA m (wa AddrAU.d_fa_n)) as [b0 B0]; [vm_compute; discriminate|].
  destruct (mrd_some_of_romA m (wa (AddrAU.d_fa_n + 1))) as [b1 B1]; [vm_compute; discriminate|].
  destruct (mrd_some_of_romA m (wa (AddrAU.d_fa_n + 2))) as [b2 B2]; [vm_compute; discriminate|].
  destruct (mrd_some_of_romA m (wa (AddrAU.d_fa_n + 3))) as [b3 B3]; [vm_compute; discriminate|].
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
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.ltakeN_firstn. apply Forall_firstnA. exact H2.
Qed.

 
Lemma mulhu32A : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^32 ->
  Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615 * Z.land (Z.shiftl y 32) 18446744073709551615) 64 = x * y.
Proof.
  intros x y Hx Hy.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite Z.shiftr_div_pow2 by lia. rewrite !Z.mod_small by (split; nia).
  replace (x * 2 ^ 32 * (y * 2 ^ 32)) with (x * y * 2 ^ 64) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.

 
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
  apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegs m A _ _)) in R.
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

   
  Lemma implMDA_bindD : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

   
  Lemma implMDA_ret_then : forall {B} RNG (X : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (X tt d) s Q ms -> implMDA RNG (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B RNG X d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

   
  Lemma implMDA_afree : forall RNG (p : aptrA) (s : PStateA)
      (Q : unit -> PStateA -> footprint -> machine_state -> Prop) ms,
    implS psegs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.aembed ATOP (afree (psa_m s) (Some p)))
          (epostF (fun (r : astate) RNG' ms' => Q tt (set_ma r s) RNG' ms')) ms ->
    implMDA RNG (afreeD p) s Q ms.
  Proof.
    intros RNG p s Q ms H. unfold afreeD.
    eapply (implMDA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    { apply implMDA_get. apply evtF_done. repeat split; reflexivity. }
    cbv beta. intros s0 s1 RNG1 ms1 (-> & -> & -> & ->).
    eapply (implMDA_bind RNG (amembed _) _ s (fun (x : astate) s' RNG' ms' => s' = s /\ Q tt (set_ma x s) RNG' ms')).
    { unfold implMDA. apply implS_amembed. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono; [exact H|].
      cbv beta. intros r RNG' ms' Hr. split; [reflexivity| exact Hr]. }
    cbv beta. intros st' s2 RNG2 ms2 [-> H2].
    apply implMDA_upd. apply evtF_done. exact H2.
  Qed.
End Kit.
