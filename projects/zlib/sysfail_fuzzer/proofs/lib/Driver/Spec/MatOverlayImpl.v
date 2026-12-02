(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad STree Malloc Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import MatOverlay.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation PM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M.

 
Ltac nocopy_tac :=
  intros; match goal with H : _ = Some _ |- eff_copies ?r = [] =>
    destruct r as [r ws zs us cs ci]; destruct cs; [reflexivity|exfalso];
    destruct ws as [|[? ?] [|? ?]]; destruct zs as [|[? ?] [|? ?]]; destruct us as [|[? ?] [|? ?]];
    cbn in H; discriminate H end.

Lemma dec_plain_nocopy : forall ok rsp a, dec_plain ok rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_plain. nocopy_tac. Qed.
Lemma dec_read_nocopy : forall buf count rsp a, dec_read buf count rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_read. nocopy_tac. Qed.
Lemma dec_count_nocopy : forall count rsp a, dec_count count rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_count. nocopy_tac. Qed.
Lemma dec_write_nocopy : forall count rsp a, dec_write count rsp = Some a -> eff_copies rsp = [].
Proof. exact dec_count_nocopy. Qed.
Lemma dec_count0_nocopy : forall rsp a, dec_count0 rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_count0. nocopy_tac. Qed.
Lemma dec_writev_nocopy : forall total rsp a, dec_writev total rsp = Some a -> eff_copies rsp = [].
Proof.
  intros total rsp a H. unfold dec_writev in H. destruct (total =? 0).
  - exact (dec_count0_nocopy rsp a H).
  - exact (dec_count_nocopy total rsp a H).
Qed.
Lemma dec_open_nocopy : forall rsp a, dec_open rsp = Some a -> eff_copies rsp = [].
Proof. intros rsp a. apply dec_plain_nocopy. Qed.
Lemma dec_close_nocopy : forall rsp a, dec_close rsp = Some a -> eff_copies rsp = [].
Proof. intros rsp a. apply dec_plain_nocopy. Qed.
Lemma dec_ioctl_nocopy : forall rsp a, dec_ioctl rsp = Some a -> eff_copies rsp = [].
Proof. intros rsp a. apply dec_plain_nocopy. Qed.
Lemma dec_set_tid_nocopy : forall rsp a, dec_set_tid rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_set_tid. nocopy_tac. Qed.
Lemma dec_exit_nocopy : forall rsp a, dec_exit rsp = Some a -> eff_copies rsp = [].
Proof. intros rsp a H. discriminate H. Qed.
Lemma dec_brk0_nocopy : forall rsp a, dec_brk0 rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_brk0. nocopy_tac. Qed.
Lemma dec_brk_nocopy : forall cur req rsp a, dec_brk cur req rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_brk. nocopy_tac. Qed.
Lemma dec_mmap_nocopy : forall atop len avoid rsp a, dec_mmap atop len avoid rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_mmap. nocopy_tac. Qed.
Lemma dec_mmap_none_nocopy : forall atop len avoid rsp a, dec_mmap_none atop len avoid rsp = Some a ->
  eff_copies rsp = [].
Proof. unfold dec_mmap_none. nocopy_tac. Qed.
Lemma dec_munmap_nocopy : forall addr len rsp a, dec_munmap addr len rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_munmap. nocopy_tac. Qed.
Lemma dec_mprotect_nocopy : forall addr len rsp a, dec_mprotect addr len rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_mprotect. nocopy_tac. Qed.
Lemma dec_mmap_fixed_nocopy : forall addr len rsp a, dec_mmap_fixed addr len rsp = Some a -> eff_copies rsp = [].
Proof. unfold dec_mmap_fixed. nocopy_tac. Qed.
Lemma dec_mprotect_rw_nocopy : forall addr len rsp a, dec_mprotect_rw addr len rsp = Some a -> eff_copies rsp = [].
Proof.
  intros addr len rsp a H. unfold dec_mprotect_rw in H.
  destruct (dec_mprotect addr len rsp) as [x|] eqn:E; [|discriminate H].
  exact (dec_mprotect_nocopy addr len rsp x E).
Qed.

Section MatOverlayImpl.
Variable segs : list Segment.
Variables lo n : Z.

 
Definition rsp_apart (rsp : resp) : Prop :=
  Forall (fun c => forall i, 0 <= i < bv_unsigned (copy_len c) ->
                     inR lo n (Z_to_bv 64 (bv_unsigned (copy_src c) + i)) = false) (eff_copies rsp).

Lemma rsp_apart_nocopy : forall rsp, eff_copies rsp = [] -> rsp_apart rsp.
Proof. intros rsp E. unfold rsp_apart. rewrite E. constructor. Qed.

Lemma memR_apply_unmaps : forall m m' us, memR segs lo n m m' ->
  memR segs lo n (apply_unmaps m us) (apply_unmaps m' us).
Proof.
  intros m m' us H. destruct us as [|u us]; [exact H|]. intros a. unfold apply_unmaps.
  destruct (zeros_cover (u :: us) a); [left; reflexivity|apply H].
Qed.

Lemma memR_apply_zeros : forall m m' zs, memR segs lo n m m' ->
  memR segs lo n (apply_zeros m zs) (apply_zeros m' zs).
Proof.
  intros m m' zs H. destruct zs as [|z zs]; [exact H|]. intros a. unfold apply_zeros.
  destruct (zeros_cover (z :: zs) a); [left; reflexivity|apply H].
Qed.

Lemma memR_apply_copies : forall cs b b' m m', memR segs lo n b b' -> memR segs lo n m m' ->
  Forall (fun c => forall i, 0 <= i < bv_unsigned (copy_len c) ->
                     inR lo n (Z_to_bv 64 (bv_unsigned (copy_src c) + i)) = false) cs ->
  memR segs lo n (apply_copies b m cs) (apply_copies b' m' cs).
Proof.
  induction cs as [|c cs IH]; intros b b' m m' Hb Hm Hc; [exact Hm|].
  inversion Hc as [|? ? Hc1 Hcs]; subst. cbn [apply_copies]. apply IH; [exact Hb| |exact Hcs].
  intros a. unfold apply_copy.
  destruct ((bv_unsigned (copy_dst c) <=? bv_unsigned a) &&
            (bv_unsigned a <? bv_unsigned (copy_dst c) + bv_unsigned (copy_len c))) eqn:E; [|apply Hm].
  left. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  specialize (Hc1 (bv_unsigned a - bv_unsigned (copy_dst c)) ltac:(lia)).
  destruct (Hb (Z_to_bv 64 (bv_unsigned (copy_src c) + (bv_unsigned a - bv_unsigned (copy_dst c)))))
    as [Eq|(Hin & _ & _)]; [exact Eq|].
  rewrite Hc1 in Hin. discriminate Hin.
Qed.

Lemma memR_apply_writes : forall ws m m', memR segs lo n m m' ->
  memR segs lo n (apply_writes m ws) (apply_writes m' ws).
Proof.
  induction ws as [|[a bs] ws IH]; intros m m' H; [exact H|]. cbn [apply_writes].
  apply IH. apply memR_write. exact H.
Qed.

Lemma memR_ms_set_reg : forall s s' r v, memR_ms segs lo n s s' ->
  memR_ms segs lo n (set_reg s r v) (set_reg s' r v).
Proof.
  intros s s' r v (Hr & Hf & Hpc & Hsv & Hres & Hfc & Hrom & Hm). unfold set_reg.
  destruct (bv_eqb r 0); [repeat split; assumption|].
  cbn. rewrite Hr, Hf, Hpc, Hsv, Hres, Hfc, Hrom. repeat split; try reflexivity. exact Hm.
Qed.

Lemma memR_ms_apply_effect : forall s s' rsp, memR_ms segs lo n s s' -> rsp_apart rsp ->
  memR_ms segs lo n (apply_effect s rsp) (apply_effect s' rsp).
Proof.
  intros s s' rsp H Ha. unfold apply_effect.
  generalize (memR_ms_set_reg s s' 10 (eff_ret rsp) H).
  generalize (set_reg s 10 (eff_ret rsp)) (set_reg s' 10 (eff_ret rsp)).
  intros t t' (Hr & Hf & Hpc & Hsv & Hres & Hfc & Hrom & Hm). cbn.
  rewrite Hr, Hf, Hpc, Hsv, Hres, Hfc, Hrom. repeat split; try reflexivity.
  apply memR_apply_writes. apply memR_apply_copies; [exact Hm| |exact Ha].
  apply memR_apply_zeros, memR_apply_unmaps. exact Hm.
Qed.

Lemma nret_memR : forall s s' rsp, memR_ms segs lo n s s' -> rsp_apart rsp ->
  memR_ms segs lo n (nret s rsp) (nret s' rsp).
Proof.
  intros s s' rsp H Ha. unfold nret.
  destruct (memR_ms_apply_effect s s' rsp H Ha) as (Hr & Hf & Hpc & Hsv & Hres & Hfc & Hrom & Hm).
  unfold advance_past_svc, ms_pc.
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom]. rewrite Hr, Hf, Hpc, Hfc, Hrom. repeat split; try reflexivity. exact Hm.
Qed.

 
Lemma impl_bytes_at_back : RW_R segs lo n -> forall m m', memR segs lo n m m' ->
  forall a bs, bytes_at segs m' a bs -> bytes_at segs m a bs.
Proof.
  intros Hrw m m' Hm a bs (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros i Hi. rewrite <- (mrd_memR segs lo n Hrw m m' Hm). exact (H3 i Hi).
Qed.

Lemma impl_wr_at_back : forall m m', memR segs lo n m m' ->
  forall a k, wr_at segs m' a k -> wr_at segs m a k.
Proof.
  intros m m' Hm a k (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros i Hi. rewrite <- (wview_memR segs lo n m m' Hm). exact (H3 i Hi).
Qed.

Lemma forall2_mono_mat : forall {A B} (R1 R2 : A -> B -> Prop) l1 l2,
  (forall a b, R1 a b -> R2 a b) -> Forall2 R1 l1 l2 -> Forall2 R2 l1 l2.
Proof. intros A B R1 R2 l1 l2 H F. induction F; constructor; auto. Qed.

Lemma at_node_memR_back : RW_R segs lo n -> forall nd s s', memR_ms segs lo n s s' ->
  at_node segs nd s' -> at_node segs nd s.
Proof.
  intros Hrw nd s s' (Hr & Hf & Hpc & Hsv & Hres & Hfc & Hrom & Hm) H.
  pose proof (impl_bytes_at_back Hrw _ _ Hm) as HB. pose proof (impl_wr_at_back _ _ Hm) as HW.
  destruct nd; cbn [at_node] in *; unfold areg in *; rewrite ?Hr, ?Hsv, ?Hrom in H.
  all: repeat match goal with
         | E : _ /\ _ |- _ => destruct E
         | E : exists _, _ |- _ => destruct E
         end.
  all: repeat match goal with
         | |- _ /\ _ => split
         | |- exists _, _ => eexists
         end.
  all: try match goal with
         | F : Forall2 _ _ _ |- Forall2 _ _ _ =>
             refine (forall2_mono_mat _ _ _ _ _ F); intros ? ? (? & ? & ?);
             split; [assumption|]; split; [assumption|]; apply HB; assumption
         end.
  all: first [eassumption | apply HB; eassumption | apply HW; eassumption].
Qed.

 
Fixpoint tree_apart {X} (t : itree node (exc X)) : Prop :=
  match t with
  | Ret _ => True
  | Vis _ k => forall rsp, tree_apart (k rsp) /\ (rsp_apart rsp \/ k rsp = Ret Unr)
  end.

Lemma impl_memR_back : MAT_OK segs lo n -> forall {X} (t : itree node (exc X)) (Q Q' : X -> machine_state -> Prop) s s',
  tree_apart t -> memR_ms segs lo n s s' -> impl segs (at_node segs) t (epost Q') s' ->
  (forall x u u', memR_ms segs lo n u u' -> Q' x u' -> Q x u) -> impl segs (at_node segs) t (epost Q) s.
Proof.
  intros OK X t Q Q' s s' Ht Hs H HQ. revert s s' Ht Hs H.
  induction t as [r|nd k IH]; intros s s' Ht Hs H; cbn in H |- *.
  - eapply evt_memR_back; [exact OK|exact Hs|exact H|]. intros u u' Hu Hq.
    destruct r as [|x]; [exact I|exact (HQ x u u' Hu Hq)].
  - eapply evt_memR_back; [exact OK|exact Hs|exact H|]. intros u u' Hu (Hat & Hk). split.
    + exact (at_node_memR_back (proj1 OK) nd u u' Hu Hat).
    + intros rsp. destruct (Ht rsp) as (Ht' & [Ha|E]).
      * exact (IH rsp (nret u rsp) (nret u' rsp) Ht' (nret_memR u u' rsp Hu Ha) (Hk rsp)).
      * rewrite E. apply impl_ret_unr.
Qed.

Lemma implM_memR_back : MAT_OK segs lo n -> forall {St A} (c : PM St A) (st : St)
  (Q Q' : A -> St -> machine_state -> Prop) s s',
  tree_apart (c st) -> memR_ms segs lo n s s' -> implM segs c st Q' s' ->
  (forall a st' u u', memR_ms segs lo n u u' -> Q' a st' u' -> Q a st' u) -> implM segs c st Q s.
Proof.
  intros OK St A c st Q Q' s s' Ht Hs H HQ. unfold implM in *.
  eapply (impl_memR_back OK (c st)); [exact Ht|exact Hs|exact H|].
  intros [a st'] u u' Hu Hq. exact (HQ a st' u u' Hu Hq).
Qed.

 
Lemma tree_apart_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)),
  tree_apart t -> (forall a, tree_apart (f a)) -> tree_apart (ebind t f).
Proof.
  intros A B t f Ht Hf. induction t as [[|a]|nd k IH]; cbn in Ht |- *.
  - exact I.
  - exact (Hf a).
  - intros rsp. destruct (Ht rsp) as (Ht' & [Ha|E]); split.
    + exact (IH rsp Ht').
    + left; exact Ha.
    + exact (IH rsp Ht').
    + right. change (ebind (k rsp) f = Ret Unr). rewrite E. reflexivity.
Qed.

Lemma tree_apart_enode : forall {A} nd (pl : resp -> option A),
  (forall rsp a, pl rsp = Some a -> eff_copies rsp = []) -> tree_apart (enode nd pl).
Proof.
  intros A nd pl H rsp. cbn. destruct (pl rsp) as [a|] eqn:E; split.
  - exact I.
  - left. apply rsp_apart_nocopy. exact (H rsp a E).
  - exact I.
  - right. reflexivity.
Qed.

 
Definition TA {St A} (c : PM St A) : Prop := forall st, tree_apart (c st).

Lemma TA_mret : forall {St A} (a : A), TA (St := St) (mret a).
Proof. intros St A a st. exact I. Qed.

Lemma TA_munr : forall {St A}, TA (St := St) (A := A) munr.
Proof. intros St A st. exact I. Qed.

Lemma TA_mget : forall {St}, TA (St := St) mget.
Proof. intros St st. exact I. Qed.

Lemma TA_mupd : forall {St} (f : St -> St), TA (mupd f).
Proof. intros St f st. exact I. Qed.

Lemma TA_mbind : forall {St A B} (m : PM St A) (f : A -> PM St B), TA m -> (forall a, TA (f a)) -> TA (mbind m f).
Proof.
  intros St A B m f Hm Hf st. unfold mbind. apply tree_apart_ebind; [exact (Hm st)|].
  intros [a st']. exact (Hf a st').
Qed.

Lemma TA_mwhen : forall {St} b (m : PM St unit), TA m -> TA (mwhen b m).
Proof. intros St b m H. destruct b; [exact H|apply TA_mret]. Qed.

Lemma TA_mloop : forall {St X R} fuel (body : X -> PM St (X + R)), (forall x, TA (body x)) ->
  forall x, TA (mloop fuel body x).
Proof.
  intros St X R fuel body H. induction fuel as [|fuel IH]; intros x; cbn [mloop]; [apply TA_munr|].
  apply TA_mbind; [exact (H x)|]. intros [x'|r]; [exact (IH x')|apply TA_mret].
Qed.

Lemma TA_msys : forall {St A} nd (dec : resp -> option A),
  (forall rsp a, dec rsp = Some a -> eff_copies rsp = []) -> TA (St := St) (msys nd dec).
Proof.
  intros St A nd dec H st. unfold msys. apply tree_apart_enode.
  intros rsp [a st'] E. destruct (dec rsp) as [a'|] eqn:D; [|discriminate E]. exact (H rsp a' D).
Qed.

 
Ltac ta_go :=
  repeat match goal with
  | |- TA (mbind _ _) => apply TA_mbind; [|intro]
  | |- TA (mret _) => apply TA_mret
  | |- TA munr => apply TA_munr
  | |- TA mget => apply TA_mget
  | |- TA (mupd _) => apply TA_mupd
  | |- TA (mwhen _ _) => apply TA_mwhen
  | |- TA (msys _ _) =>
      apply TA_msys; let r := fresh "r" in let a := fresh "a" in let D := fresh "D" in intros r a D;
      first [ exact (dec_brk0_nocopy _ _ D) | eapply dec_brk_nocopy; exact D | eapply dec_mmap_fixed_nocopy; exact D
            | eapply dec_mmap_none_nocopy; exact D | eapply dec_mmap_nocopy; exact D | eapply dec_munmap_nocopy; exact D
            | eapply dec_mprotect_rw_nocopy; exact D ]
  | |- TA (if ?b then _ else _) => destruct b
  | |- TA (match ?x with _ => _ end) => destruct x
  end.

Lemma TA_ev_step : forall atop e, TA (ev_step atop e).
Proof. intros atop e. destruct e; cbn [ev_step]; ta_go. Qed.

Lemma TA_membed : forall {R} atop (t : stree ev Z R), TA (membed atop t).
Proof.
  intros R atop t. induction t as [r|e k IH]; cbn [membed].
  - apply TA_mret.
  - apply TA_mbind; [apply TA_ev_step|exact IH].
Qed.

Lemma TA_raw_malloc : forall k, TA (raw_malloc k).
Proof.
  intros k. unfold raw_malloc. apply TA_mbind; [apply TA_mget|intros s].
  apply TA_mbind; [apply TA_membed|intros [st' p]]. apply TA_mbind; [apply TA_mupd|intros _]. apply TA_mret.
Qed.

Lemma TA_raw_free : forall p, TA (raw_free p).
Proof.
  intros p. unfold raw_free. apply TA_mbind; [apply TA_mget|intros s].
  apply TA_mbind; [apply TA_membed|intros st']. apply TA_mupd.
Qed.

 
Definition TAD {St ptr T H A} (c : DslMonad.MD St ptr T H A) : Prop := forall d, TA (c d).

Lemma TAD_retD : forall {St ptr T H A} (a : A), TAD (St := St) (ptr := ptr) (T := T) (H := H) (retD a).
Proof. intros St ptr T H A a d. apply TA_mret. Qed.

Lemma TAD_bindD : forall {St ptr T H A B} (m : DslMonad.MD St ptr T H A) (f : A -> DslMonad.MD St ptr T H B),
  TAD m -> (forall a, TAD (f a)) -> TAD (bindD m f).
Proof.
  intros St ptr T H A B m f Hm Hf d. unfold bindD. apply TA_mbind; [exact (Hm d)|].
  intros [a d']. exact (Hf a d').
Qed.

Lemma TAD_getD : forall {St ptr T H}, TAD (St := St) (ptr := ptr) (T := T) (H := H) getD.
Proof. intros St ptr T H d. apply TA_mret. Qed.

Lemma TAD_putD : forall {St ptr T H} d', TAD (St := St) (ptr := ptr) (T := T) (H := H) (putD d').
Proof. intros St ptr T H d' d. apply TA_mret. Qed.

Lemma TAD_modifyD : forall {St ptr T H} f, TAD (St := St) (ptr := ptr) (T := T) (H := H) (modifyD f).
Proof. intros St ptr T H f d. apply TA_mret. Qed.

Lemma TAD_pureD : forall {St ptr T H A} (f : dstate ptr T H -> A * dstate ptr T H), TAD (St := St) (pureD f).
Proof. intros St ptr T H A f d. apply TA_mret. Qed.

Lemma TAD_unrD : forall {St ptr T H A}, TAD (St := St) (ptr := ptr) (T := T) (H := H) (A := A) unrD.
Proof. intros St ptr T H A d. apply TA_munr. Qed.

Lemma TAD_liftP : forall {St ptr T H A} (m : PM St A), TA m -> TAD (ptr := ptr) (T := T) (H := H) (liftP m).
Proof.
  intros St ptr T H A m Hm d. unfold liftP. apply TA_mbind; [exact Hm|]. intros a. apply TA_mret.
Qed.

Ltac tad_go :=
  repeat match goal with
  | |- TAD (bindD _ _) => apply TAD_bindD; [|intro]
  | |- TAD (retD _) => apply TAD_retD
  | |- TAD (ret _) => apply TAD_retD
  | |- TAD getD => apply TAD_getD
  | |- TAD (modifyD _) => apply TAD_modifyD
  | |- TAD (modify _) => apply TAD_modifyD
  | |- TAD unrD => apply TAD_unrD
  | |- TAD (liftP _) => apply TAD_liftP
  | |- TAD (if ?b then _ else _) => destruct b
  | |- TAD (match ?x with _ => _ end) => destruct x
  end.

Lemma TAD_replayD : forall {St ptr T H} (dmalloc : Z -> PM St (option ptr)) (dfree : ptr -> PM St unit),
  (forall k, TA (dmalloc k)) -> (forall p, TA (dfree p)) ->
  forall log, TAD (T := T) (H := H) (replayD dmalloc dfree log).
Proof.
  intros St ptr T H dmalloc dfree Hm Hf log. induction log as [|[b req|tk|b] log IH]; cbn [replayD]; tad_go;
    first [exact IHlog | exact IH | apply Hm | apply Hf].
Qed.

Lemma TAD_zliftD : forall {St ptr T H A : Type} (dmalloc : Z -> PM St (option ptr)) (dfree : ptr -> PM St unit)
  req garb (m : ZIface.zhooks zghost -> ZIface.SM zghost A),
  (forall k, TA (dmalloc k)) -> (forall p, TA (dfree p)) -> TAD (T := T) (H := H) (zliftD dmalloc dfree req garb m).
Proof.
  intros St ptr T H A dmalloc dfree req garb m Hm Hf. unfold zliftD. tad_go.
  all: first [apply TAD_replayD; assumption | idtac].
Qed.

Lemma TAD_zliftZC : forall {St ptr A : Type} (dmalloc : Z -> PM St (option ptr)) (dfree : ptr -> PM St unit)
  req garb (m : ZIface.zhooks zghost -> ZIface.SM zghost A),
  (forall k, TA (dmalloc k)) -> (forall p, TA (dfree p)) -> TAD (zliftZC dmalloc dfree req garb m).
Proof.
  intros St ptr A dmalloc dfree req garb m Hm Hf. unfold zliftZC. tad_go.
  all: first [apply TAD_replayD; assumption | idtac].
Qed.

End MatOverlayImpl.
