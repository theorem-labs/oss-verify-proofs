(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtEnvA0 — g-residue            (      's ASan composition): a minimal instance of the composition's
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      [env] / [frame] / [client] on the round-trip ASan image (RtImageA.rta_psegs), its [env_laws] and
      [client_laws], and the producer-side discharge of RtM2FsA.rta_shclr_spec (the real arm's shadow clear at
             ) by the relocated walk RtSetShA.rta_set_shadow_00_spec.

    The shapes follow gzio's GzAInst/GzEnvA without gzio's harness (its fd ghost, warm model heap, lib cells,
    client statics):
    - [envA0 c s m O sp tp lo]: the stack [lo, sp) free and writable, [lo] above the image, [sp] at most the caller's
      stack top [rcA_b c]; the memory invariant; every owned block outside the image and below [lo]; the caller's
      blocks below [lo], outside the image and apart from the owned blocks; the runtime's REAL(memset) cells
      ([RtSetShA.rta_setshadow_cells]) in place.
    - [frameA0 c s s' m m' sp X]: every kept byte outside [X] unchanged and still writable; kept = at or above [sp],
      in a caller block, or one of the runtime's two cells.
    - [clientA0 c s sp A n]: the stack above [sp] (below [rcA_b c]) or inside a caller block.
    The model state [St] is free: this instance reads none of it. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA
  AsanOnly.ZL2W.RtMemsetA AsanOnly.ZL2W.RtSetShA AsanOnly.ZL2W.RtM2FsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
Local Notation wz := (Z_to_bv 64).

(** the image's top (segment 3 ends at         +         ) *)
Definition RTA_SEGTOP : Z := 0x5fc000.

(** the model's pointer is the address *)
Definition raddrA (p : Z) : Z := p.

(** the caller's blocks (address, size) and its stack top *)
Record rcA := mkRcA { rcA_live : list (Z * Z); rcA_b : Z }.

Definition apartA (a b : Z * Z) : Prop := snd a <= fst b \/ snd b <= fst a.
Definition chunkA (pn : Z * Z) : Z * Z := (fst pn, fst pn + snd pn).
Definition img_outA (iv : Z * Z) : Prop := snd iv <= 0x10000 \/ RTA_SEGTOP <= fst iv.
Definition owned_okA (lo : Z) (iv : Z * Z) : Prop := 0 <= fst iv /\ fst iv <= snd iv /\ snd iv <= lo /\ img_outA iv.
Definition rt_cellA (a : Z) : Prop :=
  (rta_got_real_memset <= a < rta_got_real_memset + 8) \/ (rta_real_memset <= a < rta_real_memset + 8).
Definition in_liveA (live : list (Z * Z)) (a : Z) : Prop := exists p n, In (p, n) live /\ p <= a < p + n.

Section Inst.
Context {St : Type}.

Definition envA0 (c : rcA) (s : St) (m : mem) (O : list (Z * Z)) (sp tp : word) (lo : Z) : Prop :=
  stk psegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp /\ RTA_SEGTOP <= lo /\ bv_unsigned sp <= rcA_b c
  /\ mem_inv psegs m
  /\ Forall (owned_okA lo) (fp_of raddrA O)
  /\ Forall (fun pn => snd (chunkA pn) <= lo /\ img_outA (chunkA pn) /\ 0 <= fst pn /\ 0 <= snd pn
                       /\ Forall (apartA (chunkA pn)) (fp_of raddrA O)) (rcA_live c)
  /\ rta_setshadow_cells m.

Definition keptA0 (c : rcA) (sp a : Z) : Prop := sp <= a \/ in_liveA (rcA_live c) a \/ rt_cellA a.

Definition frameA0 (c : rcA) (s s' : St) (m m' : mem) (sp : word) (X : list (Z * Z)) : Prop :=
  forall a, 0 <= a < 2 ^ 64 -> keptA0 c (bv_unsigned sp) a -> outside X a ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Definition clientA0 (c : rcA) (s : St) (sp : word) (A n : Z) : Prop :=
  (bv_unsigned sp <= A /\ A + n <= rcA_b c) \/ (exists p k, In (p, k) (rcA_live c) /\ p <= A /\ A + n <= p + k).

(* ------------------------------------------------------------------------- *)
(* Facts                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma rta_psegs_w_r : forallb (fun seg => negb (seg_writable seg) || seg_readable seg) psegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma find_segment_inA : forall segs a n seg, find_segment segs a n = Some seg -> In seg segs.
Proof.
  induction segs as [|s0 segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _); [injection H as <-; left; reflexivity| right; eapply IH; eassumption].
Qed.

Lemma wview_mrdA0 : forall (m : mem) a, wview psegs m a <> None -> exists b, mrd psegs m a = Some b.
Proof.
  intros m a H. unfold wview, mrd in *. destruct (m a) as [b|]; [exists b; reflexivity|].
  unfold seg_rom, memory_read.
  destruct (find_segment psegs (bv_unsigned a) 1) as [seg|] eqn:FS; [| contradiction].
  change (Z.of_N 1) with 1. rewrite FS.
  pose proof (find_segment_inA _ _ _ _ FS) as IN.
  pose proof rta_psegs_w_r as W. rewrite forallb_forall in W. specialize (W seg IN).
  destruct (seg_writable seg) eqn:SW; [| contradiction]. cbn in W. rewrite W.
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _) as [b|]; [| contradiction]. exists b. reflexivity.
Qed.

Lemma stk_wmonoA0 : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw' | exact (wview_mrdA0 m' _ Hw')].
Qed.

Lemma wa_unsigned_idA0 : forall w : word, wa (bv_unsigned w) = w.
Proof. intros w. unfold wa. apply Z_to_bv_bv_unsigned. Qed.

Lemma outside_of_forallA0 : forall W a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; [exact I|]. cbn. split.
  - exact (H (l, h) (or_introl eq_refl)).
  - apply IH. intros iv Hiv. apply H. right. exact Hiv.
Qed.

Lemma rt_cell_range : forall a, rt_cellA a -> 0x10000 <= a < RTA_SEGTOP.
Proof. intros a H. unfold rt_cellA, rta_got_real_memset, rta_real_memset, RTA_SEGTOP in *. lia. Qed.

Lemma dj_of_ForallA0 : forall (W : list (Z * Z)) A n, Forall (fun iv => A + n <= fst iv \/ snd iv <= A) W ->
  disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH _ _ H2)].
Qed.

(** a write list apart from the runtime's two cells (both inside [       ,        )) *)
Definition cells_apartA0 (W : list (Z * Z)) : Prop := Forall (fun iv => (symaddr Symbols.Asan.s__ZN6__asanL17kSuppressionTypesE) <= fst iv \/ snd iv <= (symaddr (Symbols.Asan.Sec.s_got + 0x80)%Z)) W.

(** the runtime's cells across a write that misses them *)
Lemma cells_munchA0 : forall (m m' : mem) W, rta_setshadow_cells m -> munch W m m' -> wmono psegs m m' ->
  cells_apartA0 W -> rta_setshadow_cells m'.
Proof.
  intros m m' W (C1 & C2) MU WM HW. unfold cells_apartA0 in HW.
  assert (DJ : forall A, (symaddr (Symbols.Asan.Sec.s_got + 0x80)%Z) <= A -> A + 8 <= (symaddr Symbols.Asan.s__ZN6__asanL17kSuppressionTypesE) -> disjoint_from W A 8).
  { intros A HA1 HA2. apply dj_of_ForallA0. eapply Forall_impl; [| exact HW]. intros iv Hiv. cbv beta in Hiv |- *. lia. }
  refine (conj _ _).
  - eapply rw_cells_transport; [exact C1| exact MU| exact WM|].
    apply DJ; unfold rta_got_real_memset; lia.
  - eapply rw_cells_transport; [exact C2| exact MU| exact WM|].
    apply DJ; unfold rta_real_memset; lia.
Qed.

(** a kept byte below [sp] lies below [lo] *)
Lemma keptA0_below : forall c s m O sp tp lo a, envA0 c s m O sp tp lo -> keptA0 c (bv_unsigned sp) a ->
  a < bv_unsigned sp -> a < lo.
Proof.
  intros c s m O sp tp lo a (_ & _ & LOI & _ & _ & _ & CL & _) Hk Hlt.
  destruct Hk as [H|[(p & n & Hin & Ha)|H]]; [lia| |].
  - rewrite Forall_forall in CL. destruct (CL (p, n) Hin) as (E & _). cbn in E. lia.
  - pose proof (rt_cell_range a H). lia.
Qed.

(** a kept byte is outside every owned block *)
Lemma keptA0_owned : forall c s m O sp tp lo a, envA0 c s m O sp tp lo -> keptA0 c (bv_unsigned sp) a ->
  outside (fp_of raddrA O) a.
Proof.
  intros c s m O sp tp lo a (_ & LOSP & _ & _ & _ & OW & CL & _) Hk.
  apply outside_of_forallA0. intros iv Hiv. rewrite Forall_forall in OW. pose proof (OW iv Hiv) as (W0 & W1 & W2 & W3).
  destruct Hk as [H|[(p & n & Hin & Ha)|H]].
  - lia.
  - rewrite Forall_forall in CL. destruct (CL (p, n) Hin) as (_ & _ & _ & _ & Ap). rewrite Forall_forall in Ap.
    pose proof (Ap iv Hiv) as Hap. unfold apartA, chunkA in Hap. cbn in Hap. lia.
  - pose proof (rt_cell_range a H). unfold img_outA in W3. lia.
Qed.

Lemma clientA0_kept : forall c s sp E n x, clientA0 c s sp E n -> E <= x < E + n -> keptA0 c (bv_unsigned sp) x.
Proof.
  intros c s sp E n x [[H1 H2]|(p & k & Hin & H1 & H2)] Hx.
  - left. lia.
  - right; left. exists p, k. split; [exact Hin | lia].
Qed.

(** no client memory holds a runtime cell *)
Lemma clientA0_cells : forall c s m O sp tp lo E n, envA0 c s m O sp tp lo -> clientA0 c s sp E n ->
  cells_apartA0 [(E, E + n)].
Proof.
  intros c s m O sp tp lo E n (_ & LOSP & LOI & _ & _ & _ & CL & _) Hc. constructor; [| constructor]. cbn [fst snd].
  unfold RTA_SEGTOP in LOI.
  destruct Hc as [[H1 H2]|(p & k & Hin & H1 & H2)].
  - left. lia.
  - rewrite Forall_forall in CL. destruct (CL (p, k) Hin) as (_ & Hi & _). unfold img_outA, chunkA, RTA_SEGTOP in Hi.
    cbn in Hi. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Frame and client laws                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma A0_frame_refl : law_frame_refl frameA0.
Proof. intros c s m sp X a _ _ _. split; [reflexivity | exact (fun H => H)]. Qed.

Lemma A0_frame_trans : law_frame_trans frameA0.
Proof.
  intros c s1 s2 s3 m1 m2 m3 sp X F1 F2 a Ha Hk Ho.
  destruct (F1 a Ha Hk Ho) as [E1 W1]. destruct (F2 a Ha Hk Ho) as [E2 W2]. split; [congruence | auto].
Qed.

Lemma A0_frame_mono : law_frame_mono frameA0.
Proof.
  intros c s s' m m' sp sp' X X' F Hsp HX a Ha Hk Ho. apply F; [exact Ha | | apply HX; exact Ho].
  destruct Hk as [H|H]; [left; lia | right; exact H].
Qed.

Lemma A0_frame_above : law_frame_above frameA0.
Proof.
  intros c s s' m m' sp X x F Hsp Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) ltac:(left; exact Hsp) Ho) as [E _].
  rewrite wa_unsigned_idA0 in E. exact E.
Qed.

Lemma A0_frame_local : law_frame_local psegs envA0 frameA0.
Proof.
  intros c s m m' sp X lo' MU WM (O & tp & lo & E & Hlo) a Ha Hk Ho. split.
  - apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    intros [H1 H2]. pose proof (keptA0_below c s m O sp tp lo a E Hk H2). lia.
  - apply WM.
Qed.

Lemma A0_client_frame : law_client_frame frameA0 clientA0.
Proof. intros c s s' m m' sp X E n _ [H|H]; [left; exact H | right; exact H]. Qed.

Lemma A0_client_keep : law_client_keep frameA0 clientA0.
Proof.
  intros c s s' m m' sp X E n x F Hc Hx Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) (clientA0_kept c s sp E n _ Hc Hx) Ho) as [Ex _].
  rewrite wa_unsigned_idA0 in Ex. exact Ex.
Qed.

Lemma A0_client_stack : law_client_stack envA0 clientA0.
Proof.
  intros c s m O sp tp lo E n (_ & _ & _ & _ & _ & _ & CL & _) Hc.
  destruct Hc as [[H1 H2]|(p & k & Hin & H1 & H2)].
  - right. exact H1.
  - left. rewrite Forall_forall in CL. destruct (CL (p, k) Hin) as (Ek & _). cbn in Ek. lia.
Qed.

Lemma A0_client_laws : client_laws envA0 frameA0 clientA0.
Proof. split; [exact A0_client_frame | split; [exact A0_client_keep | exact A0_client_stack]]. Qed.

(* ------------------------------------------------------------------------- *)
(* Env laws                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma A0_mem_inv : law_mem_inv psegs envA0.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & MI & _). exact MI. Qed.

Lemma A0_stk : law_stk psegs envA0.
Proof. intros c s m O sp tp lo (ST & _). exact ST. Qed.

Lemma A0_stack_sep : law_stack_sep raddrA envA0.
Proof.
  intros c s m O sp tp lo (_ & _ & _ & _ & _ & OW & _).
  eapply Forall_impl; [| exact OW]. intros iv (_ & _ & H & _). left. exact H.
Qed.

Lemma A0_perm : law_perm envA0.
Proof.
  intros c s m O O' sp tp lo P (ST & LOSP & LOI & SPB & MI & OW & CL & CE).
  assert (PF : Permutation (fp_of raddrA O) (fp_of raddrA O')) by (unfold fp_of; apply Permutation_map; exact P).
  split; [exact ST|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPB|]. split; [exact MI|].
  split; [exact (Permutation_Forall PF OW)|]. split; [| exact CE].
  eapply Forall_impl; [| exact CL]. intros pn (H1 & H2 & H3 & H4 & H5).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4 | exact (Permutation_Forall PF H5)].
Qed.

(** the runtime's cells miss the free stack and the owned blocks *)
Lemma cells_out_own : forall c s m O sp tp lo, envA0 c s m O sp tp lo ->
  cells_apartA0 ((lo, bv_unsigned sp) :: fp_of raddrA O).
Proof.
  intros c s m O sp tp lo (_ & LOSP & LOI & _ & _ & OW & _). unfold RTA_SEGTOP in LOI.
  constructor; [cbn [fst snd]; left; lia|].
  eapply Forall_impl; [| exact OW]. intros iv (_ & _ & _ & H). unfold img_outA, RTA_SEGTOP in H. lia.
Qed.

Lemma A0_own_write : law_own_write psegs raddrA envA0 frameA0.
Proof.
  intros c s m m' O sp tp lo E MU WM MI'.
  pose proof E as (ST & LOSP & LOI & SPB & MI & OW & CL & CE).
  split.
  - split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPB|].
    split; [exact MI'|]. split; [exact OW|]. split; [exact CL|].
    exact (cells_munchA0 m m' _ CE MU WM (cells_out_own c s m O sp tp lo E)).
  - intros a Ha Hk _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split.
    + intros [H1 H2]. pose proof (keptA0_below c s m O sp tp lo a E Hk H2). lia.
    + exact (keptA0_owned c s m O sp tp lo a E Hk).
Qed.

Lemma A0_push : law_push psegs raddrA envA0.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI'.
  pose proof E as (ST & LOSP & LOI & SPB & MI & OW & CL & CE).
  destruct (stk_split psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
  split; [exact (stk_wmonoA0 _ _ _ _ ST1 WM)|]. split; [lia|]. split; [exact LOI|]. split; [lia|].
  split; [exact MI'|]. split; [exact OW|]. split; [exact CL|].
  exact (cells_munchA0 m m' _ CE MU WM (cells_out_own c s m O sp tp lo E)).
Qed.

Lemma A0_pop : law_pop psegs envA0.
Proof.
  intros c s m O sp sp' tp lo s0 m0 O0 (ST & LOSP & LOI & SPB & REST) (_ & _ & _ & SPB0 & _) Hsp STK.
  split; [exact (stk_merge psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST STK ltac:(lia))|].
  split; [lia|]. split; [exact LOI|]. split; [exact SPB0 | exact REST].
Qed.

Lemma A0_client_sep : law_client_sep raddrA envA0 clientA0.
Proof.
  intros c s m O sp tp lo E n (_ & LOSP & _ & _ & _ & OW & CL & _) Hc.
  apply Forall_forall. intros iv Hiv. rewrite Forall_forall in OW. pose proof (OW iv Hiv) as (_ & _ & K2 & _).
  destruct Hc as [[H1 H2]|(p & k & Hin & H1 & H2)].
  - right. lia.
  - rewrite Forall_forall in CL. destruct (CL (p, k) Hin) as (_ & _ & _ & _ & Ap). rewrite Forall_forall in Ap.
    pose proof (Ap iv Hiv) as A. unfold apartA, chunkA in A. cbn in A. lia.
Qed.

Lemma A0_client_write : law_client_write psegs envA0 frameA0 clientA0.
Proof.
  intros c s m m' O sp tp lo E n Henv Hc MU WM MI'.
  pose proof Henv as (ST & LOSP & LOI & SPB & MI & OW & CL & CE).
  split.
  - split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPB|].
    split; [exact MI'|]. split; [exact OW|]. split; [exact CL|].
    exact (cells_munchA0 m m' _ CE MU WM (clientA0_cells c s m O sp tp lo E n Henv Hc)).
  - intros a Ha Hk Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact Ho.
Qed.

Lemma A0_env_laws : env_laws psegs raddrA envA0 frameA0 clientA0.
Proof.
  exact (conj A0_mem_inv (conj A0_stk (conj A0_stack_sep (conj A0_perm (conj A0_own_write (conj A0_push
           (conj A0_pop (conj A0_frame_local (conj A0_frame_refl (conj A0_frame_trans (conj A0_frame_mono
           (conj A0_frame_above (conj A0_client_sep A0_client_write))))))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* The producer: the real arm's shadow clear                                 *)
(* ------------------------------------------------------------------------- *)

(** RtM2FsA.rta_shclr_spec at this instance, with the routine's stack use 0 (a tail call into musl's memset, a
    leaf): the relocated walk, then the instance's laws for a write of the 176 shadow bytes, which lie above the
    image ([shad 0 <= A]). *)
Theorem rtA0_shclr : rta_shclr_spec (St := St) envA0 frameA0 clientA0 0.
Proof.
  unfold rta_shclr_spec, call_contract.
  intros O A ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo E PRE LOB ALN FRM.
  destruct PRE as (-> & -> & A0 & AB & SH0 & _ & _ & _ & j & J).
  change (shad 0) with 2147450880 in SH0. unfold rta_ff_sh in AB.
  pose proof E as (ST & LOSP & LOI & SPB & MI & OW & CL & CE).
  apply implM_ret.
  eapply evt_mono.
  { apply (rta_set_shadow_00_spec ra sp gp tp t0 t1 t2 s0 s1 _ _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m A rta_ff_sh j);
      [reflexivity| reflexivity| exact A0| unfold rta_ff_sh; lia| unfold rta_ff_sh; lia| exact J| exact CE| exact MI]. }
  intros ms' P. unfold rta_memset_postZ in P.
  destruct P as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM
                 & MI' & RW).
  unfold gz_post.
  exists t0', t1', t2', (wz A), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|].
  split.
  { split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPB|].
    split; [exact MI'|]. split; [exact OW|]. split; [exact CL|].
    apply (cells_munchA0 m m' _ CE MU WM). constructor; [| constructor]. cbn [fst snd]. left. lia. }
  split.
  { intros x Hx _ Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact Ho. }
  split; [apply keeps_nil| exact RW].
Qed.

End Inst.
