(** * GzInst.GzEnvW — the plain instance's [env] / [frame] / [client] at GzStW (       ,     (ii) /    's instance
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
      layer; gzio row 1 under R1 at alloc_forced_cfg; DRAFT in        's R1 twin)

    GzEnv's [genv] ends with GzSt's [gfd_ok]: every read fd reads an EMPTY file, every write fd has room below
    2^62.  At GzStW the GZP's read fd reads a file of any content, so [genv] fails from that gzopen on, and no
    callee contract at [gzopsW] can be stated over it (        16:47Z,                          ).
    - [gclean s]: the ghost with its fd table emptied.  [gfd_ok] holds of it ([gfd_ok_gclean]), and [genv] reads
      the ghost only through [gfd_ok] and the heap [gs_p], which [gclean] keeps.
    - [genvW]: GzEnv's [genv] at [gclean s], and the thread's locale pointer at [RATP - 48] ([loc_cell]: musl's
      strerror loads it, g-residue 16:52Z; start-up leaves [libc.global_locale] there).
    - [gclientW]: GzEnv's [gclient], away from that cell.
    - [gframeW]: GzEnv's [gframe] at the cleaned ghosts (its [ghost_keep] then holds of any two), and every fd that
      reads a held file still does ([rd_file], MReadG's; R0's [rd_frame]).  The write side's ghost facts ([wr_ok])
      are the write walks' to choose (   ).
    The laws carry over from GzEnv's by [env_laws_f] and its neighbours: each law of the mapped [env] / [frame] /
    [client] is the law at [f s], with [K] a preorder, a memory fact [Pm] that owned, stack and client writes keep,
    and a client side condition [Cx]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzBrLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The laws through a map of the state                                       *)
(* ------------------------------------------------------------------------- *)

Section Map.
Variable segs : list Segment.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable f : St -> St.
Variable K : St -> St -> Prop.
Variable Pm : mem -> Prop.
Variable Cx : Z -> Z -> Prop.
Hypothesis K_refl : forall s, K s s.
Hypothesis K_trans : forall s1 s2 s3, K s1 s2 -> K s2 s3 -> K s1 s3.
Hypothesis Pm_own : forall c s m m' O sp tp lo, env c s m O sp tp lo -> Pm m ->
  munch ((lo, bv_unsigned sp) :: fp_of addr O) m m' -> wmono segs m m' -> Pm m'.
Hypothesis Pm_client : forall c s m m' O sp tp lo E n, env c s m O sp tp lo -> Pm m -> client c s sp E n -> Cx E n ->
  munch [(E, E + n)] m m' -> wmono segs m m' -> Pm m'.

Definition env_f (c : Cl) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  env c (f s) m O sp tp lo /\ Pm m.
Definition frame_f (c : Cl) (s s' : St) (m m' : mem) (sp : word) (X : list (Z * Z)) : Prop :=
  frame c (f s) (f s') m m' sp X /\ K s s'.
Definition client_f (c : Cl) (s : St) (sp : word) (A n : Z) : Prop := client c (f s) sp A n /\ Cx A n.

Lemma env_laws_f : env_laws segs addr env frame client -> env_laws segs addr env_f frame_f client_f.
Proof.
  intros (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14).
  unfold env_f, frame_f, client_f.
  split; [intros c s m O sp tp lo [H _]; exact (L1 c (f s) m O sp tp lo H)|].
  split; [intros c s m O sp tp lo [H _]; exact (L2 c (f s) m O sp tp lo H)|].
  split; [intros c s m O sp tp lo [H _]; exact (L3 c (f s) m O sp tp lo H)|].
  split; [intros c s m O O' sp tp lo HP [H Hm]; exact (conj (L4 c (f s) m O O' sp tp lo HP H) Hm)|].
  split.
  { intros c s m m' O sp tp lo [H Hm] MU WM MI. destruct (L5 c (f s) m m' O sp tp lo H MU WM MI) as [E F].
    split; [exact (conj E (Pm_own c (f s) m m' O sp tp lo H Hm MU WM))| split; [exact F| apply K_refl]]. }
  split.
  { intros c s m m' O sp sp' tp lo [H Hm] Hsp MU WM MI.
    exact (conj (L6 c (f s) m m' O sp sp' tp lo H Hsp MU WM MI) (Pm_own c (f s) m m' O sp tp lo H Hm MU WM)). }
  split.
  { intros c s m O sp sp' tp lo s0 m0 O0 [H Hm] [H0 _] Hle Hstk.
    exact (conj (L7 c (f s) m O sp sp' tp lo (f s0) m0 O0 H H0 Hle Hstk) Hm). }
  split.
  { intros c s m m' sp X lo' MU WM (O & tp & lo & [H _] & Hl). split; [| apply K_refl].
    apply (L8 c (f s) m m' sp X lo' MU WM). exists O, tp, lo. split; [exact H| exact Hl]. }
  split; [intros c s m sp X; split; [apply L9| apply K_refl]|].
  split.
  { intros c s1 s2 s3 m1 m2 m3 sp X [F1 K1] [F2 K2].
    split; [exact (L10 c (f s1) (f s2) (f s3) m1 m2 m3 sp X F1 F2)| exact (K_trans s1 s2 s3 K1 K2)]. }
  split.
  { intros c s s' m m' sp sp' X X' [F Kk] Hsp HX. split; [exact (L11 c (f s) (f s') m m' sp sp' X X' F Hsp HX)| exact Kk]. }
  split; [intros c s s' m m' sp X x [F _] Hsp Ho; exact (L12 c (f s) (f s') m m' sp X x F Hsp Ho)|].
  split; [intros c s m O sp tp lo E n [H _] [Hc _]; exact (L13 c (f s) m O sp tp lo E n H Hc)|].
  intros c s m m' O sp tp lo E n [H Hm] [Hc Hx] MU WM MI.
  destruct (L14 c (f s) m m' O sp tp lo E n H Hc MU WM MI) as [E' F].
  split; [exact (conj E' (Pm_client c (f s) m m' O sp tp lo E n H Hm Hc Hx MU WM))| split; [exact F| apply K_refl]].
Qed.

Lemma client_laws_f : client_laws env frame client -> client_laws env_f frame_f client_f.
Proof.
  intros (C1 & C2 & C3). unfold env_f, frame_f, client_f.
  split; [intros c s s' m m' sp X E n [F _] [H Hx]; exact (conj (C1 c (f s) (f s') m m' sp X E n F H) Hx)|].
  split; [intros c s s' m m' sp X E n x [F _] [H _] Hx Ho; exact (C2 c (f s) (f s') m m' sp X E n x F H Hx Ho)|].
  intros c s m O sp tp lo E n [H _] [Hc _]. exact (C3 c (f s) m O sp tp lo E n H Hc).
Qed.

Lemma law_client_sp_f : law_client_sp client -> law_client_sp client_f.
Proof. intros L c s sp sp' E n [H Hx] Hsp. exact (conj (L c (f s) sp sp' E n H Hsp) Hx). Qed.

Lemma law_heap_below_f : law_heap_below addr env -> law_heap_below addr env_f.
Proof. intros L c s m O sp tp lo [H _]. exact (L c (f s) m O sp tp lo H). Qed.

Lemma law_relro_f : forall lo_r hi_r, law_relro env lo_r hi_r -> law_relro env_f lo_r hi_r.
Proof. intros lo_r hi_r L c s m O sp tp lo [H _]. exact (L c (f s) m O sp tp lo H). Qed.

Lemma law_heap_img_f : forall a b, law_heap_img addr env a b -> law_heap_img addr env_f a b.
Proof. intros a b L c s m O sp tp lo [H _]. exact (L c (f s) m O sp tp lo H). Qed.

Lemma law_owned_align_f : law_owned_align addr env -> law_owned_align addr env_f.
Proof. intros L c s m O sp tp lo [H _]. exact (L c (f s) m O sp tp lo H). Qed.

Lemma law_owned_slack_f : law_owned_slack segs addr env -> law_owned_slack segs addr env_f.
Proof. intros L c s m O sp tp lo [H _]. exact (L c (f s) m O sp tp lo H). Qed.

Lemma law_lo_img_f : forall h, law_lo_img env h -> law_lo_img env_f h.
Proof. intros h L c s m O sp tp lo [H _]. exact (L c (f s) m O sp tp lo H). Qed.

Lemma law_sp_bound_f : law_sp_bound env -> law_sp_bound env_f.
Proof. intros L c s m O sp tp lo [H _]. exact (L c (f s) m O sp tp lo H). Qed.

(** A ghost predicate [K] keeps is kept by every frame. *)
Lemma law_rd_frame_f : forall (P : St -> Z -> Prop), (forall s s' fd, K s s' -> P s fd -> P s' fd) ->
  law_rd_frame frame_f P.
Proof. intros P HP c s s' m m' sp X fd [_ Kk] H. exact (HP s s' fd Kk H). Qed.

End Map.

(* ------------------------------------------------------------------------- *)
(* The instance at GzStW                                                     *)
(* ------------------------------------------------------------------------- *)

(** The ghost with no fd. *)
Definition gclean (s : GSt) : GSt := set_ghost [] (gs_fs s) s.

Lemma gclean_p : forall s, gs_p (gclean s) = gs_p s.
Proof. reflexivity. Qed.

Lemma gclean_idem : forall s, gclean (gclean s) = gclean s.
Proof. reflexivity. Qed.

(** A state change that keeps the heap and the file system leaves the cleaned ghost as it was. *)
Lemma gclean_same : forall s s', gs_p s' = gs_p s -> gs_fs s' = gs_fs s -> gclean s' = gclean s.
Proof. intros [p fds fs] [p' fds' fs'] Ep Efs. cbn in *. subst. reflexivity. Qed.

Lemma gfd_ok_gclean : forall s, gfd_ok (gclean s).
Proof.
  intros s. apply gfd_ok_nofile. intros w p off. unfold gclean, set_ghost. cbn [gs_fds].
  repeat split; discriminate.
Qed.

Lemma ghost_keep_gclean : forall s s', ghost_keep (gclean s) (gclean s').
Proof.
  intros s s'. pose proof (gfd_ok_gclean s') as [R W]. split; intros fd _; [apply R| apply W].
Qed.

(** What every call keeps of the ghost at GzStW: an fd that reads a held file still does. *)
Definition rd_keepW (s s' : GSt) : Prop := forall fd, rd_file s fd -> rd_file s' fd.

Lemma rd_keepW_refl : forall s, rd_keepW s s.
Proof. intros s fd H. exact H. Qed.

Lemma rd_keepW_trans : forall s1 s2 s3, rd_keepW s1 s2 -> rd_keepW s2 s3 -> rd_keepW s1 s3.
Proof. intros s1 s2 s3 H1 H2 fd H. exact (H2 fd (H1 fd H)). Qed.

(** The thread's locale pointer (musl's [__pthread_self()->locale], at tp - 48): [libc.global_locale], whose
    [cat[LC_MESSAGES]] strerror reads (g-residue 16:52Z). *)
Definition LOCALE_CELL : Z := RATP - 48.
Definition GLOBAL_LOCALE : Z := (symaddr (Symbols.Ubsan.s___libc + 0x38)%Z).
Definition loc_cell (m : mem) : Prop := rw_cells usegs m LOCALE_CELL [C8 (wz GLOBAL_LOCALE)].

(** A client range away from the locale cell. *)
Definition loc_away (A n : Z) : Prop := A + n <= LOCALE_CELL \/ LOCALE_CELL + 8 <= A.

Lemma disjoint_from_Forall : forall W a n, Forall (fun iv => a + n <= fst iv \/ snd iv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[l h] W IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn in H1. split; [lia| exact (IH a n H2)].
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The cell is in the image's statics, below the stack and apart from every heap block. *)
Lemma loc_own : forall c s m m' O sp tp lo, genv c s m O sp tp lo -> loc_cell m ->
  munch ((lo, bv_unsigned sp) :: fp_of gaddr O) m m' -> wmono usegs m m' -> loc_cell m'.
Proof.
  intros c s m m' O sp tp lo E L MU WM. unfold loc_cell in *.
  apply (rw_cells_agree_munch m m' LOCALE_CELL [C8 (wz GLOBAL_LOCALE)] _ L MU WM).
  intros a Ha. cbn [cells_size csize] in Ha.
  pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _).
  cbn [outside]. split; [unfold LOCALE_CELL, RATP, GLOBALS_TOP in *; lia|].
  apply (disjoint_outside _ LOCALE_CELL 8); [| lia].
  apply disjoint_from_Forall. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & K).
  unfold LOCALE_CELL, RATP in *. lia.
Qed.

Lemma loc_client : forall (c : gcl) (s : GSt) m m' (O : list (gptr * Z)) (sp tp : word) (lo : Z) E n,
  genv c s m O sp tp lo -> loc_cell m -> gclient c s sp E n -> loc_away E n ->
  munch [(E, E + n)] m m' -> wmono usegs m m' -> loc_cell m'.
Proof.
  intros c s m m' O sp tp lo E n _ L _ Hx MU WM. unfold loc_cell in *.
  apply (rw_cells_agree_munch m m' LOCALE_CELL [C8 (wz GLOBAL_LOCALE)] _ L MU WM).
  intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. split; [unfold loc_away in Hx; lia| exact I].
Qed.

Definition genvW : gcl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop := env_f genv gclean loc_cell.
Definition gframeW : gcl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop :=
  frame_f gframe gclean rd_keepW.
Definition gclientW : gcl -> GSt -> word -> Z -> Z -> Prop := client_f gclient gclean loc_away.

Lemma genvW_genv : forall c s m O sp tp lo, genvW c s m O sp tp lo <-> genv c (gclean s) m O sp tp lo /\ loc_cell m.
Proof. reflexivity. Qed.

Lemma gframeW_gframe : forall c s s' m m' sp X,
  gframeW c s s' m m' sp X <-> gframe c (gclean s) (gclean s') m m' sp X /\ rd_keepW s s'.
Proof. reflexivity. Qed.

(** [gclient] does not read the state. *)
Lemma gclientW_gclient : forall c s sp A n, gclientW c s sp A n <-> gclient c s sp A n /\ loc_away A n.
Proof. reflexivity. Qed.

Lemma gW_env_laws : env_laws usegs gaddr genvW gframeW gclientW.
Proof.
  unfold genvW, gframeW, gclientW. apply env_laws_f.
  - exact rd_keepW_refl.
  - exact rd_keepW_trans.
  - exact loc_own.
  - exact loc_client.
  - exact g_env_laws.
Qed.

Lemma gW_client_laws : client_laws genvW gframeW gclientW.
Proof. unfold genvW, gframeW, gclientW. apply client_laws_f. exact g_client_laws. Qed.

Lemma gW_rd_frame : law_rd_frame gframeW rd_file.
Proof. unfold gframeW. apply law_rd_frame_f. intros s s' fd Kk H. exact (Kk fd H). Qed.

(** GzEnv's other laws, at the W triple. *)
Lemma gW_client_sp : law_client_sp gclientW.
Proof. unfold gclientW. apply law_client_sp_f. exact g_client_sp. Qed.

Lemma gW_heap_below : law_heap_below gaddr genvW.
Proof. unfold genvW. apply law_heap_below_f. exact g_heap_below. Qed.

Lemma gW_relro : law_relro genvW RELRO_LO RELRO_HI.
Proof. unfold genvW. apply law_relro_f. exact g_relro. Qed.

Lemma gW_heap_img : law_heap_img gaddr genvW 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Proof. unfold genvW. apply law_heap_img_f. exact g_heap_img. Qed.

Lemma gW_owned_align : law_owned_align gaddr genvW.
Proof. unfold genvW. apply law_owned_align_f. exact g_owned_align. Qed.

Lemma gW_owned_slack : law_owned_slack usegs gaddr genvW.
Proof. unfold genvW. apply law_owned_slack_f. exact g_owned_slack. Qed.

Lemma gW_lo_img : law_lo_img genvW (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Proof. unfold genvW. apply law_lo_img_f. exact g_lo_img. Qed.

Lemma gW_sp_bound : law_sp_bound genvW.
Proof. unfold genvW. apply law_sp_bound_f. exact g_sp_bound. Qed.

(** The env facts g-residue's strerror walk takes (16:52Z): the memory invariant, the main thread's tp, the locale
    cell. *)
Lemma gW_env_facts : forall c s m O sp tp lo, genvW c s m O sp tp lo ->
  mem_inv usegs m /\ tp = wz RATP /\ rw_cells usegs m (RATP - 48) [C8 (wz (symaddr (Symbols.Ubsan.s___libc + 0x38)%Z))].
Proof.
  intros c s m O sp tp lo [E L]. pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & MI & _).
  split; [exact MI| split; [exact TP| exact L]].
Qed.

(** A step that keeps the heap and the file system and keeps every [rd_file]: GzEnv's [gframe] at the same cleaned
    ghost. *)
Lemma gframeW_of : forall c s s' m m' sp X, gframe c (gclean s) (gclean s) m m' sp X ->
  gs_p s' = gs_p s -> gs_fs s' = gs_fs s -> rd_keepW s s' -> gframeW c s s' m m' sp X.
Proof.
  intros c s s' m m' sp X F Ep Efs Kk. split; [| exact Kk]. rewrite (gclean_same s s' Ep Efs). exact F.
Qed.

End WithCeiling.
