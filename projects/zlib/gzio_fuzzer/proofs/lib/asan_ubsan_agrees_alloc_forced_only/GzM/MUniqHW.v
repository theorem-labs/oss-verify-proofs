(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling Decode RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioNodesFO GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MDriver MApiS MSafeFO MHarnessP MHarness MOkP
  MOkPP MUniqP MUniqA MUniqR MUniqO MUniqH MUniqW MUniqRW MUniqOW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWarm.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section HarnW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).
Local Notation wh := (MUniqA.wh dblocks iblocks).

(** MHarness's premises. *)
Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Local Notation R f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ROWS).
Hypothesis PF80 : pf80 vsnprintf.
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.
Local Notation hci := (hci dblocks iblocks dsinv obound OB WMAX).

(** The node relation; the allocator, inflateInit2 and the stream's blocks from the warm heap. *)
Hypothesis NS_FO : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs.
Hypothesis U_MALLOC_W : u_malloc_w ns.
Hypothesis U_IINIT_W : u_iinit_w iblocks i_init2 ns.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.
(** 1.4: inflateReset keeps the stream's blocks (MUniqRW's [IRES_BLK]: a 'G' handle's first look resets). *)
Hypothesis IRES_BLK : forall is, iblk iblocks (i_reset is) = iblk iblocks is.

(** The write side's rows with the warm heap. *)
Local Notation UW f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid).
Hypothesis UW_PUTC_W : UW uw_putc_w.
Hypothesis UW_PUTS_W : UW uw_puts_w.
Hypothesis UW_FWRITE_W : UW uw_fwrite_w.
Hypothesis UW_FLUSH_W : UW uw_flush_w.
Hypothesis UW_SETPARAMS_W : UW uw_setparams_w.
Hypothesis UW_PRINTF_W : UW uw_printf_w.

(** The read and gzlib rows (GzM/MUniqRW). *)
Local Notation UR f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel ns U_MALLOC_W U_IINIT_W DB_LEN IB_LEN IRES_BLK).
Local Notation ULM f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                           d_end i_init2 i_inflate i_reset i_end ns U_MALLOC_W DB_LEN IB_LEN).
Local Notation UL0 f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                           d_end i_init2 i_inflate i_reset i_end ns).

(** MUniqH's steps that take no allocator fact. *)
Local Notation hci_pre := (MUniqH.hci_pre dblocks iblocks dsinv obound wcost OB WMAX WC WMAX_nn).
Local Notation ok_move := (MUniqH.ok_move dblocks iblocks dsinv obound wcost ns OB WMAX WC WMAX_nn NS_FO).
Local Notation ok_cell := (MUniqH.ok_cell out ns).
Local Notation ok_cell_zero := (MUniqH.ok_cell_zero out ns).
Local Notation ok_vclose := (MUniqH.ok_vclose out ns).
Local Notation ok_close_mv := (MUniqH.ok_close_mv dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate
                                 d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns ROWS OB WMAX WC WMAX_nn
                                 NS_FO).
Local Notation ok_op_none := (MUniqH.ok_op_none strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                i_inflate i_reset i_end gfuel out ns).
Local Notation ok_open := (MUniqH.ok_open dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                             d_params d_end i_init2 i_inflate i_reset i_end gfuel ns ROWS OB WMAX OB0 WMAX_nn CAP NS_FO).
Local Notation ok_gzclose := (MUniqH.ok_gzclose dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate
                                d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns ROWS OB WMAX WC WMAX_nn
                                NS_FO).
Local Notation ok_remove := (MUniqH.ok_remove strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                               i_inflate i_reset i_end out ns NS_FO).

Local Ltac gzr := cbn [gbind gret gunr gzops] in *.

(* ------------------------------------------------------------------------- *)
(* Progress (PROG_G): the steps MUniqH characterizes without it *)
(* ------------------------------------------------------------------------- *)

(** gzclose of a handle from the warm heap at it reaches only guarded nodes (its frees from the warm heap,
    inflateEnd / deflateEnd, the write side's flush): proved at the instance (GzMW/MWRowsGUW). *)
Definition uc_close_w : Prop :=
  forall Y i g s0, 0 <= i <= 2 -> wh (Some g) s0 ->
    prog ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (gzclose gops gfuel (Some g)).
Hypothesis UC_CLOSE_W : uc_close_w.

Lemma okP_bind_ret : forall {A B} (a : A) (f : A -> Monad.M GSt B) (P : GSt -> Model -> Prop) Q,
  ospecP ns P (f a) Q -> ospecP ns P (mbind (mret a) f) Q.
Proof.
  intros A B a f P Q H. eapply ospecP_bind with (Q1 := fun x s mo => x = a /\ P s mo).
  - apply ospecP_ret. intros s mo HP. split; [reflexivity| exact HP].
  - intros x. apply ospecP_pointwise. intros s mo [-> HP]. eapply ospecP_pre; [exact H| intros s' mo' [-> ->]; exact HP].
Qed.

Lemma ospecP_of_map : forall {A B} (m : Monad.M GSt A) (h : A -> B) (P : GSt -> Model -> Prop) Q,
  ospecP ns P (mbind m (fun a => mret (h a))) Q -> ospecP ns P m (fun a s mo => Q (h a) s mo).
Proof.
  intros A B m h P Q [H1 H2]. split; [exact (ospec_of_map ns m h P Q H1)|].
  intros s mo HP. exact (progf_ebind_l ns _ _ mo (H2 s mo HP)).
Qed.

Lemma ok_cellP : forall (P : GSt -> Model -> Prop) i, ospecP ns P (h_vla_open hops i) (fun _ => P).
Proof.
  intros P i. apply ospecP_of; [exact (ok_cell P i)|]. intros s mo _.
  change (h_vla_open hops i) with (g_vla_open i). unfold g_vla_open.
  destruct i; unfold mbind, mpick, mret, ebind; cbn [bind progf]; first [exact I| intros bs; exact I].
Qed.

Lemma ok_cell_zeroP : forall (P : GSt -> Model -> Prop) v,
  ospecP ns P (h_vla_open hops (VZero v)) (fun J s mo => P s mo /\ J = vla_bytes v []).
Proof. intros P v. apply ospecP_of; [exact (ok_cell_zero P v)| intros s mo _; exact I]. Qed.

Lemma ok_vcloseP : forall (P : GSt -> Model -> Prop), ospecP ns P (h_vla_close hops) (fun _ => P).
Proof. intros P. apply ospecP_of; [exact (ok_vclose P)| intros s mo _; exact I]. Qed.

Local Ltac nstepP :=
  cbv beta iota zeta;
  first [ apply okP_bind_ret
        | eapply ospecP_bind; [apply ok_cellP|]; intros ?
        | eapply ospecP_bind; [apply ok_vcloseP|]; intros ?
        | apply ospecP_ret; intros ? ? ->; split; reflexivity ].

Lemma ok_op_noneP : forall o s0, ospecP ns (fun s _ => s = s0) (run_op_p gops hops gfuel None o)
  (fun r s _ => r = (None, stop_null o) /\ s = s0).
Proof.
  intros o s0. destruct o; cbn [run_op_p run_op];
    cbn [gzputc gzputs gzfwrite gzread gzseek gzseek64 gzgetc gzungetc gzgets gzsetparams gzflush gzprintf gzvprintf
         gzoffset gzoffset64 gzrewind gzdirect gzbuffer gzclearerr gzfread gzclose];
    gzr; repeat nstepP.
Qed.

Lemma ok_close_mvP : forall Y i g s0, 0 <= i <= 2 -> wh (Some g) s0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (gzclose gops gfuel (Some g))
    (fun _ s _ => fs_mv (gs_fs s0) (gs_fs s)).
Proof. intros Y i g s0 Hi Wh. exact (ospecP_of ns _ _ _ (ok_close_mv Y i g s0 Hi) (UC_CLOSE_W Y i g s0 Hi Wh)). Qed.

Lemma ok_gzcloseP : forall Y f s4, (forall g, f = Some g -> wh (Some g) s4) ->
  ospecP ns (fun s mo => s = s4 /\ hci Y 2 f s mo) (gzclose gops gfuel f)
    (fun _ s mo => hinv Y s mo /\ fs_mv (gs_fs s4) (gs_fs s) /\ (f = None -> gs_fs s = gs_fs s4)).
Proof.
  intros Y f s4 Wf. apply ospecP_of; [exact (ok_gzclose Y f s4)|].
  destruct f as [g|]; [exact (UC_CLOSE_W Y 2 g s4 ltac:(lia) (Wf g eq_refl))|]. intros s mo _. exact I.
Qed.

Lemma ok_unlinkat_P : forall path flags, pspecP ns (g_unlinkat path flags) (fun _ => True).
Proof.
  intros path flags. unfold g_unlinkat. apply pspecP_get_bind. intros s. cbv zeta.
  destruct (unlink_guard s (bytes_of path) (flags =? AT_REMOVEDIR)); [apply pspecP_unr|].
  eapply pspecP_bind; [apply (pspecP_sys ns _ _ (fun _ => True)); [reflexivity| intros; exact I]|]. intros v _.
  destruct (v =? 0); [| apply pspecP_ret; exact I].
  eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; reflexivity| exact I]|]. intros u _.
  apply pspecP_ret. exact I.
Qed.

Lemma ok_removeP : forall X s0, gs_fds s0 = md_fds0 -> fs_under (gs_fs s0) GZP = false ->
  (fs_under (gs_fs s0) GZP = false -> exists d, fs_lookup (gs_fs s0) GZP = Some d) ->
  ospecP ns (fun s mo => s = s0 /\ own_g X s mo) (remove_path gops hops GZIO_NAME)
    (fun _ s _ => gs_fds s = md_fds0
                  /\ gs_fs s = if fs_under (gs_fs s0) GZP then gs_fs s0 else fs_remove (gs_fs s0) GZP).
Proof.
  intros X s0 H1 H2 H3. apply ospecP_of; [exact (ok_remove X s0 H1 H2 H3)|].
  apply (pspecP_prog ns _ (fun _ => True)). unfold remove_path. cbn [h_unlinkat hzops]. gzr.
  eapply pspecP_bind; [apply ok_unlinkat_P|]. intros r _.
  destruct (r =? - EISDIR_N); [apply ok_unlinkat_P| apply pspecP_ret; exact I].
Qed.

Lemma ns_sub_hw : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs H. exact (nstep_fo_sub _ _ _ _ _ (NS_FO _ _ _ _ _ H)). Qed.

(** The heap warm at a handle; nothing asked of NULL. *)
Definition owh (f : option G) (s : GSt) : Prop :=
  match f with Some g => wh (Some g) s /\ g_again g = 0 | None => True end.   (* 1.4: and [again] 0 *)

(** gzoffset leaves the model state's [gs_p] alone. *)
Lemma ok_offset_P : forall f, pspecP ns (gzoffset gops f) (fun _ => True).
Proof.
  intros [g|]; unfold gzoffset, gzoffset64; gzr; [| apply pspecP_ret; exact I].
  destruct (not_rw g); [apply pspecP_ret; exact I|].
  eapply pspecP_bind;
    [exact (ok_lseek_P strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end ns
              (g_fd g) 0 SEEK_CUR ltac:(whence_tac))|].
  intros [o|e] _; apply pspecP_ret; exact I.
Qed.

(** close leaves the model state's [gs_p] alone. *)
Lemma ok_close_P : forall fd, pspecP ns (c_close gops fd) (fun _ => True).
Proof.
  intros fd. unfold c_close. cbn [gbind gret gzops gsys_close].
  eapply pspecP_bind; [| intros r _; apply pspecP_ret; exact I].
  unfold g_sys_close. cbv zeta. destruct ((fd =? -1) || fd_rangeb fd) eqn:Eg; [| apply pspecP_unr].
  eapply pspecP_bind;
    [apply (pspecP_sys ns _ _ (fun _ => True));
       [destruct (fd =? -1); [reflexivity| cbn [orb] in Eg; gnode_tac]| intros; exact I]|].
  intros v _.
  destruct (v =? 0); [| apply pspecP_ret; exact I].
  eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; reflexivity| exact I]|]. intros u _.
  apply pspecP_ret. exact I.
Qed.

(** A D row over [nstep_fo] with a progress fact proved apart. *)
Lemma ospecP_of_mspec_fo_P : forall {A} (P : GSt -> Model -> Prop) (m : Monad.M GSt A) Q,
  prog ns P m -> mspec_fo P m Q -> ospecP ns P m Q.
Proof. intros A P m Q H2 H1. split; [exact (ospec_of_mspec_fo ns P m Q NS_FO H1)| exact H2]. Qed.

Lemma prog_mkstemp : forall P, prog ns P (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE).
Proof.
  intros P. exact (pspecP_prog ns _ _ P (ok_c_open_P strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                           i_init2 i_inflate i_reset i_end ns GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)).
Qed.

Lemma prog_close : forall P fd, prog ns P (c_close gops fd).
Proof. intros P fd. exact (pspecP_prog ns _ _ P (ok_close_P fd)). Qed.

(* ------------------------------------------------------------------------- *)
(* One call on a handle                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma ok_call_w : forall {A} k (m : option G -> Monad.M GSt (option G * A)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost k hd1 m -> urow_w dblocks iblocks dsinv obound wcost ns k m X U Rr ->
  0 <= k <= KMAX -> 0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
                  /\ exists g', fst r = Some g' /\ Rr (alpha g) (snd r) /\ (X (alpha g) -> alpha g' = U (alpha g))
                                /\ wh (Some g') s /\ g_again g' = 0).
Proof.
  intros A k m X U Rr Y i g s0 Hrow Hu Hk Hi Wh Hag.
  apply ospecP_conj_r; [exact (ok_move k hd1 m Y i g s0 Hrow Hk Hi)|].
  apply ospecP_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo k Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospecP_pre; [exact (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Wh Hag)|].
  intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

Lemma ok_call2_w : forall {B D} k (m : option G -> Monad.M GSt (option G * B * D)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost k hd2 m ->
  urow_w dblocks iblocks dsinv obound wcost ns k (fun f => drop3 (m f)) X U Rr ->
  0 <= k <= KMAX -> 0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
       /\ exists g', fst (fst r) = Some g' /\ Rr (alpha g) (snd (fst r)) /\ (X (alpha g) -> alpha g' = U (alpha g))
                     /\ wh (Some g') s /\ g_again g' = 0).
Proof.
  intros B D k m X U Rr Y i g s0 Hrow Hu Hk Hi Wh Hag.
  apply ospecP_conj_r; [exact (ok_move k hd2 m Y i g s0 Hrow Hk Hi)|].
  apply ospecP_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo k Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospecP_pre;
    [exact (ospecP_of_map (m (Some g)) (fun p => (fst (fst p), snd (fst p))) _ _
              (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Wh Hag))|].
  intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

Lemma ok_calli_w : forall (m : option G -> Monad.M GSt (option G)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost 0 hdi m ->
  urow_w dblocks iblocks dsinv obound wcost ns 0 (fun f => mbind (m f) (fun f' => mret (f', tt))) X U Rr ->
  0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s) /\ exists g', r = Some g' /\ (X (alpha g) -> alpha g' = U (alpha g))
                                                          /\ wh (Some g') s /\ g_again g' = 0).
Proof.
  intros m X U Rr Y i g s0 Hrow Hu Hi Wh Hag.
  assert (Hk : 0 <= 0 <= KMAX) by (unfold KMAX; lia).
  apply ospecP_conj_r; [exact (ok_move 0 hdi m Y i g s0 Hrow Hk Hi)|].
  apply ospecP_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo 0 Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospecP_pre;
    [eapply ospecP_post; [exact (ospecP_of_map (m (Some g)) (fun f' => (f', tt)) _ _
                                  (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Wh Hag))|]|].
  - intros r s' mo' (g' & E & _ & HX & HW & HG). exists g'. split; [exact E|]. split; [exact HX| split; [exact HW| exact HG]].
  - intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(* ------------------------------------------------------------------------- *)
(* One operation                                                             *)
(* ------------------------------------------------------------------------- *)

(** After a call on a handle: its result pair, the file system's move, the two rows' facts, the warm heap. *)
Local Ltac after1 :=
  let f' := fresh "f'" in let r := fresh "r" in
  intros [f' r]; apply ospecP_pointwise; intros ? ? (Hmv & g' & Ef & HR & HX & HW & HG); cbn [fst snd] in Ef, HR, HX;
  subst f'; cbv beta iota.

(** The post, from a row whose result and handle are both pinned. *)
Local Ltac fin_eq HR HX HW HG :=
  split; [assumption|];
  split; [intros Hcj; cbn [fst snd option_map op_abs_some]; try rewrite HR; reflexivity|];
  split; [intros Hcj _; cbn [fst snd option_map op_abs_some]; rewrite (HX I); reflexivity| exact (conj HW HG)].

(** The post, from a row that pins the handle only, of an operation that never stops the call. *)
Local Ltac fin_x HX HW HG :=
  split; [assumption|];
  split; [intros Hcj; reflexivity|];
  split; [intros _ _; cbn [fst option_map op_abs_some]; rewrite (HX I); reflexivity| exact (conj HW HG)].

Lemma ok_op_some_w : forall Y i g o s0, op_ok o -> 0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (run_op_p gops hops gfuel (Some g) o)
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
                  /\ (cj (alpha g) -> snd r = snd (op_abs_some dvalid vsnprintf o (alpha g)))
                  /\ (cj (alpha g) -> gx o (alpha g) ->
                      option_map alpha (fst r) = fst (op_abs_some dvalid vsnprintf o (alpha g)))
                  /\ owh (fst r) s).
Proof.
  intros Y i g o s0 Ho Hi Wh0 Hag. pose proof PF80 as (PFD & PFF & PFC & PFS & PFT).
  assert (HK0 : 0 <= 0 <= KMAX) by (unfold KMAX; lia).
  assert (HK1 : 0 <= 1 <= KMAX) by (unfold KMAX; lia).
  assert (HK80 : 0 <= 80 <= KMAX) by (unfold KMAX; lia).
  Local Ltac fin_pure Wh0 Hag :=
    apply ospecP_ret; intros ? ? [-> _];
    split; [apply fs_mv_refl| split; [intros; reflexivity| split; [intros; reflexivity| exact (conj Wh0 Hag)]]].
  destruct o; cbn [op_ok] in Ho; cbn [run_op_p run_op]; gzr.
  - (* GPutc *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_putc c) (UW_PUTC_W c) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GPuts *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (Hk : 0 <= zlen (upto_nul (vla_bytes v [])) <= KMAX)
      by (unfold zlen, KMAX; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply ospecP_bind;
      [exact (ok_call_w _ _ _ _ _ Y i g s0 (R r_puts (upto_nul (vla_bytes v []))) (UW_PUTS_W (upto_nul (vla_bytes v [])))
                Hk Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GFwrite *)
    destruct Ho as (Hsz & Hn & Hv).
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (Hb : sz * nitems <= zlen (vla_bytes v [])) by (unfold zlen; rewrite vla_len_eq by nia; lia).
    eapply ospecP_bind;
      [exact (ok_call_w (sz * nitems) _ _ _ _ Y i g s0
                (R r_fwrite (vla_bytes v []) sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia))
                (UW_FWRITE_W (vla_bytes v []) sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)) ltac:(unfold KMAX; nia) Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GRead *)
    eapply ospecP_bind; [apply ok_cellP|]. intros J.
    eapply ospecP_bind;
      [exact (ok_call2_w sz _ _ _ _ Y i g s0 (R r_read sz ltac:(lia)) (UR ur_read_w_ok sz ltac:(lia))
                ltac:(unfold KMAX; lia) Hi Wh0 Hag)|].
    intros [[f' r] x]. apply ospecP_pointwise. intros ? ? (Hmv & g' & Ef & HR & HX & HW & HG).
    cbn [fst snd] in Ef, HR, HX. subst f'. cbv beta iota.
    eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->].
    fin_eq HR HX HW HG.
  - (* GSeek *)
    assert (Hp : offset <= POS_MAX) by (unfold POS_MAX; lia).
    eapply ospecP_bind;
      [exact (ok_call_w (Z.max 0 offset) _ _ _ _ Y i g s0 (R r_seek offset whence Hp) (ULM ul_seek_w_ok offset whence Hp)
                ltac:(unfold KMAX; lia) Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [intros Hcj; cbn [fst snd option_map op_abs_some]; rewrite (HR Hcj); reflexivity|].
    split; [intros Hcj _; cbn [fst snd option_map op_abs_some]; rewrite (HX Hcj); reflexivity| exact (conj HW HG)].
  - (* GTell *) fin_pure Wh0 Hag.
  - (* GGetc *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_getc) (UR ur_getc_w_ok) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GUngetc *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_ungetc c) (UR ur_ungetc_w_ok c) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GGets *)
    eapply ospecP_bind; [apply ok_cellP|]. intros J.
    eapply ospecP_bind;
      [exact (ok_call_w sz _ _ _ _ Y i g s0 (R r_gets sz ltac:(lia)) (UR ur_gets_w_ok sz ltac:(lia))
                ltac:(unfold KMAX; lia) Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [intros Hcj; reflexivity|].
    split; [intros _ Hg; cbn [fst option_map op_abs_some]; rewrite (HX Hg); reflexivity| exact (conj HW HG)].
  - (* GSetparams *)
    eapply ospecP_bind;
      [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_setparams level strategy (proj1 Ho) (proj2 Ho))
                (UW_SETPARAMS_W level strategy (proj1 Ho) (proj2 Ho)) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GFlush *)
    eapply ospecP_bind; [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_flush flush) (UW_FLUSH_W flush) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GPrintfD *)
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFD value o Ho))
                (UW_PRINTF_W _ _ (fun o => PFD value o Ho)) HK80 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfF *)
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFF bits o Ho))
                (UW_PRINTF_W _ _ (fun o => PFF bits o Ho)) HK80 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfC *)
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFC c o Ho))
                (UW_PRINTF_W _ _ (fun o => PFC c o Ho)) HK80 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfS *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (HJ16 : zlen (upto_nul (vla_bytes v [])) <= 16)
      by (unfold zlen; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFS _ o HJ16))
                (UW_PRINTF_W _ _ (fun o => PFS _ o HJ16)) HK80 Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfFmt *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (HJ16 : zlen (vla_bytes v []) <= 16) by (unfold zlen; pose proof (vla_len v); lia).
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFT _ o HJ16))
                (UW_PRINTF_W _ _ (fun o => PFT _ o HJ16)) HK80 Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GOffset *)
    eapply ospecP_bind.
    { apply ospecP_conj_r; [exact (ok_move 0 _ _ Y i g s0 (R r_offset) HK0 Hi)|].
      eapply ospecP_pre; [exact (ok_offset_P (Some g) (gs_p s0))| intros s mo [-> _]; reflexivity]. }
    intros x. apply ospecP_pointwise. intros ? ? [Hmv [_ Ep]]. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv| split; [intros; reflexivity| split; [intros; reflexivity|]]].
    cbn [owh fst]. split; [unfold MUniqA.wh; rewrite Ep; exact Wh0| exact Hag].
  - (* GRewind *)
    eapply ospecP_bind; [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_rewind) (ULM ul_rewind_w_ok) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [intros Hcj; reflexivity|].
    split; [intros Hcj _; cbn [fst option_map op_abs_some]; rewrite (HX (proj2 Hcj)); reflexivity| exact (conj HW HG)].
  - (* GEof *) fin_pure Wh0 Hag.
  - (* GDirect *)
    eapply ospecP_bind; [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_direct) (UR ur_direct_w_ok) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GBuffer *)
    eapply ospecP_bind;
      [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_buffer sz ltac:(lia)) (UL0 ul_buffer_w_ok sz ltac:(lia)) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GError *) fin_pure Wh0 Hag.
  - (* GClearerr *)
    eapply ospecP_bind; [exact (ok_calli_w _ _ _ _ Y i g s0 (R r_clearerr) (ULM ul_clearerr_w_ok) Hi Wh0 Hag)|].
    intros f'. apply ospecP_pointwise. intros ? ? (Hmv & g' & Ef & HX & HW & HG). subst f'.
    apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GFread *)
    eapply ospecP_bind; [apply ok_cellP|]. intros J.
    eapply ospecP_bind;
      [exact (ok_call2_w (sz * nitems) _ _ _ _ Y i g s0 (R r_fread sz nitems ltac:(lia) ltac:(lia) ltac:(nia))
                (UR ur_fread_w_ok sz nitems ltac:(lia) ltac:(lia) ltac:(nia)) ltac:(unfold KMAX; nia) Hi Wh0 Hag)|].
    intros [[f' r] x]. apply ospecP_pointwise. intros ? ? (Hmv & g' & Ef & HR & HX & HW & HG).
    cbn [fst snd] in Ef, HR, HX. subst f'. cbv beta iota.
    eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GGetc_ *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_getc) (UR ur_getc_w_ok) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GClose *)
    eapply ospecP_bind; [exact (ok_close_mvP Y i g s0 ltac:(lia) Wh0)|].
    intros [x1 x2]. apply ospecP_pointwise. intros ? ? Hmv. cbv beta iota. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv| split; [intros; reflexivity| split; [intros; reflexivity| exact I]]].
  - (* GVersion *) fin_pure Wh0 Hag.
  - (* GCompileFlags *) fin_pure Wh0 Hag.
  - (* GCrcTable *) fin_pure Wh0 Hag.
  - (* GZError *) fin_pure Wh0 Hag.
Qed.

(** One operation, from [hci] and the warm heap at the handle (MUniqH's [ok_op]). *)
Lemma ok_op_w : forall Y i f o s0, op_ok o -> 0 <= i <= 1 -> owh f s0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i f s mo) (run_op_p gops hops gfuel f o)
    (fun r s mo => hci Y (i + 1) (fst r) s mo /\ fs_mv (gs_fs s0) (gs_fs s)
       /\ (f = None -> gs_fs s = gs_fs s0 /\ fst r = None)
       /\ (ocj (option_map alpha f) -> snd r = snd (op_abs dvalid vsnprintf o (option_map alpha f)))
       /\ (ocj (option_map alpha f) -> ogx o (option_map alpha f) ->
           option_map alpha (fst r) = fst (op_abs dvalid vsnprintf o (option_map alpha f)))
       /\ owh (fst r) s).
Proof.
  intros Y i f o s0 Ho Hi Wf. apply ospecP_conj_r.
  - eapply ospec_pre;
      [apply (ospec_of_mspec_fo ns); [exact NS_FO|
         exact (h_run_op_p dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                  d_end i_init2 i_inflate i_reset i_end gfuel out ROWS PF80 OB WMAX WC WMAX_nn Y i f o Ho Hi)]|].
    intros s mo [_ H]. exact H.
  - destruct f as [g|].
    + eapply ospecP_post; [exact (ok_op_some_w Y i g o s0 Ho Hi (proj1 Wf) (proj2 Wf))|].
      intros r s mo (Hmv & Hst & Hal & HW). split; [exact Hmv|]. split; [intros E; discriminate E|].
      split; [exact Hst|]. split; [exact Hal| exact HW].
    + eapply ospecP_pre; [eapply ospecP_post; [exact (ok_op_noneP o s0)|]|].
      * intros r s mo [-> ->]. split; [apply fs_mv_refl|]. split; [intros _; split; reflexivity|].
        split; [intros; reflexivity|]. split; [intros; reflexivity| exact I].
      * intros s mo [-> _]. reflexivity.
Qed.

(** The call's (at most two) operations from gzopen's handle (or NULL), the heap warm at it (MUniqH's [ok_ops]). *)
Lemma ok_ops_w : forall Y os f s0, Forall op_ok os -> (length os <= 2)%nat ->
  (forall g, f = Some g -> cj (alpha g) /\ c_have (alpha g) = 0) -> owh f s0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y 0 f s mo) (run_ops_p gops hops gfuel f os)
    (fun r s mo => hci Y 2 (fst r) s mo /\ snd r = run_ops_abs dvalid vsnprintf (option_map alpha f) os
                   /\ fs_mv (gs_fs s0) (gs_fs s) /\ (f = None -> gs_fs s = gs_fs s0 /\ fst r = None) /\ owh (fst r) s).
Proof.
  intros Y os f s0 Hok Hlen Hf Wf.
  assert (Hcj : ocj (option_map alpha f)) by (destruct f as [g|]; [exact (proj1 (Hf g eq_refl))| exact I]).
  assert (Hgx : forall o, ogx o (option_map alpha f)).
  { intros o. destruct f as [g|]; [|exact I]. destruct o; cbn [ogx gx option_map]; first [exact I| exact (proj2 (Hf g eq_refl))]. }
  assert (Hmono : forall j f' s mo, 0 <= j <= 2 -> hci Y j f' s mo -> hci Y 2 f' s mo)
    by (intros j f' s mo Hj H; exact (hci_mono dblocks iblocks dsinv obound OB WMAX WMAX_nn Y j 2 f' s mo Hj H)).
  destruct os as [|o1 [|o2 [|o3 os]]]; cbn [length] in Hlen; [| | | lia].
  - (* no operation *)
    cbn [run_ops_p]. gzr. apply ospecP_ret. intros s mo [-> Hc]. cbn [fst snd run_ops_abs].
    split; [exact (Hmono 0 f s0 mo ltac:(lia) Hc)|]. split; [reflexivity|].
    split; [apply fs_mv_refl| split; [intros E; split; [reflexivity| exact E]| exact Wf]].
  - (* one *)
    inversion Hok as [|? ? Ho1 _]; subst.
    cbn [run_ops_p]. gzr.
    eapply ospecP_bind; [apply (ok_op_w Y 0 f o1 s0 Ho1); [lia| exact Wf]|].
    intros [f1 st1]. apply ospecP_pointwise. intros s1 mo1 (Hc1 & Hmv1 & Hn1 & Hst1 & _ & W1).
    cbn [fst snd] in Hc1, Hn1, Hst1, W1. cbv beta iota. rewrite (Hst1 Hcj). cbn [run_ops_abs].
    destruct (snd (op_abs dvalid vsnprintf o1 (option_map alpha f))).
    + apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| split; [exact Hn1| exact W1]].
    + cbn [run_ops_p]. gzr. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| split; [exact Hn1| exact W1]].
  - (* two *)
    inversion Hok as [|? ? Ho1 Hok']; subst. inversion Hok' as [|? ? Ho2 _]; subst.
    cbn [run_ops_p]. gzr.
    eapply ospecP_bind; [apply (ok_op_w Y 0 f o1 s0 Ho1); [lia| exact Wf]|].
    intros [f1 st1]. apply ospecP_pointwise. intros s1 mo1 (Hc1 & Hmv1 & Hn1 & Hst1 & Hal1 & W1).
    cbn [fst snd] in Hc1, Hn1, Hst1, Hal1, W1. cbv beta iota. rewrite (Hst1 Hcj). cbn [run_ops_abs].
    destruct (snd (op_abs dvalid vsnprintf o1 (option_map alpha f))).
    + apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| split; [exact Hn1| exact W1]].
    + rewrite <- (Hal1 Hcj (Hgx o1)).
      assert (Hcj1 : ocj (option_map alpha f1)) by (rewrite (Hal1 Hcj (Hgx o1)); apply ocj_op; exact Hcj).
      eapply ospecP_bind;
        [eapply ospecP_pre; [apply (ok_op_w Y 1 f1 o2 s1 Ho2); [lia| exact W1]| intros s mo [-> ->]; split; [reflexivity| exact Hc1]]|].
      intros [f2 st2]. apply ospecP_pointwise. intros s2 mo2 (Hc2 & Hmv2 & Hn2 & Hst2 & _ & W2).
      cbn [fst snd] in Hc2, Hn2, Hst2, W2. cbv beta iota. rewrite (Hst2 Hcj1).
      assert (Hn12 : f = None -> gs_fs s2 = gs_fs s0 /\ f2 = None).
      { intros E. destruct (Hn1 E) as [E1 E2]. destruct (Hn2 E2) as [E3 E4]. split; [rewrite E3; exact E1| exact E4]. }
      destruct (snd (op_abs dvalid vsnprintf o2 (option_map alpha f1))).
      * apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Hc2|]. split; [reflexivity|]. split; [exact (fs_mv_trans _ _ _ Hmv1 Hmv2)| split; [exact Hn12| exact W2]].
      * cbn [run_ops_p]. gzr. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Hc2|]. split; [reflexivity|]. split; [exact (fs_mv_trans _ _ _ Hmv1 Hmv2)| split; [exact Hn12| exact W2]].
Qed.

(* ------------------------------------------------------------------------- *)
(* One call                                                                  *)
(* ------------------------------------------------------------------------- *)

(** gzopen from lps's starting table and a warm heap with no block live: MUniqH's [ok_open], MUniqOW's [ok_gzopen_aw]
    and MUniqRW's [ok_gzopen_w] together. *)
Lemma ok_gzopen_all : forall Y mode s2, gs_fds s2 = md_fds0 -> fs_under (gs_fs s2) GZP = false ->
  (fs_under (gs_fs s2) GZP = true -> fs_lookup (gs_fs s2) GZP = None) ->
  (fs_under (gs_fs s2) GZP = false -> fs_lookup (gs_fs s2) GZP = Some []) ->
  warm [] (Prog.ps_m (gs_p s2)) ->
  ospecP ns (fun s mo => s = s2 /\ own_g Y s mo) (gzopen gops GZIO_NAME mode)
    (fun f s mo => (hci Y 0 f s mo
                    /\ (gs_fs s = gs_fs s2 \/ (fs_under (gs_fs s2) GZP = false /\ gs_fs s = fs_set (gs_fs s2) GZP [])))
                   /\ (option_map alpha f = gzopen_abs (fs_under (gs_fs s2) GZP) mode
                       /\ (forall g, f = Some g -> g_again g = 0))
                   /\ match f with Some g => wh (Some g) s | None => True end).
Proof.
  intros Y mode s2 Hfds2 Hfs2 Hu1 Hu0 W2.
  assert (Hemp2 : forall dd, fs_lookup (gs_fs s2) GZP = Some dd -> dd = []).
  { intros dd. destruct (fs_under (gs_fs s2) GZP) eqn:U; [rewrite (Hu1 eq_refl)| rewrite (Hu0 eq_refl)];
      intros E; [discriminate E| injection E as <-; reflexivity]. }
  apply ospecP_conj_r; [exact (ok_open Y mode s2 Hfds2 Hfs2 Hemp2)|].
  apply ospecP_conj_r.
  - exact (ok_gzopen_aw strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end ns
             NS_FO U_MALLOC_W Y mode s2 Hfds2 Hu1 Hu0 W2).
  - eapply ospecP_pre;
      [eapply ospecP_post;
         [exact (ok_gzopen_w dblocks iblocks obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                   i_init2 i_inflate i_reset i_end ns U_MALLOC_W DB_LEN IB_LEN GZIO_NAME mode s2
                   ltac:(pose proof h_gzn_len as Hz; unfold zlen in *; unfold WARM_N; lia) W2)|]|].
    + intros f s mo H. destruct f; exact H.
    + intros s mo [-> _]. reflexivity.
Qed.

(** gzopen's progress from a warm heap with no block live (MUniqRW's [ok_gzopen_w]). *)
Lemma prog_gzopen : forall Y mode s2, warm [] (Prog.ps_m (gs_p s2)) ->
  prog ns (fun s mo => s = s2 /\ own_g Y s mo) (gzopen gops GZIO_NAME mode).
Proof.
  intros Y mode s2 W2. intros s mo [-> _].
  exact (ospecP_prog ns _ _ _ (ok_gzopen_w dblocks iblocks obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                                 d_params d_end i_init2 i_inflate i_reset i_end ns U_MALLOC_W DB_LEN IB_LEN GZIO_NAME
                                 mode s2 ltac:(pose proof h_gzn_len as Hz; unfold zlen in *; unfold WARM_N; lia) W2)
           s2 mo eq_refl).
Qed.

(** Every Ok path of one patched call from [hinv] and a warm heap with no block live: [call_abs]'s result, lps's
    starting fd table, [fs_end]'s file system, and [hinv] again (MUniqH's [ok_fuzz_one]). *)
Theorem ok_fuzz_one_w : forall Y d s0, Forall (fun b => 0 <= b < 256) d -> warm [] (Prog.ps_m (gs_p s0)) ->
  ospecP ns (fun s mo => s = s0 /\ hinv Y s mo) (fuzz_one_p gops hops gfuel d)
    (fun r s mo => r = call_abs dvalid vsnprintf d (gs_fs s0) /\ gs_fds s = md_fds0 /\ gs_fs s = fs_end (gs_fs s0)
                   /\ hinv Y s mo).
Proof.
  intros Y d s0 Hd W0. destruct (dec_plan_ok d Hd) as [Hops Hlen].
  apply ospecP_pointwise. intros s mo [<- Hinv]. pose proof Hinv as (Ho & Hfds & Hfs).
  unfold fuzz_one_p, call_abs, fs_end. gzr.
  set (mode := upto_nul (vla_bytes (p_mode (dec_plan d)) [])).
  (* the sealed mkstemp *)
  eapply ospecP_bind;
    [eapply ospecP_pre;
       [apply ospecP_of_mspec_fo_P; [apply prog_mkstemp|
          exact (h_c_mkstemp strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                   i_end Y s Hfds)]|
        intros s' mo' [-> ->]; split; [reflexivity| exact Ho]]|].
  intros rfd. apply ospecP_pointwise. intros s1 mo1 (Ho1 & [(U & -> & Es1) | (U & (e & ->) & Es1)]); cbv beta iota.
  - (* the temp file created; its fd closed *)
    subst s1.
    assert (Hl3 : fd_lookup (gs_fds (open_ghost GZP MKF 3 s)) (wz 3) = Some (open_entry GZP MKF))
      by (unfold open_ghost; cbn [gs_fds set_ghost]; rewrite Hfds; reflexivity).
    eapply ospecP_bind;
      [eapply ospecP_pre;
         [apply ospecP_of_mspec_fo_P; [apply prog_close|
            exact (h_c_close3 strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                     i_end Y (open_entry GZP MKF) (open_ghost GZP MKF 3 s) Hl3)]|
          intros s' mo' [-> ->]; split; [reflexivity| exact Ho1]]|].
    intros u. apply ospecP_pointwise. intros s2 mo2 [Ho2 Es2]. unfold fuzz_rest_p. gzr. cbv beta zeta.
    assert (Hfds2 : gs_fds s2 = md_fds0).
    { rewrite Es2. unfold close_ghost, open_ghost. cbn [gs_fds set_ghost]. rewrite Hfds.
      apply md_remove_insert. exact h_lookup0. }
    assert (Hfs2 : gs_fs s2 = fs_set (gs_fs s) GZP []) by (rewrite Es2; reflexivity).
    assert (Hu2 : fs_under (gs_fs s2) GZP = false) by (rewrite Hfs2, h_under_set; exact U).
    assert (Hl2 : fs_lookup (gs_fs s2) GZP = Some []) by (rewrite Hfs2; apply h_lookup_set_self).
    assert (Hok2 : gz_fs_ok (gs_fs s2)) by (apply fsok_of_notunder; exact Hu2).
    assert (W2 : warm [] (Prog.ps_m (gs_p s2))) by (rewrite Es2; exact W0).
    (* the mode cell, gzopen *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros m. cbv beta. apply ospecP_pure. intros Em. fold mode in Em.
    subst m.
    eapply ospecP_bind.
    { eapply ospecP_pre;
        [exact (ok_gzopen_all Y mode s2 Hfds2 Hu2 (fun E => ltac:(rewrite Hu2 in E; discriminate E)) (fun _ => Hl2) W2)|].
      intros s' mo' [-> ->]. split; [reflexivity| exact Ho2]. }
    intros f. apply ospecP_pointwise. intros s3 mo3 [[Hc3 Hfs3] [[Habs Hag3] W3]]. rewrite Hu2 in Habs.
    assert (Hfr : forall g, f = Some g -> cj (alpha g) /\ c_have (alpha g) = 0)
      by (intros g Eg; subst f; exact (gzopen_abs_fresh _ _ _ (eq_sym Habs))).
    assert (W3' : owh f s3) by (destruct f as [g|]; [exact (conj W3 (Hag3 g eq_refl))| exact I]).
    (* the operations *)
    eapply ospecP_bind;
      [eapply ospecP_pre; [exact (ok_ops_w Y (p_ops (dec_plan d)) f s3 Hops Hlen Hfr W3')|
                          intros s' mo' [-> ->]; split; [reflexivity| exact Hc3]]|].
    intros [f' stop]. apply ospecP_pointwise. intros s4 mo4 (Hc4 & Hst & Hmv4 & _ & W4). cbn [fst snd] in Hc4, Hst, W4.
    cbv beta iota.
    (* gzclose *)
    eapply ospecP_bind; [eapply ospecP_pre; [exact (ok_gzcloseP Y f' s4 (fun g E => ltac:(rewrite E in W4; exact (proj1 W4))))| intros s' mo' [-> ->]; split; [reflexivity| exact Hc4]]|].
    intros r. apply ospecP_pointwise. intros s5 mo5 (Hinv5 & Hmv5 & _). pose proof Hinv5 as (Ho5 & Hfds5 & Hok5).
    assert (Hmv3 : fs_mv (gs_fs s2) (gs_fs s3)).
    { destruct Hfs3 as [E|(_ & E)]; [left; exact E| right; exists []; exact E]. }
    destruct (fs_mv_set (gs_fs s) [] (gs_fs s5)
                ltac:(rewrite <- Hfs2; exact (fs_mv_trans _ _ _ (fs_mv_trans _ _ _ Hmv3 Hmv4) Hmv5))) as [d' E5].
    assert (Hu5 : fs_under (gs_fs s5) GZP = false) by (rewrite E5, h_under_set; exact U).
    assert (Hex5 : fs_under (gs_fs s5) GZP = false -> exists d0, fs_lookup (gs_fs s5) GZP = Some d0)
      by (intros _; exists d'; rewrite E5; apply h_lookup_set_self).
    (* the remove *)
    eapply ospecP_bind;
      [eapply ospecP_pre;
         [apply ospecP_conj;
            [ exact (ok_removeP Y s5 Hfds5 Hu5 Hex5)
            | apply (ospec_of_mspec_fo ns); [exact NS_FO|
                exact (h_remove strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                         i_end out Y s5 Hfds5 Hu5)] ]|
          intros s' mo' [-> ->]; split; [reflexivity| exact Ho5]]|].
    intros r2. apply ospecP_pointwise. intros s6 mo6 [[Hfds6 Hfs6] Hinv6]. rewrite Hu5 in Hfs6.
    eapply ospecP_bind; [apply ok_vcloseP|]. intros u2. apply ospecP_ret. intros s' mo' [-> ->].
    split; [rewrite Hst, Habs, U; reflexivity|]. split; [exact Hfds6|]. split; [|exact Hinv6].
    rewrite U, Hfs6, E5. apply fs_remove_set_any.
  - (* an implied directory: the create refused, the call returns 0 at once (patch 05) *)
    subst s1. apply ospecP_ret. intros s' mo' [-> ->].
    rewrite U. split; [reflexivity|]. split; [exact Hfds|]. split; [reflexivity|]. split; [exact Ho1|].
    split; [exact Hfds| exact Hfs].
Qed.

(** (A1)'s uniqueness at this instance from the warm heap: two Ok paths of one patched call from [hinv] states with
    a warm heap with no block live, whose kernels hold the same file system, end with the same result, the same fd
    table and the same file system (MUniqH's [gz_harness_unique]). *)
Theorem gz_harness_unique_w : forall Y1 Y2 d s1 s2 mo1 mo2 r1 r2 s1' s2' mo1' mo2',
  Forall (fun b => 0 <= b < 256) d -> hinv Y1 s1 mo1 -> hinv Y2 s2 mo2 ->
  warm [] (Prog.ps_m (gs_p s1)) -> warm [] (Prog.ps_m (gs_p s2)) ->
  m_fds mo1 = m_fds mo2 -> m_fs mo1 = m_fs mo2 ->
  hpath gops hops gfuel ns d s1 mo1 r1 s1' mo1' -> hpath gops hops gfuel ns d s2 mo2 r2 s2' mo2' ->
  r1 = r2 /\ m_fds mo1' = m_fds mo2' /\ m_fs mo1' = m_fs mo2'.
Proof.
  intros Y1 Y2 d s1 s2 mo1 mo2 r1 r2 s1' s2' mo1' mo2' Hd H1 H2 W1 W2 _ Efs P1 P2.
  destruct (proj1 (ok_fuzz_one_w Y1 d s1 Hd W1) s1 mo1 [] r1 s1' mo1' (conj eq_refl H1) P1) as (R1 & F1 & S1 & I1).
  destruct (proj1 (ok_fuzz_one_w Y2 d s2 Hd W2) s2 mo2 [] r2 s2' mo2' (conj eq_refl H2) P2) as (R2 & F2 & S2 & I2).
  destruct (own_g_ghost _ _ _ (proj1 H1)) as [_ G1]. destruct (own_g_ghost _ _ _ (proj1 H2)) as [_ G2].
  destruct (own_g_ghost _ _ _ (proj1 I1)) as [G1f G1s]. destruct (own_g_ghost _ _ _ (proj1 I2)) as [G2f G2s].
  assert (E : gs_fs s1 = gs_fs s2) by (rewrite <- G1, <- G2; exact Efs).
  split; [rewrite R1, R2, E; reflexivity|].
  split; [rewrite G1f, G2f, F1, F2; reflexivity| rewrite G1s, G2s, S1, S2, E; reflexivity].
Qed.

End HarnW.
