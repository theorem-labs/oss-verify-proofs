(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzCanon.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The fresh-junk lemma on deflate                                           *)
(* ------------------------------------------------------------------------- *)

(** A deflate call's stream: [inb] from offset 0, [ao] bytes of room (GzW/DInstance's [call_strm]). *)
Definition d_call (x : deflate_state) (inb : list Z) (ao : Z) : deflate_state :=
  DeflateState.set_strm x (DInstance.call_strm (ds_strm x) inb ao).

Definition call_ok (inb : list Z) (ao : Z) : Prop := zlen inb < 2 ^ 31 /\ 0 < ao < 2 ^ 31.

(** A junk oracle: the five blocks' fresh bytes (DInit2c's [G5] gives one from g_fresh's bytes). *)
Definition byte_oracle (G : N -> Z -> Z) : Prop := forall k i, 0 <= G k i < 256.

Record DJUNK (R : deflate_state -> deflate_state -> Prop) : Prop := {
  (** deflateInit2 at gz_init's arguments, from any two choices of the fresh bytes *)
  dj_init : forall G1 G2 lv sg, byte_oracle G1 -> byte_oracle G2 -> 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
    R (dinitG2_of G1 DInstance.cs0 lv sg) (dinitG2_of G2 DInstance.cs0 lv sg);
  (** deflate(strm, flush), flush 0-5 (gz_comp's NO_FLUSH / FINISH, gzflush's 0-4, deflateParams' BLOCK) *)
  dj_deflate : forall x1 x2 inb ao flush, R x1 x2 -> call_ok inb ao -> 0 <= flush <= Z_BLOCK ->
    snd (deflate_core (d_call x1 inb ao) flush) = snd (deflate_core (d_call x2 inb ao) flush)
    /\ ds_strm (fst (deflate_core (d_call x1 inb ao) flush)) = ds_strm (fst (deflate_core (d_call x2 inb ao) flush))
    /\ R (fst (deflate_core (d_call x1 inb ao) flush)) (fst (deflate_core (d_call x2 inb ao) flush));
  (** deflateReset (gz_comp after Z_FINISH) *)
  dj_reset : forall x1 x2, R x1 x2 -> R (fst (deflateReset x1)) (fst (deflateReset x2));
  (** deflateParams(strm, level, strategy) with no input (gzsetparams); avail_out may be 0 (a params call's own
      output can fill [out], and a second gzsetparams with no input pending calls deflateParams at once) *)
  dj_params : forall x1 x2 ao lv sg, R x1 x2 -> 0 <= ao < 2 ^ 31 ->
    snd (deflateParams_core (d_call x1 [] ao) lv sg) = snd (deflateParams_core (d_call x2 [] ao) lv sg)
    /\ ds_strm (fst (deflateParams_core (d_call x1 [] ao) lv sg))
       = ds_strm (fst (deflateParams_core (d_call x2 [] ao) lv sg))
    /\ R (fst (deflateParams_core (d_call x1 [] ao) lv sg)) (fst (deflateParams_core (d_call x2 [] ao) lv sg));
  (** what the gz layer reads of a state: the stream (totals, msg, adler) and the status (deflateEnd's code) *)
  dj_strm : forall x1 x2, R x1 x2 -> ds_strm x1 = ds_strm x2 /\ ds_status x1 = ds_status x2
}.

(** THE FRESH-JUNK LEMMA.  A candidate R: Z/DeflateTaintCall's [DQ] with both states [INV] and reachable by
    the calls above (its [DCALL] with [dreach] widened to them). *)
Definition DEFL_JUNK : Prop := exists R, DJUNK R.

(** What DEFL_JUNK gives at GzW/DInstance's interface, for the plain instance's and the reference's states
    (the pointers differ; nothing visible reads them). *)
Definition DJ {p1 p2 : Type} (R : deflate_state -> deflate_state -> Prop)
    (d1 : DInstance.dstate p1) (d2 : DInstance.dstate p2) : Prop := R (DInstance.dd_x d1) (DInstance.dd_x d2).

Definition DEFL_JUNK_GD : Prop :=
  exists R : deflate_state -> deflate_state -> Prop,
    (forall p1 p2 (d1 : DInstance.dstate p1) (d2 : DInstance.dstate p2) inb ao flush,
       DJ R d1 d2 -> call_ok inb ao -> 0 <= flush <= Z_BLOCK ->
       let '(e1, n1, o1, r1) := DInstance.gd_deflate_of d1 inb ao flush in
       let '(e2, n2, o2, r2) := DInstance.gd_deflate_of d2 inb ao flush in
       n1 = n2 /\ o1 = o2 /\ r1 = r2 /\ DJ R e1 e2)
    /\ (forall p1 p2 (d1 : DInstance.dstate p1) (d2 : DInstance.dstate p2),
          DJ R d1 d2 -> DJ R (DInstance.gd_reset_of d1) (DInstance.gd_reset_of d2))
    /\ (forall p1 p2 (d1 : DInstance.dstate p1) (d2 : DInstance.dstate p2) ao lv sg,
          DJ R d1 d2 -> 0 <= ao < 2 ^ 31 ->
          let '(e1, o1, r1) := DP_Bridge.gd_params_of d1 ao lv sg in
          let '(e2, o2, r2) := DP_Bridge.gd_params_of d2 ao lv sg in
          o1 = o2 /\ r1 = r2 /\ DJ R e1 e2)
    /\ (forall p1 p2 (d1 : DInstance.dstate p1) (d2 : DInstance.dstate p2),
          DJ R d1 d2 -> DInstance.d_tin d1 = DInstance.d_tin d2 /\ DInstance.d_tout d1 = DInstance.d_tout d2
                        /\ ds_status (DInstance.dd_x d1) = ds_status (DInstance.dd_x d2)).

(* ------------------------------------------------------------------------- *)
(* Paths that follow a refusal word                                          *)
(* ------------------------------------------------------------------------- *)

(** A tree path at [nstep] whose refusal bit ([GzH.GzioNodesMF.refused], lps-gzio-model's (a)) at each
    refusable node ([fs_refusable]) is the next bit of [w] ([w'] is what is left); any answer elsewhere, any
    pick.  [GzioNodesMF.unrefused_fo]: an unrefused step is a forced-only step, so the forced-only rows apply
    to it unchanged. *)
Fixpoint wpath {R} (t : itree node R) (mo : Model) (w : list bool) (tr : list event) (r : R) (mo' : Model)
    (w' : list bool) : Prop :=
  match t with
  | Ret r0 => r0 = r /\ mo' = mo /\ tr = [] /\ w' = w
  | Vis n k =>
      exists rsp mo1 evs tr', nstep n mo rsp mo1 evs /\ tr = evs ++ tr' /\
        (if fs_refusable n mo then refused n mo rsp = hd false w /\ wpath (k rsp) mo1 (tl w) tr' r mo' w'
         else wpath (k rsp) mo1 w tr' r mo' w')
  | Pick k => exists bs, wpath (k bs) mo w tr r mo' w'
  end.

(* ------------------------------------------------------------------------- *)
(* The simulation, the totality and the row                                  *)
(* ------------------------------------------------------------------------- *)

Section Stmt.
Context {CE__ : Ceiling}.

(** The inflate model, generic in the state and the pointer type (E1). *)
Variable ISof : Type -> Type.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> M St (option ptr)) -> (option ptr -> M St unit) -> (ptr -> Z -> M St (list Z)) -> M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> M St unit) -> ISof ptr -> M St Z.
(** The plain top's vsnprintf ([PlainE0/GzC3/GzVsOf.gvs_of FPP_gz]) and the gz layer's fuel. *)
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
(** The heap invariant the halts kit carries between calls (GzEnv's allocator part), on the plain state. *)
Variable ainv : GSt -> Model -> Prop.

(** The reference and the canonical set at this inflate model. *)
Definition ref_call : list Z -> list (word * FdEntry) -> Fs.Fs -> list bool
                      -> option (Z * list (word * FdEntry) * Fs.Fs * list bool) :=
  gz_call gm_strerror vsnprintf (i_init2_of RSt Z r_malloc r_free r_fresh) (i_inflate_of RSt Z) (i_reset_of Z)
    (i_end_of RSt Z r_free) gfuel.

Definition canon : list (list Z) -> Fs.Fs -> list event -> Prop :=
  canonG gm_strerror vsnprintf (i_init2_of RSt Z r_malloc r_free r_fresh) (i_inflate_of RSt Z) (i_reset_of Z)
    (i_end_of RSt Z r_free) gfuel.

(** The plain instance: GzSt's records at GzModels' deflate side and this inflate model. *)
Definition pops : gz_ops (M GSt) gptr GDS (ISof gptr) :=
  gzops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
    (i_init2_of GSt gptr g_malloc g_free g_fresh) (i_inflate_of GSt gptr) (i_reset_of gptr) (i_end_of GSt gptr g_free).

(** The call's starting state: the ghost is lps's model, the heap invariant holds, the two name premises
    (GzSt's [gzio_name_ok], [gzio_name_canon]) hold of the file system. *)
Definition call_pre (s : GSt) (mo : Model) : Prop :=
  ainv s mo /\ gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ gzio_name_ok (m_fs mo) /\ gzio_name_canon (m_fs mo).

(** Every word-following path of one patched call ends where the reference ends (results, fd table, file
    system, word), whatever the picks; and the heap invariant holds again. *)
Definition SIM_CALL_SOUND : Prop :=
  forall out d s mo w r s' mo' w',
    call_pre s mo ->
    wpath (fuzz_one_p pops (hzops out) gfuel d s) mo w [] (Ok (r, s')) mo' w' ->
    ref_call d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre s' mo'.

(** Every word has such a path. *)
Definition SIM_CALL_COMPLETE : Prop :=
  forall out d s mo w, call_pre s mo ->
    exists r s' mo' w', wpath (fuzz_one_p pops (hzops out) gfuel d s) mo w [] (Ok (r, s')) mo' w'.

(** The reference is defined on every input file, file system and word that satisfy the name premises. *)
Definition CANON_TOTAL : Prop :=
  forall argv fs ok w, gzio_name_ok fs -> gzio_name_canon fs ->
    ctraceG_of gm_strerror vsnprintf (i_init2_of RSt Z r_malloc r_free r_fresh) (i_inflate_of RSt Z) (i_reset_of Z)
      (i_end_of RSt Z r_free) gfuel argv fs ok w <> None.

(** THE ROW'S SHAPE: an image's traces at the row's configuration are canonG's, and it reaches no error.  E0
    proves it for the plain image (the patched build), E2 for the ASan image; the name premises are the
    model side's (lps's valid_fs fix (c1)/(c1+) makes them facts of every valid input). *)
Definition CANON_ROW (segs : list Segment) (pc : N) (ph : PhdrInfo) (lim : Z) : Prop :=
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
    gzio_name_ok (in_fs inp) -> gzio_name_canon (in_fs inp) ->
    (forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp) tr
                <-> canon (argv_Z (in_argv inp)) (in_fs inp) tr)
    /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).

(** Two images with the row's shape have the same traces at the row's configuration. *)

End Stmt.
