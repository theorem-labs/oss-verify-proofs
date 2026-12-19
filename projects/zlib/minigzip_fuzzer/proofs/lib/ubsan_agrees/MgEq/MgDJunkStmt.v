(** * MgEq.MgDJunkStmt — the fresh-junk lemma's statement on deflate, for minigzip's E0 (       , 2026-11-03; S6)

    gzio's GzEq/GzEqStmt l.42-102 (            's wt copy) word for word: [d_call], [call_ok], [byte_oracle], the
    record [DJUNK], [DEFL_JUNK], [DJ], [DEFL_JUNK_GD].  They are about GzW/DInstance's deflate record, which is
    minigzip's too: GzInst/GzModelsRS's [gr_d_init2] / [gr_d_deflate] / [gr_d_reset] / [gr_d_params] / [gr_d_end] are
    [DInstance.gd_init2_of g_malloc g_free g_fresh] / [gd_deflate_of] / [gd_reset_of] / [DP_Bridge.gd_params_of] /
    [gd_end_of g_free].  MgEq/DJunk proves [DEFL_JUNK] (gzio's GzEq/DJunk, with this file for GzEqStmt). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
Import ListNotations.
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
