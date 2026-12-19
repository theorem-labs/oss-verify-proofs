(** * GzW.DInstance — the deflate side of the gz_ops instance (PROPOSAL; owner t1-uncompress, pc-deflate reviews)

    What [Gz.GzDeflCalls] takes as section variables, given for submission 5's deflate model and kit:
    - [dstate]: the model's [deflate_state] with the five allocations it owns (the state block, window, prev,
      head, pending buffer).  The model's own [blk] fields are not used; the pointers are the gz layer's.
    - [dblocks], [d_tin], [d_tout]: those allocations with their sizes (memLevel 8, windowBits 15); the totals.
    - [zrd m S d]: the z_stream at [S] holds [d]: its private 64 bytes ([Z_drep.zs_priv_cells]), the
      kit's [DST] over the allocations and the state invariant [dinv] (gz-deflate-arms'), so the call
      contracts need no path premise.  It reads nothing else, so [zrd_keep_law] holds.
    - [gd_deflate_of], [gd_reset_of], [gd_end_of], [gd_init2_of]: the model's deflate / deflateReset /
      deflateEnd / deflateInit2 as the record wants them.  deflate runs on the call's stream ([call_strm]):
      the input read mod 256 from offset 0, no output yet, the totals and msg/data_type/adler kept.
      deflateInit2 is at gz_init's arguments (method 8, windowBits 31, memLevel 8) and builds
      [DInit2c.dinitG2_of] ([RefDeflSafeI5b.dFg]); its junk bytes come from [fresh], its blocks from [mal], its failures free
      through [fre] in deflateEnd's order.
    - gd_params (pc-risk, GzDP): deflateParams_core on the same [call_strm] with no input. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInitKit DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Record dstate (ptr : Type) : Type := mkDState {
  dd_x : deflate_state;
  dd_s : ptr; dd_w : ptr; dd_p : ptr; dd_h : ptr; dd_b : ptr
}.
Arguments mkDState {ptr} _ _ _ _ _ _.
Arguments dd_x {ptr} _.
Arguments dd_s {ptr} _.
Arguments dd_w {ptr} _.
Arguments dd_p {ptr} _.
Arguments dd_h {ptr} _.
Arguments dd_b {ptr} _.

Definition set_dx {ptr} (d : dstate ptr) (x : deflate_state) : dstate ptr :=
  mkDState x (dd_s d) (dd_w d) (dd_p d) (dd_h d) (dd_b d).

(** The stream a deflate call starts from: [inb] (read mod 256) from offset 0, no output yet, [ao] bytes of
    room; the totals and msg / data_type / adler as the state holds them.  It is submission 5's call record
    ([cstrm_of_call]), the form gz-deflate-arms' path lemmas take. *)
Definition dcall (c : cstrm) (inb : list Z) (ao : Z) : ZCall :=
  mkZCall (map (fun v => v mod 256) inb) ao (zstrm_of_cs c).
Definition call_strm (c : cstrm) (inb : list Z) (ao : Z) : cstrm := cstrm_of_call (dcall c inb ao).

(** The stream before deflateInit2 (its per-call fields are reset by every [call_strm]). *)
Definition cs0 : cstrm := mkCS (arr_make 0 0) 0 0 [] 0 0 0 0 0 0.

Section Instance.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.
Variable fresh : ptr -> Z -> @M St (list Z).
(** The state invariant between calls (gz-deflate-arms' [dinv]: the kit's DD, gzio's status/wrap pattern, the
    sizes), kept in [zrd] so that the call contracts need no path premise. *)
Variable dinv : deflate_state -> Prop.

(* 1.4 (       , 2026-11-07): sizeof(deflate_state) is 5968 (bi_used and slid with their pads). *)
Definition dblocks (d : dstate ptr) : list (ptr * Z) :=
  [(dd_s d, 5968); (dd_w d, 65536); (dd_p d, 65536); (dd_h d, 65536); (dd_b d, 65536)].

Definition d_tin (d : dstate ptr) : Z := cs_total_in (ds_strm (dd_x d)).
Definition d_tout (d : dstate ptr) : Z := cs_total_out (ds_strm (dd_x d)).

(** The kit's layout for a stream at [S] holding [d], with a call's input / output pointers. *)
Definition dlay_of (S NI NO : Z) (d : dstate ptr) : dlay :=
  mkDL S (addr (dd_s d)) (addr (dd_w d)) (addr (dd_p d)) (addr (dd_h d)) (addr (dd_b d)) NI NO.

Definition zrd (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  let L := dlay_of S 0 0 d in
  let c := ds_strm (dd_x d) in
  (exists p3 resv, rw_cells psegs m (S + 48) (zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv))
  /\ DST m L (dd_x d) /\ dinv (dd_x d).

Definition gd_deflate_of (d : dstate ptr) (inb : list Z) (ao flush : Z) : dstate ptr * Z * list Z * Z :=
  let x0 := DeflateState.set_strm (dd_x d) (call_strm (ds_strm (dd_x d)) inb ao) in
  let '(x1, rc) := deflate_core x0 flush in
  (set_dx d x1, cs_next_in (ds_strm x1), rev (cs_out_rev (ds_strm x1)), rc).

Definition gd_reset_of (d : dstate ptr) : dstate ptr := set_dx d (fst (deflateReset (dd_x d))).

(** TRY_FREE: only the non-NULL ones are freed. *)
Definition ofree (r : option ptr) : @M St unit :=
  match r with Some p => fre (Some p) | None => mret tt end.
Definition ofresh (r : option ptr) (n : Z) : @M St (list Z) :=
  match r with Some p => fresh p n | None => mret [] end.

Definition gd_end_of (d : dstate ptr) : @M St Z :=
  mbind (fre (Some (dd_b d))) (fun _ =>
  mbind (fre (Some (dd_h d))) (fun _ =>
  mbind (fre (Some (dd_p d))) (fun _ =>
  mbind (fre (Some (dd_w d))) (fun _ =>
  mbind (fre (Some (dd_s d))) (fun _ =>
  mret (if ds_status (dd_x d) =? BUSY_STATE then Z_DATA_ERROR else Z_OK)))))).

(** 1.4 (       , 2026-11-07): deflateInit2_ zeroes the state block past its first 8 bytes
    (memset(s + 8, 0, 5960)) right after the allocation, before it sets any field; the first 8 are the strm
    pointer's slot, which it then sets. *)
Definition zero_past8 (j : list Z) : list Z := firstn 8 j ++ repeat 0 5960.

(** deflateInit2(strm, level, Z_DEFLATED, 31, 8, strategy): Z_STREAM_ERROR for a bad level or strategy;
    Z_MEM_ERROR when an allocation fails (the others freed, as deflateEnd frees them); otherwise the state
    deflateReset leaves at wrap 2 ([DInit2c.dinitG2_of]: [dFg] over the state block's bytes after the memset and
    the other blocks' fresh bytes). *)
Definition gd_init2_of (level strategy : Z) : @M St (dstate ptr + Z) :=
  let lv := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  if (lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy) then mret (inr Z_STREAM_ERROR)
  else
    mbind (mal 5968) (fun r0 =>
    match r0 with
    | None => mret (inr Z_MEM_ERROR)
    | Some p0 =>
        mbind (fresh p0 5968) (fun j0 =>
        mbind (mal 65536) (fun rw => mbind (ofresh rw 65536) (fun jw =>
        mbind (mal 65536) (fun rp => mbind (ofresh rp 65536) (fun jp =>
        mbind (mal 65536) (fun rh => mbind (ofresh rh 65536) (fun jh =>
        mbind (mal 65536) (fun rb => mbind (ofresh rb 65536) (fun jb =>
        match rw, rp, rh, rb with
        | Some pw, Some pp, Some ph, Some pb =>
            mret (inl (mkDState (dinitG2_of (G5 (gz_bytes (zero_past8 j0)) (gz_bytes jw) (gz_bytes jp) (gz_bytes jh) (gz_bytes jb))
                                            cs0 lv strategy)
                                p0 pw pp ph pb))
        | _, _, _, _ =>
            mbind (ofree rb) (fun _ => mbind (ofree rh) (fun _ => mbind (ofree rp) (fun _ =>
            mbind (ofree rw) (fun _ => mbind (fre (Some p0)) (fun _ => mret (inr Z_MEM_ERROR))))))
        end)))))))))
    end).

(** An interval [keeps] names is one memory agrees on. *)
Lemma keeps_agree : forall W m m' lo hi, keeps psegs W m m' -> In (lo, hi) W -> 0 <= lo -> hi <= 2^64 ->
  agree_on lo hi m m'.
Proof.
  intros W m m' lo hi K I L H a Ha. specialize (K (wa a)). unfold wa in *.
  rewrite (unsigned_lit a) in K by lia. apply K. clear K.
  induction W as [|[l h] W IH]; cbn in *; [contradiction|].
  intros [N O]. destruct I as [E|I]; [inversion E; subst; lia| exact (IH I O)].
Qed.

(** [zrd] reads only the stream's private 64 bytes and the five allocations ([GzContracts.zrd_keep_law]). *)
Lemma zrd_keep : forall m m' S d, zrd m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd m' S d.
Proof.
  intros m m' S d (PR & DS & INV) K. pose proof (st_lay _ _ _ _ DS) as LAY.
  destruct (dlay_ranges _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  cbn [dlay_of dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in Rs, Rw, Rp, Rh, Rb, RS.
  unfold dblocks, fp_of in K. cbn [map fst snd] in K. unfold ZSTREAM_PUB, ZSTREAM_SIZE in K.
  split; [|split; [|exact INV]].
  - destruct PR as (p3 & resv & PR). exists p3, resv. eapply rw_cells_agree; [exact PR|].
    unfold zs_priv_cells. cbn [cells_size csize Nat.add]. change (Z.of_nat 64) with 64.
    eapply agree_on_sub; [eapply (keeps_agree _ _ _ _ _ K); [left; reflexivity| lia| lia]| lia| lia].
  - eapply DST_agree; [exact DS|]. unfold ag_blocks. cbn [dlay_of dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
    split; [|split; [|split; [|split]]].
    all: eapply (keeps_agree _ _ _ _ _ K); [cbn [In]; repeat (first [left; reflexivity| right])| lia| lia].
Qed.

(** The stream relation with pc-deflate's "not finished" flag (commit B): [zrdf true] also says the stream is not
    in FINISH_STATE. *)
Definition zrdf (b : bool) (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  zrd m S d /\ (b = true -> ds_status (dd_x d) <> FINISH_STATE).

Lemma zrdf_keep : forall b m m' S d, zrdf b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrdf b m' S d.
Proof. intros b m m' S d (ZR & LV) K. split; [exact (zrd_keep m m' S d ZR K)| exact LV]. Qed.

Lemma zrdf_weak : forall m S d, zrdf true m S d -> zrdf false m S d.
Proof. intros m S d (ZR & _). split; [exact ZR| discriminate]. Qed.

Lemma zrdf_zrd : forall b m S d, zrdf b m S d -> zrd m S d.
Proof. intros b m S d (ZR & _). exact ZR. Qed.

End Instance.
