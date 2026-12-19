(** * GzUW.UW_DInstance — the deflate side of the gz_ops instance on gzio_fuzzer's UBSan image (U-B2 row 12;
    t1-uncompress; learnings-courier's row 16 imports it unchanged)

    The plain lineage's GzW/DInstance at [usegs] over U's kit (U/Z_drep's [DST], [zs_priv_cells]).  Its model half
    IS plain GzW.DInstance's (abbreviations below: one [dstate] type and one set of model functions on both
    images, so the U instance is PDInst's by conversion; team lead 08:32Z); only the stream relation [zrd] /
    [zrdf] and its laws are U's.  What
    [Gz.GzDeflCalls] takes as section variables, given for the deflate model and the U kit:
    - [dstate]: the model's [deflate_state] with the five allocations it owns (the state block, window, prev,
      head, pending buffer).  The model's own [blk] fields are not used; the pointers are the gz layer's.
    - [dblocks], [d_tin], [d_tout]: those allocations with their sizes (memLevel 8, windowBits 15); the totals.
    - [zrd m S d]: the z_stream at [S] holds [d]: its private 64 bytes ([Z_drep.zs_priv_cells]), the kit's [DST]
      over the allocations and the state invariant [dinv], so the call contracts need no path premise.  It reads
      nothing else, so [zrd_keep_law] holds.
    - [gd_deflate_of], [gd_reset_of], [gd_end_of], [gd_init2_of]: the model's deflate / deflateReset /
      deflateEnd / deflateInit2 as the record wants them.  deflateInit2 is at gz_init's arguments (method 8,
      windowBits 31, memLevel 8) and builds [UW_DInit2c.dinitG2_of] ([RefDeflSafeI5b.dFg]); its junk bytes come
      from [fresh], its blocks from [mal], its failures free through [fre] in deflateEnd's order. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The model half: plain GzW.DInstance's names (the same constants on the plain and the UBSan side). *)
Notation dstate := DInstance.dstate.
Notation mkDState := DInstance.mkDState.
Notation dd_x := DInstance.dd_x.
Notation dd_s := DInstance.dd_s.
Notation dd_w := DInstance.dd_w.
Notation dd_p := DInstance.dd_p.
Notation dd_h := DInstance.dd_h.
Notation dd_b := DInstance.dd_b.
Notation set_dx := DInstance.set_dx.
Notation dcall := DInstance.dcall.
Notation call_strm := DInstance.call_strm.
Notation cs0 := DInstance.cs0.
Notation dblocks := DInstance.dblocks.
Notation d_tin := DInstance.d_tin.
Notation d_tout := DInstance.d_tout.
Notation gd_deflate_of := DInstance.gd_deflate_of.
Notation gd_reset_of := DInstance.gd_reset_of.
Notation ofree := DInstance.ofree.
Notation ofresh := DInstance.ofresh.
Notation gd_end_of := DInstance.gd_end_of.
Notation gd_init2_of := DInstance.gd_init2_of.

Section Instance.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.
Variable fresh : ptr -> Z -> @M St (list Z).
(** The state invariant between calls, kept in [zrd] so that the call contracts need no path premise. *)
Variable dinv : deflate_state -> Prop.



(** The kit's layout for a stream at [S] holding [d], with a call's input / output pointers. *)
Definition dlay_of (S NI NO : Z) (d : dstate ptr) : dlay :=
  mkDL S (addr (dd_s d)) (addr (dd_w d)) (addr (dd_p d)) (addr (dd_h d)) (addr (dd_b d)) NI NO.

Definition zrd (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  let L := dlay_of S 0 0 d in
  let c := ds_strm (dd_x d) in
  (exists p3 resv, rw_cells usegs m (S + 48) (zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv))
  /\ DST m L (dd_x d) /\ dinv (dd_x d).






(** An interval [keeps] names is one memory agrees on. *)
Lemma keeps_agree : forall W m m' lo hi, keeps usegs W m m' -> In (lo, hi) W -> 0 <= lo -> hi <= 2^64 ->
  agree_on lo hi m m'.
Proof.
  intros W m m' lo hi K I L H a Ha. specialize (K (wa a)). unfold wa in *.
  rewrite (unsigned_lit a) in K by lia. apply K. clear K.
  induction W as [|[l h] W IH]; cbn in *; [contradiction|].
  intros [N O]. destruct I as [E|I]; [inversion E; subst; lia| exact (IH I O)].
Qed.

(** [zrd] reads only the stream's private 64 bytes and the five allocations ([GzContracts.zrd_keep_law]). *)
Lemma zrd_keep : forall m m' S d, zrd m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd m' S d.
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

(** The stream relation with the "not finished" flag: [zrdf true] also says the stream is not in FINISH_STATE. *)
Definition zrdf (b : bool) (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  zrd m S d /\ (b = true -> ds_status (dd_x d) <> FINISH_STATE).

Lemma zrdf_keep : forall b m m' S d, zrdf b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrdf b m' S d.
Proof. intros b m m' S d (ZR & LV) K. split; [exact (zrd_keep m m' S d ZR K)| exact LV]. Qed.

Lemma zrdf_weak : forall m S d, zrdf true m S d -> zrdf false m S d.
Proof. intros m S d (ZR & _). split; [exact ZR| discriminate]. Qed.

Lemma zrdf_zrd : forall b m S d, zrdf b m S d -> zrd m S d.
Proof. intros b m S d (ZR & _). exact ZR. Qed.

End Instance.
