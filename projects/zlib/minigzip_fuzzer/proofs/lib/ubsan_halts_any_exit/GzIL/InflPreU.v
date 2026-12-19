(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of InflPreP.v (md5 c6824b5e), made by
(* sizeof_args: 7160 -> 7176 (zl14-ubsan) *)
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, gzio): inflate_spec's pre as J6P/ICall6's premises, part 1 (the z_stream).
   gzio's gz layer holds the z_stream's public 48 bytes (GzRel.zs_head) and zri its private 64 (GzI/IRepS.zsprivS:
   msg, state, zalloc / zfree, opaque, data_type's 8 junk bytes, adler, reserved). The walk takes them as the line's
   FlGen6u.izs_cells plus the data_type word as a 4-byte cell (ZDT). The data_type the walk runs at is memory's: its
   4 bytes read as a signed int ([dt_of]), so zcall_ok's int32 range holds; spec/zmodel's InflateIeqHarness
   inflate_p_cong (zc_dt) says the model's call at any other data_type ends the same way.
   The msg cell: zri's msgokU (gzio's .rodata addresses,           ) is J6P's FL_MSGA on inflate's codes 10..27
   ([msga_agree], by computation). Modelled on       's DP/Zi/ZiInflLiftP.dp_izs. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Step Image Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSBr IInstRU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require FlGen6u FlInf6u IRep6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Z_drep.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** a cell of a gzio cell list *)
Lemma rwc_bytes : forall segs (m : mem) A cs k c, rw_cells segs m A cs -> cell_at cs k = Some c ->
  bytes_at segs m (A + Z.of_nat k) (cbytes c).
Proof.
  intros segs m A cs k c [[Hwf Hb] _] Hc.
  destruct (cell_at_split _ _ _ c Hc) as (pre & post & Ecs & Hsz & _).
  rewrite Ecs in Hwf, Hb. apply cells_wf_app in Hwf. destruct Hwf as [Hwpre [Hwc Hwpost]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb].
  rewrite cells_bytes_length in Hb by assumption. rewrite Hsz in Hb.
  apply bytes_at_app in Hb. destruct Hb as [Hb _]. exact Hb.
Qed.

Lemma rwc8 : forall segs (m : mem) A cs k v, rw_cells segs m A cs -> cell_at cs k = Some (C8 (wz v)) ->
  MemRel.cell segs m (A + Z.of_nat k) 8 v.
Proof. intros segs m A cs k v H E. apply cell_wz; [lia|]. exact (cell_of_cells_at segs m A cs k _ (proj1 H) E). Qed.

Lemma rwc4 : forall segs (m : mem) A cs k v, rw_cells segs m A cs -> cell_at cs k = Some (C4 (wz v)) ->
  MemRel.cell segs m (A + Z.of_nat k) 4 v.
Proof. intros segs m A cs k v H E. apply cell_wz; [lia|]. exact (cell_of_cells_at segs m A cs k _ (proj1 H) E). Qed.

(** ** the msg table *)
Lemma msga_agree : forall c, 10 <= c <= 27 -> msgaU c = FlInf6u.FL_MSGA c.
Proof.
  intros c Hc.
  assert (Hc' : c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16 \/ c = 17 \/ c = 18 \/ c = 19
                \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27) by lia.
  repeat (destruct Hc' as [Hc'|Hc']; [subst c; vm_compute; reflexivity|]).
  subst c. vm_compute. reflexivity.
Qed.

Lemma msgok_fl : forall c P, msgokU c P -> P = FlInf6u.FL_MSGA c /\ -1 <= c <= 27.
Proof.
  intros c P [(-> & ->)|(Hc & ->)].
  - split; [symmetry; exact FlInf6u.FL_MSGA_null| unfold MSG_NULL; lia].
  - split; [exact (msga_agree c Hc)| lia].
Qed.

(** ** data_type: memory's 4 bytes as a signed int *)
Definition dt_of (jdt : list byte) : Z :=
  let u := bytes_le_to_Z (firstn 4 jdt) in if u <? 2 ^ 31 then u else u - 2 ^ 32.

Lemma dt_of_range : forall jdt, length jdt = 8%nat -> - 2 ^ 31 <= dt_of jdt < 2 ^ 31
  /\ dt_of jdt mod 2 ^ 32 = bytes_le_to_Z (firstn 4 jdt) mod 2 ^ 32.
Proof.
  intros jdt L. pose proof (br_bytes_le_to_Z_range (firstn 4 jdt)) as R. rewrite length_firstn in R.
  replace (Nat.min 4 (length jdt)) with 4%nat in R by lia. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32) in R.
  unfold dt_of. destruct (Z.ltb_spec (bytes_le_to_Z (firstn 4 jdt)) (2 ^ 31)) as [H|H].
  - split; [lia| reflexivity].
  - split; [lia|]. replace (bytes_le_to_Z (firstn 4 jdt) - 2 ^ 32) with (bytes_le_to_Z (firstn 4 jdt) + (-1) * 2 ^ 32) by lia.
    apply Z_mod_plus_full.
Qed.

Lemma dt_cell : forall segs (m : mem) A jdt, bytes_at segs m A jdt -> length jdt = 8%nat ->
  MemRel.cell segs m A 4 (dt_of jdt).
Proof.
  intros segs m A jdt B L.
  rewrite <- (firstn_skipn 4 jdt) in B. apply bytes_at_app in B. destruct B as [B _].
  assert (L4 : length (firstn 4 jdt) = 4%nat) by (rewrite length_firstn; lia).
  rewrite <- (br_Z_to_le_bytes_of_bytes_len 4 (firstn 4 jdt) L4) in B.
  apply cell_of_bytes_at in B.
  apply (cell_val_congr segs m A 4 (bytes_le_to_Z (firstn 4 jdt)) (dt_of jdt)); [| exact B].
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). symmetry. exact (proj2 (dt_of_range jdt L)).
Qed.

Section Pre.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** THE z_stream: the walk's cells, memory's data_type, the msg code's range *)
Lemma pre_zs : forall (m : mem) S ni ai no ao p1 p2 (z : zstrm) As,
  rw_cells DUImg.psegs m S (zs_head ni ai (zs_total_in z) no ao (zs_total_out z) p1 p2) ->
  zsprivS DUImg.psegs AddrU.f_zcalloc AddrU.f_zcfree msgokU m S As z ->
  exists jdt, FlGen6u.izs_cells FlInf6u.FL_MSGA m S ni ai no ao z As AddrU.f_zcalloc AddrU.f_zcfree
    /\ MemRel.cell DUImg.psegs m (S + 88) 4 (dt_of jdt) /\ - 2 ^ 31 <= dt_of jdt < 2 ^ 31
    /\ -1 <= zs_msg z <= 27 /\ zrngS z.
Proof.
  intros m S ni ai no ao p1 p2 z As ZH ((msgp & jdt & jrs & MO & ZP) & ADL).
  destruct (msgok_fl _ _ MO) as [EM MR].
  exists jdt.
  pose proof ZP as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & _ & _ & _ & LJ & _).
  pose proof (rwc_bytes DUImg.psegs m (S + 48) _ 40 (CB 8 jdt) ZP eq_refl) as BD. cbn [cbytes] in BD.
  replace (S + 48 + Z.of_nat 40) with (S + 88) in BD by lia.
  split; [| split; [exact (dt_cell DUImg.psegs m (S + 88) jdt BD LJ)| split; [exact (proj1 (dt_of_range jdt LJ))|
          split; [exact MR| exact ADL]]]].
  unfold FlGen6u.izs_cells, ExSmallIface.cell8, ExSmallIface.cell4.
  pose proof (rwc8 DUImg.psegs m S _ 0 ni ZH eq_refl) as C0.
  pose proof (rwc4 DUImg.psegs m S _ 8 ai ZH eq_refl) as C8.
  pose proof (rwc8 DUImg.psegs m S _ 16 (zs_total_in z) ZH eq_refl) as C16.
  pose proof (rwc8 DUImg.psegs m S _ 24 no ZH eq_refl) as C24.
  pose proof (rwc4 DUImg.psegs m S _ 32 ao ZH eq_refl) as C32.
  pose proof (rwc8 DUImg.psegs m S _ 40 (zs_total_out z) ZH eq_refl) as C40.
  pose proof (rwc8 DUImg.psegs m (S + 48) _ 0 msgp ZP eq_refl) as C48.
  pose proof (rwc8 DUImg.psegs m (S + 48) _ 8 As ZP eq_refl) as C56.
  pose proof (rwc8 DUImg.psegs m (S + 48) _ 16 AddrU.f_zcalloc ZP eq_refl) as C64.
  pose proof (rwc8 DUImg.psegs m (S + 48) _ 24 AddrU.f_zcfree ZP eq_refl) as C72.
  pose proof (rwc8 DUImg.psegs m (S + 48) _ 32 0 ZP eq_refl) as C80.
  pose proof (rwc8 DUImg.psegs m (S + 48) _ 48 (zs_adler z) ZP eq_refl) as C96.
  rewrite EM in C48.
  replace (S + Z.of_nat 0) with S in C0 by lia.
  replace (S + Z.of_nat 8) with (S + 8) in C8 by lia.
  replace (S + Z.of_nat 16) with (S + 16) in C16 by lia.
  replace (S + Z.of_nat 24) with (S + 24) in C24 by lia.
  replace (S + Z.of_nat 32) with (S + 32) in C32 by lia.
  replace (S + Z.of_nat 40) with (S + 40) in C40 by lia.
  replace (S + 48 + Z.of_nat 0) with (S + 48) in C48 by lia.
  replace (S + 48 + Z.of_nat 8) with (S + 56) in C56 by lia.
  replace (S + 48 + Z.of_nat 16) with (S + 64) in C64 by lia.
  replace (S + 48 + Z.of_nat 24) with (S + 72) in C72 by lia.
  replace (S + 48 + Z.of_nat 32) with (S + 80) in C80 by lia.
  replace (S + 48 + Z.of_nat 48) with (S + 96) in C96 by lia.
  split; [exact C0|]. split; [exact C8|]. split; [exact C16|]. split; [exact C24|]. split; [exact C32|].
  split; [exact C40|]. split; [exact C48|]. split; [exact C56|]. split; [exact C64|]. split; [exact C72|].
  split; [exact C80| exact C96].
Qed.

(** THE state: srepS's exact twin as the walk's FL_IREP (      's ZiInflLiftP.dp_fl_irep_at); the stream at S, the
    block at As, the window at W *)
Lemma pre_irep : forall (m : mem) S z t As W,
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S z t As W ->
  FlInf6u.FL_IREP m (FlGen6u.IP S As W) t.
Proof.
  intros m S z t As W (ZP & H0 & W6 & NS & SC & CL & CW & CC & CWn & RG & WR & AP & IV).
  destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & _).
  unfold FlInf6u.FL_IREP, IRep6.ISREP6, FlInf6u.IRANGES. cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w].
  split; [| split; [exact (proj1 RG)|]].
  - split; [exact SC|]. split; [exact CL|]. split; [exact CW|]. split; [exact CC|].
    split; [exact CWn|]. split; [exact WB|]. intros HW. exact (proj1 (proj2 (WI HW))).
  - unfold FlGen6u.FL_ISTATE_N, FlGen6u.FL_WIN_N, IS_SIZE_S in *. change ISLayout.isl_SIZE with 7176 in *.
    destruct PS as (PS0 & _).
    destruct (Z.eq_dec W 0) as [W0|W0]; [subst W; repeat split; lia|].
    destruct (WI W0) as (Wb & WL & (Wp & _) & W47).
    pose proof (Z.pow_pos_nonneg 2 (is_wbits t) ltac:(lia) ltac:(lia)) as Pw. repeat split; lia.
Qed.

End Pre.

(** ** writable memory and the input bytes *)
Lemma pre_sok : forall (m : mem) a n, wr_at DUImg.psegs m a n -> 0 <= n ->
  store_ok DUImg.psegs m (Z_to_bv 64 a) (Z.to_nat n) = true.
Proof.
  intros m a n H Hn. pose proof (wr_at_store_ok DUImg.psegs m a n 0 (Z.to_nat n) H ltac:(lia) ltac:(lia)) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.

Lemma wr_of_stk : forall (m : mem) lo hi a n, stk DUImg.psegs m lo hi -> lo <= a -> a + n <= hi -> 0 <= n -> wr_at DUImg.psegs m a n.
Proof.
  intros m lo hi a n (H0 & H1 & H) L1 L2 N. split; [lia|]. split; [lia|].
  intros i Hi. exact (proj1 (H (a + i) ltac:(lia))).
Qed.

Lemma zb8_mod : forall l, map (Z_to_bv 8) (map (fun v => v mod 256) l) = gz_bytes l.
Proof.
  intros l. unfold gz_bytes. rewrite map_map. apply map_ext. intros v.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite Zmod_mod. reflexivity.
Qed.

Lemma pre_holds : forall (m : mem) a (l : list Z), bytes_at DUImg.psegs m a (gz_bytes l) ->
  ExSmallIface.holds DUImg.psegs m a (map (fun v => v mod 256) l).
Proof.
  intros m a l H. unfold ExSmallIface.holds.
  pose proof (bytes_at_rdn DUImg.psegs m a (gz_bytes l) 0 (length (gz_bytes l)) H ltac:(lia)) as R.
  rewrite Z.add_0_r, skipn_O, firstn_all in R. rewrite rdn_eq in R.
  rewrite zb8_mod, length_map. unfold gz_bytes in R |- *. rewrite length_map in R. exact R.
Qed.
