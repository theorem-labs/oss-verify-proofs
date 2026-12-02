(* SPDX-License-Identifier: MIT *)
(* gzio c3: fmt_fp for "%f" in the snprintf chain.  bridge (GzFP.Bridge.sn_fpcall_gz) is the tree's
   fpcall_stmt over libiec61850's string sink (F_printf_iface.SINK_sn) and its formatter output
   (GzFP.Bridge.OUTFP_snf, libiec's fmt_fp model).  c3's chain (F_vfprintf_sn, F_vsnprintf_sn, F_snprintf_sn)
   asks for fpcall_stmt over vsnprintf's FILE (F_snsink5.SINK_snf) and the output [OUTFP_snfp FPP] of a formatter
   given as pieces.  This file supplies the two steps:
   - [FPP_gz] is libiec's fmt_fp from an empty output.  fmt_fp only appends to its output ([fmt_fp_app0]), so
     [OUTFP_snfp FPP_gz] runs as OUTFP_snf from any output ([implM_outfp]);
   - a SINK_snf FILE is a SINK_sn one for the bytes of its fields, and back with the same fields ([snf_sn]).
   [fpcall_snf] is the result: c3's fpcall_stmt for every "%f" call of a promoted float. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
(* the port's copies first, so that the tree's modules (required below) own the short names *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require FmtFp_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP Require Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr ITree Nodes Decode SysStep Frame Exec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_printf_iface Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_snsink5.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Module GF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFp.
Module GS := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P.FmtFp_split.
Module GSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.F_printf_snfp.
Module GB := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.Bridge.

(* ------------------------------------------------------------------------- *)
(* fmt_fp only appends to its output                                         *)
(* ------------------------------------------------------------------------- *)

(** an output [o] in front of a result's output *)
Definition lapp (o : list Z) (r : option (list Z)) : option (list Z) :=
  match r with Some y => Some (o ++ y) | None => None end.
Definition oapp (o : list Z) (r : option (list Z * Z)) : option (list Z * Z) :=
  match r with Some (y, v) => Some (o ++ y, v) | None => None end.
Definition papp (o : list Z) (r : option (Z * list Z)) : option (Z * list Z) :=
  match r with Some (d, y) => Some (d, o ++ y) | None => None end.
Definition tapp (o : list Z) (r : option (Z * Z * list Z)) : option (Z * Z * list Z) :=
  match r with Some (d, p, y) => Some (d, p, o ++ y) | None => None end.

(* left-nested tuples into their components *)
Ltac tup p :=
  lazymatch type of p with
  | (_ * _)%type => let a := fresh "a" in let b := fresh "b" in destruct p as [a b]; tup a
  | _ => idtac
  end.

(* one step: a scrutinee or test that does not mention the prefix [o] (the computation both sides share).  Tests
   go first: an output built under a test ([if .. then out o [c] else o]) must be split before the callee that
   takes it can be rewritten on the left, or the right side's copy of that callee would be split alone. *)
Ltac shared o :=
  first
  [ match goal with
    | |- context [if ?b then _ else _] =>
        lazymatch b with context [o] => fail | _ => destruct b end
    end
  | match goal with
    | |- context [match ?E with pair _ _ => _ end] =>
        lazymatch E with context [o] => fail | _ => let q := fresh "q" in generalize E; intros q; tup q end
    end
  | match goal with
    | |- context [match ?E with GF.Ret _ => _ | GF.Cont _ => _ end] =>
        lazymatch E with context [o] => fail | _ => let v := fresh "v" in let q := fresh "q" in
                                                    destruct E as [v|q]; [|tup q] end
    end
  | match goal with
    | |- context [match ?E with Some _ => _ | None => _ end] =>
        lazymatch E with context [o] => fail | _ => let p := fresh "p" in destruct E as [p|]; [tup p|] end
    end ].

(* [rw] rewrites the callees' append lemmas at the prefix [o] *)
Ltac app_norm rw :=
  cbn beta iota zeta; unfold GF.out; cbn [lapp oapp papp tapp]; rewrite <- ?app_assoc; rw;
  cbn [lapp oapp papp tapp]; rewrite <- ?app_assoc.
Ltac app_solve o rw := repeat (app_norm rw; try reflexivity; shared o).

Lemma pad_loop_app : forall c fuel l o x,
  GF.pad_loop c fuel (l, o ++ x) = papp o (GF.pad_loop c fuel (l, x)).
Proof.
  intros c fuel. induction fuel as [|f IH]; intros l o x; cbn [GF.pad_loop]; [reflexivity|].
  destruct (256 <=? l); [|reflexivity].
  unfold GF.pad_loop_body, GF.out. cbn beta iota zeta. rewrite <- app_assoc. apply IH.
Qed.

Lemma pad_app : forall o x c w l fl, GF.pad (o ++ x) c w l fl = lapp o (GF.pad x c w l fl).
Proof.
  intros o x c w l fl. unfold GF.pad.
  app_solve o ltac:(rewrite ?(pad_loop_app _ _ _ o)).
Qed.

Lemma fint_body_app : forall big a d o x,
  GF.fmt_fp_fint_body big a (d, o ++ x) = papp o (GF.fmt_fp_fint_body big a (d, x)).
Proof. intros big a d o x. unfold GF.fmt_fp_fint_body. app_solve o idtac. Qed.

Lemma fint_app : forall fuel big a r d o x,
  GF.fmt_fp_fint fuel big a r (d, o ++ x) = papp o (GF.fmt_fp_fint fuel big a r (d, x)).
Proof.
  intros fuel big a r. induction fuel as [|f IH]; intros d o x; cbn [GF.fmt_fp_fint]; [reflexivity|].
  destruct (d <=? r); [|reflexivity].
  rewrite fint_body_app. destruct (GF.fmt_fp_fint_body big a (d, x)) as [[d1 y1]|]; [|reflexivity].
  cbn [papp]. apply IH.
Qed.

Lemma ffrac_body_app : forall big d p o x,
  GF.fmt_fp_ffrac_body big (d, p, o ++ x) = tapp o (GF.fmt_fp_ffrac_body big (d, p, x)).
Proof. intros big d p o x. unfold GF.fmt_fp_ffrac_body. app_solve o idtac. Qed.

Lemma ffrac_app : forall fuel big z d p o x,
  GF.fmt_fp_ffrac fuel big z (d, p, o ++ x) = tapp o (GF.fmt_fp_ffrac fuel big z (d, p, x)).
Proof.
  intros fuel big z. induction fuel as [|f IH]; intros d p o x; cbn [GF.fmt_fp_ffrac]; [reflexivity|].
  destruct ((d <? z) && (0 <? p)); [|reflexivity].
  rewrite ffrac_body_app. destruct (GF.fmt_fp_ffrac_body big (d, p, x)) as [[[d1 p1] y1]|]; [|reflexivity].
  cbn [tapp]. apply IH.
Qed.

Lemma emit_f_app : forall o x big a r z p fl,
  GF.fmt_fp_emit_f (o ++ x) big a r z p fl = lapp o (GF.fmt_fp_emit_f x big a r z p fl).
Proof.
  intros o x big a r z p fl. unfold GF.fmt_fp_emit_f.
  app_solve o ltac:(rewrite ?(fint_app _ _ _ _ _ o), ?(ffrac_app _ _ _ _ _ o), ?(pad_app o)).
Qed.

Lemma eloop_body_app : forall big a fl d p o x,
  GF.fmt_fp_eloop_body big a fl (d, p, o ++ x) = tapp o (GF.fmt_fp_eloop_body big a fl (d, p, x)).
Proof. intros big a fl d p o x. unfold GF.fmt_fp_eloop_body. app_solve o idtac. Qed.

Lemma eloop_app : forall fuel big a z fl d p o x,
  GF.fmt_fp_eloop fuel big a z fl (d, p, o ++ x) = tapp o (GF.fmt_fp_eloop fuel big a z fl (d, p, x)).
Proof.
  intros fuel big a z fl. induction fuel as [|f IH]; intros d p o x; cbn [GF.fmt_fp_eloop]; [reflexivity|].
  destruct ((d <? z) && (0 <=? p)); [|reflexivity].
  rewrite eloop_body_app. destruct (GF.fmt_fp_eloop_body big a fl (d, p, x)) as [[[d1 p1] y1]|]; [|reflexivity].
  cbn [tapp]. apply IH.
Qed.

Lemma emit_e_app : forall o x big a z p fl ebuf0 estr,
  GF.fmt_fp_emit_e (o ++ x) big a z p fl ebuf0 estr = lapp o (GF.fmt_fp_emit_e x big a z p fl ebuf0 estr).
Proof.
  intros o x big a z p fl ebuf0 estr. unfold GF.fmt_fp_emit_e.
  app_solve o ltac:(rewrite ?(eloop_app _ _ _ _ _ _ _ o), ?(pad_app o)).
Qed.

Lemma nonfin_app : forall o x y w fl t prefix pl,
  GF.fmt_fp_nonfin (o ++ x) y w fl t prefix pl = oapp o (GF.fmt_fp_nonfin x y w fl t prefix pl).
Proof.
  intros o x y w fl t prefix pl. unfold GF.fmt_fp_nonfin.
  app_solve o ltac:(rewrite ?(pad_app o)).
Qed.

Lemma ffp_H_app : forall o x w fl t p prefix pl big a r z e,
  GS.ffp_H (o ++ x) w fl t p prefix pl big a r z e = oapp o (GS.ffp_H x w fl t p prefix pl big a r z e).
Proof.
  intros o x w fl t p prefix pl big a r z e. unfold GS.ffp_H.
  app_solve o ltac:(rewrite ?(pad_app o), ?(emit_f_app o), ?(emit_e_app o)).
Qed.

Lemma ffp_G_app : forall o x w fl t p prefix pl big a r z,
  GS.ffp_G (o ++ x) w fl t p prefix pl big a r z = oapp o (GS.ffp_G x w fl t p prefix pl big a r z).
Proof.
  intros o x w fl t p prefix pl big a r z. rewrite !GS.ffp_G_eq.
  app_solve o ltac:(rewrite ?(ffp_H_app o)).
Qed.

Lemma ffp_C_app : forall o x w fl t y p prefix pl,
  GS.ffp_C (o ++ x) w fl t y p prefix pl = oapp o (GS.ffp_C x w fl t y p prefix pl).
Proof.
  intros o x w fl t y p prefix pl.
  unfold GS.ffp_C, GS.ffp_C2, GS.ffp_D, GS.ffp_E, GS.ffp_F.
  app_solve o ltac:(rewrite ?(ffp_G_app o)).
Qed.

Lemma fmt_fp_app : forall o x y w p fl t, GF.fmt_fp (o ++ x) y w p fl t = oapp o (GF.fmt_fp x y w p fl t).
Proof.
  intros o x y w p fl t. rewrite !GS.fmt_fp_split.
  app_solve o ltac:(rewrite ?(nonfin_app o), ?(ffp_C_app o)).
Qed.

Lemma fmt_fp_app0 : forall o y w p fl t, GF.fmt_fp o y w p fl t = oapp o (GF.fmt_fp [] y w p fl t).
Proof. intros o y w p fl t. pose proof (fmt_fp_app o [] y w p fl t) as H. rewrite app_nil_r in H. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* the formatter as pieces                                                    *)
(* ------------------------------------------------------------------------- *)

(** libiec's fmt_fp from an empty output, as the pieces c3's printf model takes *)
Definition FPP_gz (y w p fl t : Z) : option (list Z * Z) := GF.fmt_fp [] y w p fl t.

Lemma implM_get_r_fp : forall {B} (k : list Z -> M (list Z) B) s Q ms,
  implM psegs (mbind mget k) s Q ms -> implM psegs (k s) s Q ms.
Proof. intros. exact H. Qed.

(** OUTFP_snfp FPP_gz runs as libiec's OUTFP_snf, from any output *)
Lemma implM_outfp : forall y w p fl t st (Q : Z -> list Z -> machine_state -> Prop) ms,
  implM psegs (GB.OUTFP_snf y w p fl t) st Q ms -> implM psegs (OUTFP_snfp FPP_gz y w p fl t) st Q ms.
Proof.
  intros y w p fl t st Q ms H. unfold GB.OUTFP_snf in H. apply implM_get_r_fp in H. cbv beta in H.
  rewrite (fmt_fp_app0 st) in H. unfold OUTFP_snfp, FPP_gz.
  destruct (GF.fmt_fp [] y w p fl t) as [[out r]|]; cbn [oapp] in H; [|apply implM_unr].
  rewrite zlength_app in H.
  destruct (Z.leb_spec0 (zlength st + zlength out) SN_CAP) as [FIT|NOFIT].
  - replace (zlength st + zlength out <=? SN_CAP) with true in H by (symmetry; apply Z.leb_le; exact FIT).
    eapply implM_bind with (Q1 := fun _ s' ms' => s' = st ++ out /\ ms' = ms).
    + unfold OUT_sn. apply implM_get_l5. cbv beta.
      replace (zlength st + zlength out <=? SN_CAP) with true by (symmetry; apply Z.leb_le; exact FIT).
      apply implM_put5. apply evt_done. cbv beta. split; reflexivity.
    + intros a s' ms' [-> ->]. exact H.
  - eapply implM_bind with (Q1 := fun _ _ _ => False).
    + unfold OUT_sn. apply implM_get_l5. cbv beta.
      replace (zlength st + zlength out <=? SN_CAP) with false by (symmetry; apply Z.leb_gt; lia).
      apply implM_unr.
    + intros a s' ms' [].
Qed.

(* ------------------------------------------------------------------------- *)
(* the sink: vsnprintf's FILE as libiec's                                     *)
(* ------------------------------------------------------------------------- *)

(** SINK_snf's fields as SINK_sn's parameters: the first byte of the flags, the 31 bytes to [wend], the 96 bytes
    from [wend + 16] to the lock, the lock, and the FILE's last 84 bytes *)
Definition fp_fl0 (flags : word) : byte := Z_to_bv 8 (bv_unsigned flags).
Definition fp_j1 (flags : word) : list byte :=
  cells_bytes [CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
               C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Definition fp_j2 (B : Z) (mode : word) : list byte :=
  cells_bytes [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 B); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 SN_WRITE); C8 (Z_to_bv 64 0);
               C8 (Z_to_bv 64 B); C8 (Z_to_bv 64 80); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
               C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff)].
Definition fp_lbfw : word := Z_to_bv 64 0xffffffff.
Definition fp_frest (tail0 : list byte) : list cell := [C4 (Z_to_bv 64 0); CB 80 tail0].

Lemma snf_file_bytes : forall flags mode B k tail0,
  cells_bytes (file_cells_cs 0 0 flags (B + 80) (B + k) B SN_WRITE B 80 0 mode 0xffffffff tail0)
  = cells_bytes (FILE_cells (fp_fl0 flags) (fp_j1 flags) (B + 80) (B + k) (fp_j2 B mode) fp_lbfw
                 ++ fp_frest tail0).
Proof. intros. reflexivity. Qed.

(* the cells' well-formedness, without normalising the bit-vector literals inside them *)
Lemma fp_cells_wf : forall flags mode B k tail0, length tail0 = 80%nat ->
  cells_wf (FILE_cells (fp_fl0 flags) (fp_j1 flags) (B + 80) (B + k) (fp_j2 B mode) fp_lbfw ++ fp_frest tail0).
Proof.
  intros flags mode B k tail0 WT. cbn [FILE_cells fp_frest app cells_wf cell_wf].
  repeat split; try reflexivity; exact WT.
Qed.

Lemma snf_cells_wf : forall flags mode B k tail0, length tail0 = 80%nat ->
  cells_wf (file_cells_cs 0 0 flags (B + 80) (B + k) B SN_WRITE B 80 0 mode 0xffffffff tail0).
Proof. intros flags mode B k tail0 WT. cbn [file_cells_cs cells_wf cell_wf]. repeat split; exact WT. Qed.

Lemma snf_file_split : forall m Fp flags mode B k tail0,
  rw_cells psegs m Fp (file_cells_cs 0 0 flags (B + 80) (B + k) B SN_WRITE B 80 0 mode 0xffffffff tail0) ->
  rw_cells psegs m Fp (FILE_cells (fp_fl0 flags) (fp_j1 flags) (B + 80) (B + k) (fp_j2 B mode) fp_lbfw)
  /\ rw_cells psegs m (Fp + 148) (fp_frest tail0).
Proof.
  intros m Fp flags mode B k tail0 H.
  assert (WT : length tail0 = 80%nat).
  { destruct H as [[W _] _]. cbn [file_cells_cs cells_wf cell_wf] in W. tauto. }
  apply (rw_cells_recast5 m Fp _ (FILE_cells (fp_fl0 flags) (fp_j1 flags) (B + 80) (B + k) (fp_j2 B mode) fp_lbfw
                                  ++ fp_frest tail0)) in H;
    [| apply fp_cells_wf; exact WT | symmetry; apply snf_file_bytes].
  apply (proj1 (rw_cells_app psegs m Fp _ _)) in H. exact H.
Qed.

Lemma snf_file_join : forall m Fp flags mode B k tail0,
  rw_cells psegs m Fp (FILE_cells (fp_fl0 flags) (fp_j1 flags) (B + 80) (B + k) (fp_j2 B mode) fp_lbfw) ->
  rw_cells psegs m (Fp + 148) (fp_frest tail0) ->
  rw_cells psegs m Fp (file_cells_cs 0 0 flags (B + 80) (B + k) B SN_WRITE B 80 0 mode 0xffffffff tail0).
Proof.
  intros m Fp flags mode B k tail0 H1 H2.
  assert (WT : length tail0 = 80%nat).
  { destruct H2 as [[W _] _]. cbn [fp_frest cells_wf cell_wf] in W. tauto. }
  assert (H : rw_cells psegs m Fp (FILE_cells (fp_fl0 flags) (fp_j1 flags) (B + 80) (B + k) (fp_j2 B mode) fp_lbfw
                                   ++ fp_frest tail0)).
  { apply (proj2 (rw_cells_app psegs m Fp _ _)). split; [exact H1|]. exact H2. }
  eapply rw_cells_recast5; [exact H | apply snf_cells_wf; exact WT | apply snf_file_bytes].
Qed.

Section Snf.
  Variables (Fp B TOP : Z) (tail0 : list byte).

  Let SN (flags mode : word) := SINK_sn Fp (fp_fl0 flags) (fp_j1 flags) (fp_j2 B mode) fp_lbfw (fp_frest tail0) B TOP.

  (** a SINK_snf state is a SINK_sn one for its fields, and every SINK_sn state for the same fields is a SINK_snf
      one *)
  Lemma snf_sn : forall m o, SINK_snf Fp B TOP tail0 m o ->
    exists flags mode, SN flags mode m o /\ (forall m' o', SN flags mode m' o' -> SINK_snf Fp B TOP tail0 m' o').
  Proof.
    intros m o (flags & mode & rest & FC & FL32 & FL8 & BUF & LEN & B0 & BHI & BG & SEP & F0 & FHI & T1 & T2).
    exists flags, mode. unfold SN. split.
    - apply snf_file_split in FC. destruct FC as [FC FR].
      exists rest. unfold wfile. split; [|split].
      + split.
        * unfold zlength in LEN. rewrite zb_length5.
          replace (B + Z.of_nat (length o) + Z.of_nat (length rest)) with (B + 80) by lia. exact FC.
        * split; [eapply rw_cells_recast5; [exact BUF | cbn [cells_wf cell_wf]; repeat split
                                           | cbn [cells_bytes cbytes]; rewrite ?app_nil_r; reflexivity]|].
          split; [unfold fp_fl0; rewrite Z_to_bv_unsigned; change (bv_wrap 8 (bv_unsigned flags))
                  with (bv_unsigned flags mod 2^8); rewrite <- land32_mod_low; exact FL32|].
          split; [unfold fp_lbfw; rewrite unsigned_lit by lia; lia|].
          rewrite zb_length5. unfold zlength in LEN. repeat split; lia.
      + exact FR.
      + split; [reflexivity|]. split; [exact LEN|]. unfold SN_CAP. split; [lia|]. split; assumption.
    - intros m' o' (junk & (FC' & BUF' & _) & FR' & _ & LEN' & _).
      exists flags, mode, junk.
      split.
      + apply snf_file_join with (k := zlength o').
        * rewrite zb_length5 in FC'. unfold zlength in LEN' |- *. unfold SN_CAP in LEN'.
          replace (B + 80) with (B + Z.of_nat (length o') + Z.of_nat (length junk)) by lia. exact FC'.
        * exact FR'.
      + split; [exact FL32|]. split; [exact FL8|].
        split; [eapply rw_cells_recast5; [exact BUF' | cbn [cells_wf cell_wf]; rewrite length_app, zb_length5; unfold zlength, SN_CAP in LEN';
                                          repeat split; lia
                                        | cbn [cells_bytes cbytes]; rewrite ?app_nil_r; reflexivity]|].
        split; [exact LEN'|]. repeat split; assumption.
  Qed.
End Snf.

Lemma fpcall_post_sink : forall Fp B BS (S1 S2 : mem -> list Z -> Prop)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m r st ms,
  (forall m' o', S1 m' o' -> S2 m' o') ->
  fpcall_post Fp B BS S1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m r st ms ->
  fpcall_post Fp B BS S2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m r st ms.
Proof.
  intros until ms. intros HS.
  intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc' & m' &
          HMS & MU & WM & MI & FRM & REG & ST & SK & SSP).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, Ft, fc', m'.
  split; [exact HMS|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact FRM|].
  split; [exact REG|]. split; [exact ST|]. split; [apply HS; exact SK|]. exact SSP.
Qed.

(* ------------------------------------------------------------------------- *)
(* the result                                                                 *)
(* ------------------------------------------------------------------------- *)

(** c3's fmt_fp contract for "%f" of a promoted float: over vsnprintf's FILE, with the formatter as pieces *)
Theorem fpcall_snf : forall Fp B TOP tail0 c, GSF.fpc_f c ->
  fpcall_stmt Fp B 80 (SINK_snf Fp B TOP tail0) (TOPOK_sn TOP) (OUTFP_snfp FPP_gz) c.
Proof.
  intros Fp B TOP tail0 c Hc.
  destruct c as [[[[y w] p] fl] t]. unfold fpcall_stmt.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo
         canary HS Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO SPHI TQ SSP MI FRM D1 D2.
  destruct (snf_sn Fp B TOP tail0 m st HS) as (flags & mode & HSN & BACK).
  pose proof (GB.sn_fpcall_gz Fp (fp_fl0 flags) (fp_j1 flags) (fp_j2 B mode) fp_lbfw (fp_frest tail0) B TOP
                (y, w, p, fl, t) Hc) as G.
  unfold fpcall_stmt in G.
  specialize (G ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                st lo canary HSN Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO SPHI TQ SSP MI FRM D1 D2).
  apply implM_outfp.
  eapply implM_mono; [exact G|].
  intros r st' ms' P. eapply fpcall_post_sink; [exact BACK | exact P].
Qed.

(** the chain's premise (F_vsnprintf_sn, F_snprintf_sn) for a format whose fmt_fp calls are all "%f" of promoted
    floats *)
Corollary fpcalls_snf : forall Fp B TOP tail0 cs, Forall GSF.fpc_f cs ->
  Forall (fpcall_stmt Fp B 80 (SINK_snf Fp B TOP tail0) (TOPOK_sn TOP) (OUTFP_snfp FPP_gz)) cs.
Proof. intros Fp B TOP tail0 cs H. eapply Forall_impl; [|exact H]. intros c Hc. apply fpcall_snf. exact Hc. Qed.
