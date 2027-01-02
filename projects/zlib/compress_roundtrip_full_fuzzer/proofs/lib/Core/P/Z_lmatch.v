(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 6b0fc4326fe4edd289cd3b6e2d0a715d *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit ubsan_halts.W5U.U.Z_lmatch_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.LmatchModel ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_LONGEST_MATCH : Z := 0x1c85c.


Section LM.
Variables (L : dlay) (d : deflate_state) (lo : Z).
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Let W := ds_window d.
Let ss := ds_strstart d.
Let la := ds_lookahead d.
Hypothesis Hwb : forall i, 0 <= i < 65536 -> 0 <= arr_get (ds_window d) i < 256.
Hypothesis Hpb : forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev d) i < 65536.
Hypothesis Hss : 0 <= ds_strstart d /\ ds_strstart d + 258 < 65536.
Hypothesis Hla : 0 <= ds_lookahead d < 2^31.
Hypothesis LOsp : lo <= bv_unsigned sp + -64.
Hypothesis Bs : dl_As L + 5968 <= lo.
Hypothesis Rs : 0 < dl_As L.


Variables (nice limit : Z).
Definition lmR (x8 x9 x11 x12 x18 x19 x20 x21 x22 x28 x31 : word) : bvmap 5 word :=
  mkR ra (wz (bv_unsigned sp + -64)) gp tp (wz (ds_w_mask d)) (wz (dl_Ap L)) (wz (dl_Aw L + ds_strstart d + 258)) x8 x9 (wz (dl_As L)) x11 x12
      (wz (ds_lookahead d)) (wz (dl_Aw L)) (wz (dl_Aw L + ds_strstart d)) (wz nice) (wz limit) x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 x28
      (wz (dl_Aw L + 5)) (wz 250) x31.

Hypothesis RAw : 0 < dl_Aw L /\ dl_Aw L + 65536 < 2^62.


Ltac lm_mis HN HU LEN ptr lenv flip :=
  rewrite ?swrap32_mod64 by lia;
  replace (wz (ptr - (dl_Aw L + ds_strstart d + 258) + 258)) with (wz lenv) by (f_equal; lia);
  replace (wz (ptr - (dl_Aw L + ds_strstart d + 258))) with (wz (lenv - 258)) by (f_equal; lia);
  rewrite <- LEN;
  zs; let KB := fresh "KB" in if_cases KB;
  [ zify_cond KB; rewrite ?signed_wz in KB by lia;
    lazymatch flip with false => apply HU; lia | true => apply HN; lia end
  | zify_cond KB; rewrite ?signed_wz in KB by lia;
    lazymatch flip with false => zs; apply HN; lia | true => apply HU; lia end ].


Hypothesis Hnice : 0 <= nice <= 258.
Hypothesis Hlimit : 0 <= limit < 65536.
Hypothesis Hwm : ds_w_mask d = 32767.
Hypothesis LAY : dlay_ok L.
Hypothesis LW : Z.of_nat (length (av8 (ds_window d) 65536)) = 65536.
Hypothesis L16 : Z.of_nat (length (u16s (av16 (ds_prev d) 32768))) = 2 * 32768.

Notation Kloop := (fun s' c ch b e1 e => longest_match_loop _ s' c ch b nice limit e1 e).


End LM.

(** gzio K1: the chain starts at cur *)
Lemma lm_curs_hd : forall (P : Z -> Prop) f s c ch b n l e1 e, Forall P (lm_curs f s c ch b n l e1 e) -> P c.
Proof. intros P f s c ch b n l e1 e H. destruct f; cbn [lm_curs] in H; inversion H; assumption. Qed.


